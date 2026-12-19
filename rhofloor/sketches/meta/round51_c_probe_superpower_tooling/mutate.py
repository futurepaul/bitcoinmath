#!/usr/bin/env python3
"""Mutation smoke test for a trusted, standalone Python probe. No project imports.

Each run gets a fresh working directory and copy of the source. This is not a
security sandbox. A silent edit is a lead to inspect, not proof of a defect.
"""
import argparse
import ast
from collections import Counter
from contextlib import redirect_stdout
from copy import copy, deepcopy
from hashlib import sha256
import io
import json
import math
import os
from pathlib import Path
from random import Random
import re
import runpy
import signal
import subprocess
import sys
import tempfile
import tokenize
from typing import NamedTuple


class Edit(NamedTuple):
    line: int
    column: int
    kind: str
    before: str
    after: str
    start: int
    end: int

    def apply(self, utf8):
        return utf8[:self.start] + b"(" + self.after.encode() + b")" + utf8[self.end:]


def replaced(node, **changes):
    new = copy(node)
    for key, value in changes.items():
        setattr(new, key, value)
    return new


class LiveCode(ast.NodeVisitor):
    """Prune literal dead arms and statement tails, without assuming -O."""
    def __init__(self):
        self.asserts = []

    def visit_Assert(self, node):
        self.asserts.append(node.lineno)

    def visit_block(self, statements):
        for stmt in statements:
            self.visit(stmt)
            if isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                break

    def generic_visit(self, node):
        for _, value in ast.iter_fields(node):
            if isinstance(value, list):
                self.visit_block(v for v in value if isinstance(v, ast.AST))
            elif isinstance(value, ast.AST):
                self.visit(value)

    def visit_If(self, node):
        if isinstance(node.test, ast.Constant):
            self.visit_block(node.body if node.test.value else node.orelse)
        else:
            self.generic_visit(node)

    def visit_While(self, node):
        if isinstance(node.test, ast.Constant) and not node.test.value:
            self.visit_block(node.orelse)
        else:
            self.generic_visit(node)


COMPARISONS = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE,
               ast.GtE: ast.Gt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq}
ARITHMETIC = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.FloorDiv,
              ast.FloorDiv: ast.Mult, ast.BitAnd: ast.BitOr, ast.BitOr: ast.BitAnd}
CONTROLS = {"reject", "rejects", "mutants", "mutations", "negative_control",
            "negative_controls", "expect_failure", "expect_rejection"}
FLAGS = {"mut", "mutation", "fault", "bug", "damage", "corruption", "bad"}


def control_arm(test):
    """Recognize simple 'if fault == label' injections and their complements."""
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
        arm = control_arm(test.operand)
        return None if arm is None else not arm
    if isinstance(test, ast.BoolOp):
        # A false conjunct / true disjunct fixes the branch outside fault runs.
        arm = isinstance(test.op, ast.And)
        if any(control_arm(v) is arm for v in test.values):
            return arm
    if isinstance(test, ast.Name) and test.id in FLAGS - {"bad"}:
        return True
    if (isinstance(test, ast.Compare) and len(test.ops) == 1
            and isinstance(test.left, ast.Name) and test.left.id in FLAGS
            and isinstance(test.comparators[0], ast.Constant)):
        value = test.comparators[0].value
        if isinstance(test.ops[0], (ast.Eq, ast.Is)):
            return bool(value)
        if isinstance(test.ops[0], (ast.NotEq, ast.IsNot)):
            return not value
    return None


class Candidates(LiveCode):
    def __init__(self, utf8, lines):
        super().__init__()
        self.offsets = [0] + [m.end() for m in re.finditer(rb"\r\n?|\n", utf8)]
        self.lines = lines
        self.edits = []

    def offer(self, node, kind, new):
        if self.lines and not self.lines[0] <= node.lineno <= self.lines[1]:
            return
        self.edits.append(Edit(node.lineno, node.col_offset + 1, kind,
                               ast.unparse(node), ast.unparse(new),
                               self.offsets[node.lineno-1] + node.col_offset,
                               self.offsets[node.end_lineno-1] + node.end_col_offset))

    def visit_FunctionDef(self, node):
        if node.name not in CONTROLS:
            self.visit_block(node.body)

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_Call(self, node):
        name = getattr(node.func, "id", getattr(node.func, "attr", ""))
        if name in CONTROLS | {"print", "format", "format_map", "write", "writelines"}:
            return
        # The five-argument predicate convention has a final injected value.
        args = node.args
        if name in {"t", "test"} and len(args) == 5 and all(
                isinstance(a, ast.Constant) and type(a.value) is str for a in args[:2]):
            args = args[:-1]
        self.visit(node.func)
        self.visit_block(args)
        if name not in {"check", "compare", "equal", "require"}:
            self.visit_block(node.keywords)

    def visit_For(self, node):
        if not any(isinstance(n, ast.Name) and n.id in FLAGS | {"option", "mutant"}
                   for n in ast.walk(node.target)):
            self.generic_visit(node)

    def visit_JoinedStr(self, node):
        pass

    def visit_Assert(self, node):
        self.visit(node.test)

    def visit_Raise(self, node):
        pass

    def visit_Constant(self, node):
        if type(node.value) is int:
            for d in (-1, 1):
                self.offer(node, "integer", ast.Constant(node.value+d))

    def visit_BinOp(self, node):
        if any(isinstance(n, ast.Constant) and isinstance(n.value, (str, bytes))
               for n in (node.left, node.right)):
            return
        op = type(node.op)
        if op in ARITHMETIC:
            self.offer(node, "bitwise" if op in (ast.BitAnd, ast.BitOr) else "arithmetic",
                       replaced(node, op=ARITHMETIC[op]()))
        if op is ast.BitOr:
            self.offer(node, "bitwise", replaced(node, op=ast.BitXor()))
        if op is ast.Mult and isinstance(node.right, ast.Name):
            last = node.left
            if isinstance(last, ast.BinOp) and isinstance(last.op, ast.Mult):
                last = last.right
            if isinstance(last, ast.Name) and last.id == node.right.id:
                self.offer(node, "factor", node.left)
        self.generic_visit(node)

    def visit_Compare(self, node):
        for i, op in enumerate(node.ops):
            if type(op) in COMPARISONS:
                ops = node.ops.copy()
                ops[i] = COMPARISONS[type(op)]()
                self.offer(node, "comparison", replaced(node, ops=ops))
        self.generic_visit(node)

    def visit_BoolOp(self, node):
        op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
        self.offer(node, "boolean", replaced(node, op=op))
        self.generic_visit(node)

    def visit_UnaryOp(self, node):
        if (isinstance(node.op, ast.USub) and isinstance(node.operand, ast.Constant)
                and type(node.operand.value) is int):
            for d in (-1, 1):
                self.offer(node, "integer", ast.Constant(-node.operand.value+d))
            return
        if isinstance(node.op, ast.Not):
            self.offer(node, "not", node.operand)
        self.generic_visit(node)

    def invert(self, test, kind):
        if not isinstance(test, ast.UnaryOp) or not isinstance(test.op, ast.Not):
            self.offer(test, kind, ast.UnaryOp(op=ast.Not(), operand=test))

    def visit_Return(self, node):
        if isinstance(node.value, (ast.Compare, ast.BoolOp)):
            self.invert(node.value, "return")
        self.generic_visit(node)

    def visit_If(self, node):
        visit = self.visit if isinstance(node, ast.IfExp) else self.visit_block
        control = control_arm(node.test)
        if isinstance(node.test, ast.Constant) or control is not None:
            choose = not control if control is not None else node.test.value
            arm = node.body if choose else node.orelse
            visit(arm)
            return
        if not (isinstance(node.test, ast.Compare) and
                getattr(node.test.left, "id", "") == "__name__"):
            self.invert(node.test, "guard")
            self.visit(node.test)
        for arm in (node.body, node.orelse):
            visit(arm)

    visit_IfExp = visit_If

    def visit_While(self, node):
        if not isinstance(node.test, ast.Constant):
            self.invert(node.test, "guard")
        super().visit_While(node)


def sample(edits, seed, limit):
    """Shuffle within each class, then take rounds to avoid literal domination."""
    rng = Random(seed)
    pools = {}
    for edit in edits:
        pools.setdefault(edit.kind, []).append(edit)
    for pool in pools.values():
        rng.shuffle(pool)
    chosen = []
    while pools and len(chosen) < limit:
        kinds = list(pools)
        rng.shuffle(kinds)
        for kind in kinds:
            chosen.append(pools[kind].pop())
            if not pools[kind]:
                del pools[kind]
            if len(chosen) == limit:
                break
    return chosen


def mutate_witness(witness, obligations, mutations):
    """Check a good witness, then {label: (expected_name, damaged_witness)}.

    Obligations are an ordered mapping of names to Boolean predicates. Only
    an explicit False at the intended first failing predicate is a hit.
    """
    for group in (obligations, mutations):
        if not group or any(type(k) is not str or not k.strip() for k in group):
            raise ValueError("expected nonempty named checks and mutations")

    def first_failure(candidate):
        for name, predicate in obligations.items():
            ok = predicate(deepcopy(candidate))
            if type(ok) is not bool:
                raise TypeError(f"obligation {name} must return a bool")
            if not ok:
                return name
        return None

    bad = first_failure(witness)
    if bad is not None:
        raise ValueError(f"original witness fails {bad}")
    results = []
    for label, (expected, damaged) in mutations.items():
        if expected not in obligations:
            raise ValueError(f"unregistered obligation {expected}")
        item = dict(name=label, expected=expected)
        try:
            observed = first_failure(damaged)
        except Exception as error:
            item.update(status="ERROR", error=type(error).__name__, detail=str(error))
        else:
            status = ("TARGETED" if observed == expected else
                      "SURVIVED" if observed is None else "WRONG_OBLIGATION")
            item.update(status=status, observed=observed)
        results.append(item)
    return results


def _data_main(probe):
    # The probe remains standalone. Its ordinary main guard is exercised
    # by the original baselines. Printed diagnostics cannot count as hits.
    with redirect_stdout(io.StringIO()):
        hook = runpy.run_path(probe).get("data_checks")
        if not callable(hook):
            raise ValueError("probe must define data_checks()")
        results = mutate_witness(*hook())
    print(json.dumps(results, sort_keys=True))


def execute(name, raw, timeout, opt, *, data=False):
    with tempfile.TemporaryDirectory(prefix="probe-") as tmp:
        (Path(tmp) / name).write_bytes(raw)
        env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        env.update(PYTHONHASHSEED="0", HOME=tmp, TMPDIR=tmp, PWD=tmp)
        cmd = [sys.executable, "-B", "-s", *(["-O"] if opt else [])]
        if data:
            runner = 'import runpy, sys; runpy.run_path(sys.argv.pop())["_data_main"](sys.argv[1])'
            cmd.extend(["-c", runner, "./"+name, str(Path(__file__).resolve())])
        else:
            cmd.append("./"+name)
        with tempfile.TemporaryFile(dir=tmp) as out, tempfile.TemporaryFile(dir=tmp) as err:
            with subprocess.Popen(cmd, cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                                  stdout=out, stderr=err, start_new_session=True) as child:
                try:
                    code = child.wait(timeout)
                except subprocess.TimeoutExpired:
                    if os.name == "posix":
                        os.killpg(child.pid, signal.SIGKILL)
                    else:
                        child.kill()
                    child.wait()
                    return {"exit": None, "status": "TIMEOUT"}, None
            out.seek(0)
            stdout = out.read()
            size = err.tell()
            err.seek(max(0, size-512))
            return {"exit": code, "sha256": sha256(stdout).hexdigest(),
                    "stderr": err.read().decode(errors="replace").replace(tmp, "<tmp>")}, stdout


def audit(args):
    raw = args.probe.read_bytes()
    tree = ast.parse(raw)
    live = LiveCode()
    live.visit(tree)
    if live.asserts:
        print("WARNING assert disappears under -O at lines", *live.asserts,
              file=sys.stderr, flush=True)
    report = dict(probe=args.probe.name, source_sha256=sha256(raw).hexdigest(),
                  assert_lines=live.asserts, seed=args.seed, baseline={}, mutants=[])
    outputs = []
    for opt, key in enumerate(("normal", "optimized")):
        run, stdout = execute(args.probe.name, raw, args.timeout, opt)
        report["baseline"][key] = run
        outputs.append(stdout)
    if any(run["exit"] != 0 or run["stderr"] for run in report["baseline"].values()):
        report["error"] = "baseline must exit 0 with empty stderr in both modes"
    elif outputs[0] != outputs[1]:
        report["error"] = "baseline stdout differs under -O"
    if "error" in report:
        return report

    if getattr(args, "data_checks", False):
        report["data_checks"] = {}
        for opt, key in enumerate(("normal", "optimized")):
            run, stdout = execute(args.probe.name, raw, args.timeout, opt, data=True)
            if run["exit"] != 0 or run["stderr"]:
                report["error"] = f"data checks failed ({key}): {run}"
                return report
            try:
                items = json.loads(stdout)
            except (ValueError, UnicodeError):
                report["error"] = f"invalid data check results ({key})"
                return report
            report["data_checks"][key] = items
        results = report["data_checks"]
        report["counts"] = dict(Counter(m["status"] for m in results["normal"]))
        if results["normal"] != results["optimized"]:
            report["error"] = "data checks differ under -O"
        elif not results["normal"] or set(report["counts"]) != {"TARGETED"}:
            report["error"] = "data mutation missed its named obligation"
        return report

    encoding, _ = tokenize.detect_encoding(io.BytesIO(raw).readline)
    utf8 = raw.decode(encoding).encode()
    visitor = Candidates(utf8, args.lines)
    visitor.visit(tree)
    report["candidates"] = len(visitor.edits)
    for edit in sample(visitor.edits, args.seed, args.limit):
        mutant = edit.apply(utf8).decode().encode(encoding)
        item = dict(zip(Edit._fields[:5], edit[:5], strict=True))
        for opt, key in enumerate(("normal", "optimized") if args.check_opt else ("normal",)):
            run, stdout = execute(args.probe.name, mutant, args.timeout, opt)
            if run["exit"] is not None:
                run["status"] = ("KILLED_EXC" if run["exit"] else
                                 "KILLED_STDOUT" if stdout != outputs[0] else "SURVIVED")
            item[key] = run
        item["status"] = item["normal"]["status"]
        if args.check_opt:
            item["parity"] = item["normal"] == item["optimized"]
        report["mutants"].append(item)
    report["counts"] = dict(Counter(m["status"] for m in report["mutants"]))
    if args.check_opt:
        report["optimized_counts"] = dict(Counter(m["optimized"]["status"]
                                                   for m in report["mutants"]))
    return report


def line_range(raw):
    a, b = map(int, raw.split("-"))
    if not 1 <= a <= b:
        raise ValueError
    return a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("--limit", type=int, default=4, help="maximum mutants (default 4)")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--timeout", type=float, default=30, help="seconds per run (default 30)")
    parser.add_argument("--core", type=int, help="pin auditor and children to this CPU")
    parser.add_argument("--lines", type=line_range, metavar="A-B", help="inclusive start lines")
    parser.add_argument("--data-checks", action="store_true",
                        help="run probe data_checks() in both modes instead of AST edits")
    parser.add_argument("--check-opt", action="store_true", help="also replay each mutant with -O")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.limit < 0 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("expected nonnegative limit and finite positive timeout")
    try:
        if args.core is not None:
            if not hasattr(os, "sched_setaffinity") or args.core not in os.sched_getaffinity(0):
                parser.error("CPU unavailable")
            os.sched_setaffinity(0, {args.core})
        report = audit(args)
    except (SyntaxError, OSError, UnicodeError) as error:
        report = {"error": str(error)}
    if args.json:
        print(json.dumps(report, sort_keys=True))
    elif "data_checks" in report:
        for key, items in report["data_checks"].items():
            for item in items:
                detail = item.get("error", item.get("observed"))
                print(f'{key} {item["status"]} {item["name"]} '
                      f'expected={item["expected"]} observed={detail}')
        if "error" in report:
            print(report["error"], file=sys.stderr)
    elif "error" in report:
        print(report["error"], report.get("baseline", ""), file=sys.stderr)
    else:
        print("baseline OK normal and -O SHA-256", report["baseline"]["normal"]["sha256"])
        for m in report["mutants"]:
            extra = ""
            if args.check_opt:
                extra = " -O " + m["optimized"]["status"] + ("" if m["parity"] else " [differs]")
            if m["normal"].get("stderr"):
                extra += " [stderr]"
            print(f'{m["status"]}{extra} L{m["line"]}:{m["column"]} {m["kind"]} '
                  f'{m["before"]} -> {m["after"]}')
        print(len(report["mutants"]), "of", report["candidates"], "candidates", report["counts"])
        if args.check_opt:
            print("-O", report["optimized_counts"])
    return 2 if "error" in report else 0


if __name__ == "__main__":
    sys.exit(main())
