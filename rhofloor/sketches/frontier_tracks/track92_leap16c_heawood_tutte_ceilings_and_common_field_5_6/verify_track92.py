#!/usr/bin/env python3
"""Track 92. The scope and source scanners adapt the Track 86 verifier.
No Lean, optimizer, imported probe, or subprocess is involved.
"""
import ast
from collections import Counter, namedtuple
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/leap_16c_echo_atlas"
HASHES = {
    "LEAP_REPORT.md": "c4052a185c76639a39b02e8359887e2f83277316e86dc81b15476fbdd381b3c1",
    "probe_leap16c.py": "9dfbf62d5926ddf8b30fb6fccbfd1c5891415867bc221a2e3301ba0064adf80a",
}
FORBIDDEN = "sorry admit axiom native_decide unsafe implemented_by extern maxHeartbeats maxRecDepth linter.".lower().split()
URI = "file:" + "//"
IDENT = r"(?:«[^»\n]+»|[\w'₀-₉]+)"
NAME = IDENT + r"(?:\." + IDENT + r")*"
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
    r"((?:(?:private|public|protected|noncomputable|partial|meta|scoped|local)\s+)*)"
    r"(?:(namespace|end)[ \t]+(" + NAME + r")"
    r"|(theorem|lemma|def|abbrev|structure|inductive|instance)\s+(" + NAME + r"))"
)
KEYWORDS = {
    "by", "fun", "let", "have", "show", "from", "at", "with", "using", "only", "in", "do",
    "if", "then", "else", "match", "where", "return", "mut", "for", "while", "unless",
    "continue", "pure", "rw", "rwa", "simp", "simpa", "dsimp", "exact", "exact_mod_cast",
    "apply", "refine", "intro", "rintro", "obtain", "choose", "cases", "induction", "next",
    "subst", "specialize", "unfold", "change", "funext", "congr", "ext", "rcases", "decide",
    "kernel", "ring", "omega", "linarith", "nlinarith", "positivity", "norm_num", "field_simp",
    "push_cast", "classical", "trivial", "rfl", "calc", "true", "false", "none", "some",
    "Type", "Prop", "Sort", "Nat", "Int", "Bool", "Unit", "List", "Fin", "Option", "Finset",
    "Fintype", "Function", "ℕ", "ℚ", "ℤ", "_", "by_cases",
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def provenance(data):
    check({name: sha256(src).hexdigest() for name, src in data.items()} == HASHES, "Stage 1 hash")


CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|[^xuU\n]))'")


@lru_cache(maxsize=384)
def clean(text, mark_literals=False):
    # Preserve offsets and newlines while masking comments, strings and characters.
    out = list(text)
    pos = depth = 0
    quoted = False
    while pos < len(text):
        pair = text[pos:pos + 2]
        size = 1
        literal_start = not depth and not quoted and text[pos] in "\"'"
        if quoted:
            if text[pos] == "\\":
                check(pos+1 < len(text), "unfinished escape")
                size = 2
            elif text[pos] == '"':
                quoted = False
        elif pair == "/-":
            depth += 1
            size = 2
        elif depth and pair == "-/":
            depth -= 1
            size = 2
        elif not depth:
            if text[pos] == "«":
                pos = text.find("»", pos + 1) + 1
                check(pos, "unclosed identifier")
                continue
            if pair == "--":
                size = len(text[pos:].split("\n", 1)[0])
            elif pair == "''":  # Lean set image notation
                pos += 2
                continue
            elif text[pos] == "'" and (not pos or not (text[pos-1].isalnum() or text[pos-1] in "_'!?»")):
                literal = CHAR.match(text, pos)
                check(literal, "malformed character literal")
                size = len(literal[0])
            elif text[pos] == '"':
                quoted = True
            else:
                pos += 1
                continue
        for j in range(pos, pos + size):
            if out[j] != "\n":
                out[j] = " "
        if mark_literals and literal_start:
            out[pos] = "!"
        pos += size
    check(not depth and not quoted, "comment or string nesting")
    return "".join(out)


GROUP = IDENT + r"(?:\s+" + IDENT + r")*"
TYPED = re.compile(r"[(\{⦃]\s*(" + GROUP + r")\s*:\s*(?![=])(" + NAME + r")")
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|structure|inductive|instance)\b")
MASTER = "Track92.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track92"
CAP = "track92_master_capstone"


@lru_cache(maxsize=384)
def strip_attrs(text):
    # Keep offsets and newlines. An escaped identifier can itself contain brackets.
    out = list(text)
    depth = 0
    for m in re.finditer(r"«[^»]+»|@\[|\[|\]|.", text):
        t = m[0]
        if t == "@[" or (depth and t == "["):
            depth += 1
        if depth:
            out[m.start():m.end()] = " " * len(t)
            if t == "]":
                depth -= 1
    check(not depth, "attribute nesting")
    return "".join(out)


def flatten(name):
    return re.sub(r"«([\w'₀-₉]+)»", r"\1", name)


OPEN, CLOSE = "({[⦃⟨", ")}]⦄⟩"


@lru_cache(maxsize=384)
def head_end(text):
    depth = 0
    for m in re.finditer(r"«[^»]*»|:=|[\(\{\[⦃⟨\)\}\]⦄⟩:←|]|\bwhere\b", text):
        t = m[0]
        if t in OPEN:
            depth += 1
        elif t in CLOSE:
            depth -= 1
        elif depth == 0 and not t.startswith("«"):
            return m.start()
    return len(text)


def subblock_end(text, pos, strict_less=False, stops=(), start=None):
    """Bound a tactic or expression by its brackets, separators and indentation."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = 0
    for i in range(pos if start is None else start, len(text)):
        c = text[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            if not depth:
                return i
            depth -= 1
        elif not depth:
            if text.startswith(stops, i) or (not strict_less and (c == ";" or text.startswith(" in ", i))):
                return i
            if c == "\n":
                j = i + 1
                while j < len(text) and text[j] in " \t":
                    j += 1
                if j < len(text) and text[j] != "\n":
                    following = j-i-1
                    if following < indent or (following == indent and not strict_less):
                        return i
    return len(text)


def binders(body, prior):
    """Each binding has a start, a scope end and an optional known receiver type."""
    events = [(-1, len(body), var, ty) for var, ty in prior.items()]
    sites = set()

    def record(pos, name, ty, end, start=None):
        if name != "_" and name not in KEYWORDS:
            sites.add(pos)
            events.append((pos if start is None else start, end, name, ty))

    def pattern(lo, hi, end, start=None):
        # Recurse into tuples, existential patterns and grouped parameters. Type
        # annotations apply to the current group only, never to its components.
        i = lo
        while i < hi:
            if body[i] in OPEN:
                j, depth = i+1, 1
                while j < hi and depth:
                    depth += (body[j] in OPEN) - (body[j] in CLOSE)
                    j += 1
                pattern(i+1, j-1, end, start)
                i = j
            elif body[i] == ":":
                break
            elif match := re.compile(GROUP).match(body, i, hi):
                typ = re.match(r"\s*:(?!=)\s*(" + NAME + ")", body[match.end():hi])
                for name in re.finditer(IDENT, match[0]):
                    record(i + name.start(), name[0], typ[1] if typ else None, end, start)
                i = match.end()
            else:
                i += 1

    pattern(0, head_end(body), len(body))
    for m in re.finditer(r"\b(let|have|obtain|suffices)\s+(?:(?:rec|mut)\s+)?", body):
        lo = m.end()
        end = subblock_end(body, m.start(), True)
        rhs = subblock_end(body, m.start())
        hi = lo + head_end(body[lo:rhs])
        first = re.compile(IDENT).match(body, lo, hi)
        if first and first[0] != "some" and m[1] != "obtain":
            ty = re.match(r"\s*:(?!=)\s*(" + NAME + ")", body[first.end():rhs])
            record(lo, first[0], ty[1] if ty else None, end, rhs)
            pattern(first.end(), hi, rhs)
        else:
            pattern(lo, hi, end, rhs)

    # Scan complete headers, allowing line breaks inside groups and indented
    # continuations. A sibling tactic or arm must not become part of a pattern.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        arrow = subblock_end(body, m.start(), stops=("=>", "|", ":="), start=m.end())
        if body.startswith("=>", arrow):
            end = subblock_end(body, m.start(), stops=("|",) if m[0] == "|" else (), start=arrow+2)
            pattern(m.end(), arrow, end)
    for m in re.finditer(r"\b(?:r?cases|intro|intros|rintro|rename_i|funext|ext|next)\b", body):
        if re.search(r"(?:\bcase|\|)\s*$", body[:m.start()]):  # constructor tag such as case intro
            continue
        hi = subblock_end(body, m.start(), stops=("=>", ":=", "<;>"))
        lo = m.end()
        if m[0] in ("cases", "rcases"):
            with_kw = re.compile(r"\bwith\b").search(body, lo, hi)
            if not with_kw or body.startswith("=>", hi):
                continue
            lo = with_kw.end()
            while re.match(r"\n[ \t]*\|", body[hi:]):
                sibling = subblock_end(body, m.start(), stops=("=>", ":=", "<;>"), start=hi+1)
                if body.startswith("=>", sibling):
                    break
                hi = sibling
        pattern(lo, hi, subblock_end(body, m.start(), True))
    for pat in (
        r"\b(?:by_cases|by_contra!?|set|for)\s+(" + IDENT + ")",
        r"\b(?:cases|if|match|induction)\s+(" + IDENT + r")\s*:(?!=)",
        r"\bchoose\s+(" + GROUP + r")\s+using\b",
        r"\bgeneralize\b[^\n;]*?=\s*(" + IDENT + ")",
        r"[∀∃∑∏]\s*(" + GROUP + r")\s*(?:,|:|∈|≤|≥|<|>)",
    ):
        for m in re.finditer(pat, body):
            pattern(m.start(1), m.end(1), subblock_end(body, m.start(), m[0][0] not in "∀∃∑∏"))
    for m in re.finditer(r"[∀∃]!?\s*(?=[({⦃⟨])", body):
        comma = subblock_end(body, m.start(), stops=(",",))
        if body.startswith(",", comma):
            pattern(m.end(), comma, subblock_end(body, m.start()))
    events.sort(key=lambda event: event[0])
    return events, sites


def receiver_type(events, var, pos):
    # None is a real shadow with unknown type. False means no binding at all.
    active = False
    for start, end, name, ty in events:
        if start > pos:
            break
        if name == var and pos < end:
            active = ty
    return active


def parse(files):
    entries, imports, fields = [], {}, {}
    for file, raw in sorted(files.items()):
        check(len(raw.splitlines()) < 1500, "LOC " + file)
        check(URI not in raw.lower(), "URL " + file)
        check(not any(s in raw.lower() for s in FORBIDDEN), "banned " + file)
        text = flatten(strip_attrs(clean(raw)))
        text = re.sub(r"(?m)^attribute \[local instance\] ", "", text)
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track92\w*)\b", text))
        hits = list(DECL.finditer(text))
        counts = Counter(m[4] for m in hits if m[4])
        check(counts == Counter(COMMAND.findall(re.sub("«[^»]+»", " ", text))), "unrecognized keyword " + file)
        prefix = []
        for i, m in enumerate(hits):
            mods, cmd, space, kind, name = m.groups()
            if cmd == "namespace":
                prefix.append(space)
                continue
            if cmd == "end":
                check(prefix and space == prefix.pop(), "namespace imbalance")
                continue
            ns = ".".join(prefix)
            if file != AUDIT:
                check(ns == PRE or ns.startswith(PRE + "."), "unexpected namespace")
                ns = ns[len(PRE):].lstrip(".")
            full = (ns + "." if ns else "") + name
            part = text[m.end():hits[i+1].start() if i+1 < len(hits) else len(text)]
            prior = {}
            for line in re.findall(r"(?m)^[ \t]*variable\b.*(?:\n[ \t]+[({\[].*)*", text[:m.start()]):
                for v in TYPED.finditer(line):
                    prior.update(dict.fromkeys(re.findall(IDENT, v[1]), v[2]))
            if kind == "structure":
                fields[len(entries)] = set(re.findall(r"(?m)^[ \t]+(" + IDENT + r")\s*:", part))
            entries.append((file, ns, full, "private" in mods.split(), kind, part, prior))
        check(prefix in ([], [PRE]), "namespace imbalance")
    visible = {}
    for file in imports:
        seen, todo = set(), list(imports[file])
        while todo:
            name = todo.pop() + ".lean"
            check(name in imports and name != file, "import DAG")
            if name not in seen:
                seen.add(name)
                todo.extend(imports[name])
        visible[file] = seen
    return entries, fields, visible


Binding = namedtuple("Binding", "index name kind signature")


def references(ns, kind, part, prior, available, fields):
    body = re.split(r"(?m)^[ \t]*(?:variable|omit|section|end|namespace|run_cmd)\b", part)[0]
    events, sites = binders(body, prior)
    parts = ns.split(".") if ns else []
    prefixes = [".".join(parts[:i]) + "." for i in range(len(parts), 0, -1)] + [""]

    def resolve(name):
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track92."):
            if name.startswith(prefix):
                return available.get(name[len(prefix):])
        for prefix in prefixes:
            if prefix + name in available:
                return available[prefix + name]
        return None

    for m in re.finditer(r"(?<![.\w'₀-₉])" + NAME, body):
        if m[0][0].isdigit():
            continue
        pos = m.start()
        left, right = body[:pos].rstrip(), body[m.end():]
        if pos in sites or left.endswith(("`", "+↓")) or re.match(r"\s*(?::=|←)", right):
            continue
        if kind == "structure" and re.match(r"\s*:(?!=)", right):
            continue
        if re.search(r"\bwith\s*(?:" + IDENT + r"\s*,\s*)*$", left) and re.match(r"\s*[,}]", right):
            continue
        root, dot, method = m[0].partition(".")
        ty = receiver_type(events, root, pos)
        if ty is not False:
            if ty and dot and "." not in method and receiver_type(events, ty, pos) is False:
                owner = resolve(ty)
                if owner and owner.index in fields and method not in fields[owner.index]:
                    target = available.get(owner.name + "." + method)
                    if target and owner.name in target.signature:
                        yield target.index
            continue
        if root in KEYWORDS or root == "univ":
            continue
        value = resolve(root)
        if dot and value and value.kind in ("def", "abbrev"):
            yield value.index
        elif target := resolve(m[0]):
            yield target.index


def check_defs(entries, fields, visible):
    # Resolve once per occurrence. Same-file declarations shadow imports and a
    # namespace is searched before its parents. Preserve identity across files.
    public, previous, edges, defs = {}, {}, {}, {}
    roots, bindings = [], []
    for i, (file, ns, name, hidden, kind, part, prior) in enumerate(entries):
        sig = {m[2] for m in TYPED.finditer(part[:head_end(part)])}
        info = Binding(i, name, kind, sig)
        bindings.append(info)
        if not hidden:
            public.setdefault(file, {})[name] = info
        if kind in ("def", "abbrev") and (file, name) != (AUDIT, "main"):
            defs[i] = name
        elif file != AUDIT or name == "main":
            roots.append(i)
    for i, (file, ns, name, hidden, kind, part, prior) in enumerate(entries):
        available = {n: v for mod in sorted(visible[file]) for n, v in public.get(mod, {}).items()}
        available.update(previous.setdefault(file, {}))
        edges[i] = set(references(ns, kind, part, prior, available, fields))
        previous[file][name] = bindings[i]
    reached = set()
    while roots:
        node = roots.pop()
        if node not in reached:
            reached.add(node)
            roots.extend(edges[node])
    unused = [name for i, name in defs.items() if i not in reached]
    check(not unused, f"unused declarations {unused}")
    return len(defs)


def inventory(files):
    entries, fields, visible = parse(files)
    names, umbrella = [], []
    for file, _, name, hidden, kind, _, _ in entries:
        if kind in ("theorem", "lemma") and not hidden:
            (umbrella if file == MASTER else names).append(name)
    check(umbrella == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track92\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track92\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in ["declRangeExt.find?", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 1710", "roots.size == 1711",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and "Parser.parseCommand input" in audit and "input.atEnd state.pos" in audit
          and audit.count(tail) == 1 and audit.rstrip().endswith(tail), "audit final command")
    return len(names), check_defs(entries, fields, visible)


def python_inventory(source):
    """Determine lexical scopes first, then follow reaching definitions in evaluation order."""
    tree = ast.parse(source)
    functions = (ast.FunctionDef, ast.AsyncFunctionDef)
    comps = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    local, glob, nonlocal_names = {}, {}, {}
    declarations, stacks, headers = [], {}, {}

    def scope(key, names=()):
        local[key], glob[key], nonlocal_names[key] = set(names), set(), set()
        return key

    def visit(node, stack):
        stacks[node] = stack
        current = stack[-1]
        bound = local[current]

        def walk(child, context=stack):
            if child is not None:
                if node in headers and context[-1] is not node:
                    headers[node].append(child)
                visit(child, context)

        if isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            headers[node] = []
            if isinstance(node, functions):
                declarations.append(node)
            if isinstance(node, ast.TypeAlias):
                bound.add(node.name.id)
            elif not isinstance(node, ast.Lambda):
                bound.add(node.name)
                for item in node.decorator_list:
                    walk(item)
            # PEP 695 names cover bounds, defaults, annotations and body, excluding decorators.
            outer = stack
            if params := getattr(node, "type_params", ()):
                outer += (scope(("type", node), (p.name for p in params)),)
                for param in params:
                    walk(param.bound if isinstance(param, ast.TypeVar) else None, outer)
                    walk(param.default_value, outer)
            if isinstance(node, ast.TypeAlias):
                walk(node.value, outer)
                return
            inner = outer + (scope(node),)
            if isinstance(node, ast.ClassDef):
                for item in (*node.bases, *node.keywords):
                    walk(item, outer)
            else:
                args = node.args
                for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs, args.vararg, args.kwarg):
                    if arg is not None:
                        local[node].add(arg.arg)
                        walk(arg.annotation, outer)
                for item in (*args.defaults, *args.kw_defaults):
                    walk(item, outer)
                walk(getattr(node, "returns", None), outer)
            for stmt in [node.body] if isinstance(node, ast.Lambda) else node.body:
                walk(stmt, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk(gen.iter, inner if i else stack)
                walk(gen.target, inner)
                for cond in gen.ifs:
                    walk(cond, inner)
            for item in [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]:
                walk(item, inner)
            return
        if isinstance(node, ast.NamedExpr):
            dest = next(s for s in reversed(stack) if not isinstance(s, comps))
            stacks[node.target] = stack[:stack.index(dest)+1]
            local[dest].add(node.target.id)
            walk(node.value)
            return
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
            bound.add(node.id)
        elif isinstance(node, ast.Global):
            glob[current].update(node.names)
        elif isinstance(node, ast.Nonlocal):
            nonlocal_names[current].update(node.names)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            bound.update(a.asname or a.name.split(".")[0] for a in node.names)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
            bound.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest:
            bound.add(node.rest)
        for child in ast.iter_child_nodes(node):
            walk(child)

    def resolve(stack, name):
        for s in reversed(stack):
            if isinstance(s, ast.ClassDef) and s is not stack[-1] and not isinstance(stack[-1], tuple):
                continue
            if name in glob[s]:
                return tree
            if name in local[s] and name not in nonlocal_names[s]:
                return s
        return None

    visit(tree, (scope(tree),))
    # Each state maps lexical slots to sets of reaching function declarations.
    # Defer bodies until a reference can call them. Capture the lexical cells at
    # that use, not at def time, and memoize contexts to close recursive cycles.
    pending, reached, seen, loops = [], set(), set(), []
    empty = frozenset()

    def schedule(values, state):
        for fn in values:
            if isinstance(fn, ast.ClassDef):
                continue
            context = {k: v for k, v in state.items() if k[0] in stacks[fn] or isinstance(k[0], ast.ClassDef)}
            key = fn, frozenset(context.items())
            if key not in seen:
                seen.add(key)
                pending.append((fn, context))

    def join(*paths):
        result = {}
        for path in paths:
            for key, values in path.items():
                result[key] = result.get(key, empty) | values
        return result

    def block(items, state, prefixes=None):
        for item in items:
            result = step(item, state)
            if prefixes is not None:
                prefixes.update(join(prefixes, state))
            if isinstance(item, (ast.Break, ast.Continue)):
                loops[-1][type(item)].append(state.copy())
            if result is None or isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                return False
        return True

    def step(node, state, alias=False):
        if node is None:
            return empty
        stack = stacks[node]

        def slot(name):
            return resolve(stack, name), name

        def store(target, values=empty):
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, ast.Attribute):
                owners = [c for c in step(target.value, state) if isinstance(c, ast.ClassDef)]
                for cls in owners:
                    state[cls, target.attr] = values if len(owners) == 1 else state.get((cls, target.attr), empty) | values
            else:
                step(target, state)

        def merge(*paths):
            result = join(*paths)
            state.clear()
            state.update(result)
            return empty if paths else None

        def read(values):
            reached.update(values)
            if not alias:
                schedule(values, state)
            return values

        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Load):
                key = slot(node.id)
                if isinstance(key[0], ast.ClassDef) and key not in state:
                    key = tree, node.id  # class bodies can fall back to globals before a store
                return read(state.get(key, empty))
            store(node)
        elif isinstance(node, ast.Attribute):
            if isinstance(node.ctx, ast.Load):
                owners = step(node.value, state)
                return read(empty.union(*(state.get((cls, node.attr), empty) for cls in owners
                                          if isinstance(cls, ast.ClassDef))))
            store(node)
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            block([*node.args, *node.keywords], state)
            schedule(callee, state)  # arguments may update a captured cell
        elif isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            # Defaults, decorators and bases are evaluated in the defining scope.
            block(headers[node], state)
            if isinstance(node, ast.TypeAlias):
                state[slot(node.name.id)] = empty
                return empty
            if isinstance(node, ast.Lambda):
                return read(frozenset([node]))
            if isinstance(node, ast.ClassDef):
                block(node.body, state)
            state[slot(node.name)] = frozenset([node])
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, all(isinstance(t, (ast.Name, ast.Attribute)) for t in targets))
                for target in targets:
                    store(target, values)
                if isinstance(node, ast.NamedExpr):
                    return read(values)
            if isinstance(node, ast.AnnAssign):
                step(node.annotation, state)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                reached.update(state.get(slot(node.target.id), empty))
            elif isinstance(node.target, ast.Attribute):
                owners = step(node.target.value, state)
                reached.update(*(state.get((c, node.target.attr), empty) for c in owners if isinstance(c, ast.ClassDef)))
            step(node.value, state)
            store(node.target)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                state[slot(item.asname or item.name.split(".")[0])] = empty
        elif isinstance(node, (ast.If, ast.IfExp)):
            step(node.test, state)
            paths = []
            for arm in (node.body, node.orelse):
                path = state.copy()
                if block(arm if isinstance(arm, list) else [arm], path):
                    paths.append(path)
            return merge(*paths)
        elif isinstance(node, ast.BoolOp):
            step(node.values[0], state)
            path = state.copy()
            for item in node.values[1:]:
                step(item, path)
                merge(state, path)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Iterate to a fixed point. A break bypasses else, a continue feeds
            # the next iteration, and a possibly empty iterable permits zero trips.
            loop = isinstance(node, ast.While)
            step(node.test if loop else node.iter, state)
            nonempty = not loop and isinstance(node.iter, (ast.Tuple, ast.List, ast.Set)) and any(
                not isinstance(x, ast.Starred) for x in node.iter.elts)
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop:
                    step(node.target, path)
                loops.append({ast.Break: exits, ast.Continue: back})
                if block(node.body, path):
                    back.append(path)
                loops.pop()
                if not back:
                    break
                path = join(*back)
                if loop:
                    step(node.test, path)
                combined = join(state, path)
                if combined == state:
                    break
                merge(combined)
            if nonempty:
                merge(*back)
            infinite = loop and isinstance(node.test, ast.Constant) and node.test.value
            if not infinite and (back or not nonempty) and block(node.orelse, state):
                exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            # Handlers may see bindings from any prefix of the protected block.
            prefixes, normal, paths = state.copy(), state.copy(), []
            if block(node.body, normal, prefixes) and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers:
                path = prefixes.copy()
                step(handler.type, path)
                if handler.name:
                    path[slot(handler.name)] = empty
                if block(handler.body, path):
                    if handler.name:
                        path[slot(handler.name)] = empty
                    paths.append(path)
            if not paths:
                block(node.finalbody, normal)
                return None
            merge(*paths)
            if not block(node.finalbody, state):
                return None
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths = []
            for case in node.cases:
                path = state.copy()
                step(case.pattern, path)
                step(case.guard, path)
                if block(case.body, path):
                    paths.append(path)
                if not case.guard and isinstance(case.pattern, ast.MatchAs) and not case.pattern.pattern:
                    break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            step(node.generators[0].iter, state)
            path = state.copy()
            for i, gen in enumerate(node.generators):
                if i:
                    step(gen.iter, path)
                step(gen.target, path)
                block(gen.ifs, path)
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            # Eager unfiltered literal comprehensions execute their body at least once.
            certain = not isinstance(node, ast.GeneratorExp) and all(
                not gen.ifs and isinstance(gen.iter, (ast.List, ast.Set, ast.Tuple))
                and any(not isinstance(e, ast.Starred) for e in gen.iter.elts) for gen in node.generators)
            if certain:
                merge(path)
            else:
                merge(state, path)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                state[slot(node.name)] = empty
            if isinstance(node, ast.MatchMapping) and node.rest:
                state[slot(node.rest)] = empty
            if not block(ast.iter_child_nodes(node), state):
                return None
        return empty

    block(tree.body, {})
    while pending:
        fn, context = pending.pop()
        block([fn.body] if isinstance(fn, ast.Lambda) else fn.body, context)
    unused = [fn.name for fn in declarations if fn not in reached]
    check(not unused, f"unused Python function {unused}")


def python_controls(cases):
    source = Path(__file__).read_text()
    for name, site, indent in [("message", "def check(", ""), ("product", "from itertools import " "combinations, permutations, product", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{indent}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    for body in [
        "[(dead := i) for i in (1,)]\ndead()", "with cm as dead: pass\ndead()",
        "dead = 1; dead", "dead, x = pair; dead", "dead: int = 1; dead", "del dead; dead",
        "def dead(): return 1\ndead()", "class dead: pass\ndead()", "import dead\ndead",
        "from math import prod as dead\ndead", "(dead := 1); dead", "with cm as dead: dead",
        "for dead in [1]: pass\ndead", "while True:\n    dead = 1\n    break\ndead",
        "def inner(x): return dead()\ninner(dead := 1)",
        "for dead in xs: dead", "while flag:\n    dead = 1\n    print(dead)",
        "if flag: dead = 1\nelse: dead = 2\ndead", "try: dead = 1\nexcept: dead = 2\ndead",
        "try: work()\nfinally: dead = 1\ndead", "try: work()\nexcept Exception as dead: print(dead)",
        "match x:\n    case 0: dead = 1\n    case _: dead = 2\ndead",
        "def inner(): return dead()\nfrom math import prod as dead\ninner()",
        "def inner(): return dead()\nalias = inner\ndead = 2\nalias()",
        "inner = lambda: dead()\ndead = 1\ninner()",
        "def f(dead): return dead\nf(1)",
        "def f():\n    dead = 1\n    return dead\nf()",
        "def f(): return [dead for dead in (1,)]\nf()",
        "async def f(dead): return dead\nf(1)",
        "def f():\n    import sys as dead\n    return dead\nf()",
        "def f():\n    try: pass\n    except Exception as dead: return dead\nf()",
        "def f():\n    async def g(x=(dead := 1)): return x\n    return g(), dead\nf()",
        "def f(): return [(dead := i) for i in (1,)], dead\nf()",
        "def f():\n    match 1:\n        case dead: return dead\nf()",
        "def f():\n    match []:\n        case [*dead]: return dead\nf()",
        "def f():\n    match {}:\n        case {**dead}: return dead\nf()",
        "def f(): return (lambda dead: dead)(1)\nf()",
        "def f():\n    g = lambda x=(dead := 1): x\n    return dead\nf()",
        "def f():\n    def g(x=(dead := 1)): return x\n    return g(), dead\nf()",
        "type A[dead] = list[dead]",
        "def f[dead](x: dead): return dead\nf(1)",
        "def f():\n    type dead = int\n    return dead\nf()",
        "def f():\n    dead = 1\n    def g():\n        nonlocal dead\n        return dead\n    return g()\nf()",
    ]:
        cases.append((python_inventory, (dead + body,), "unused Python function ['dead']"))
    for source in [
        "def f():\n    def dead(): pass\n    with cm as dead: pass\n    dead()\nf()",
        "def f():\n    def dead(): pass\n    match x:\n        case dead: return dead\nf()",
        "def f():\n    def dead(): pass\n    del dead\n    return dead\nf()",
        "class C:\n    def dead(): pass\n    def dead(): pass\nC.dead()",
        "class C:\n    def dead(): pass\n    dead = 1\n    dead",
        "class C:\n    def dead(self): pass\nC.dead = 1\n_ = C.dead",
        "class C:\n    def dead(self): pass\nD = C\nD.dead = 1\n_ = C.dead",
        "class C:\n    def dead(self): pass\ndel C.dead\n_ = C.dead",
        "class C:\n    def dead(self): pass\nC.dead, x = 1, 2\n_ = C.dead",
        "class C:\n    def dead(self): pass\ndef live(): return 1\nC.dead = live\n_ = C.dead",
        "def f():\n    def dead(): pass\n    def g(): return dead()\n    dead = 1\n    g()\nf()",
        "def prod(): pass\ndef inner(): return prod()\nfrom math import " "ceil, prod\ninner()",
        "def f(): return g()\ndef g(): return f()",
        "def f():\n    def inner(): return 1\n    return 0\nf()",
        "def f():\n    def inner(): return 1\n    return inner()\n"
        "def g():\n    def inner(): return 2\n    return 0\nf(); g()",
    ]:
        cases.append((python_inventory, (source,), "unused Python function"))
    for source in [
        "class C:\n    def f(self): pass\nD = C\nD.f(None)",
        dead + "[(dead := i) for i in xs]\ndead()",
        "def a(): return b()\ndef b(): return 1\na()",
        "def a(): return b()\ndef b(): return a()\na()",
        "def outer():\n    def a(): return b()\n    def b(): return 1\n    a()\nouter()",
        "class C:\n    def f(): return g()\ndef g(): pass\nC.f()",
        "class C:\n    def f(): pass\n    f()\n    f = 1",
        "class C:\n    def f(self): pass\nif flag: C.f = 1\n_ = C.f",
        "class C:\n    def f(self): pass\nC.f += 1",
        "class C1:\n    def f(self): pass\nclass C2:\n    def f(self): pass\nD = C1 if flag else C2\nD.f = 1\n_ = C1.f; _ = C2.f",
        dead + "class C:\n    dead = dead()", dead + "for x in xs:\n    if x: break\nelse: dead = 1\ndead()",
        dead + "def inner(x): return dead()\ninner(dead())",
        dead + "x = dead(); dead = 2; print(x, dead)", dead + "dead = dead()",
        dead + "def inner(): return dead()\ninner()\nfrom math import prod as dead",
        dead + "def inner(): return dead()\ninner()\ndef dead(): pass\ninner()",
        dead + "if flag: dead = 2\ndead()", dead + "while flag: dead = 2\ndead()",
        dead + "try: dead = work()\nexcept: pass\ndead()", dead + "for dead in xs: pass\ndead()",
        dead + "match x:\n    case 0: dead = 1\ndead()", dead + "with dead() as dead: pass",
        dead + "if flag:\n    def dead(): pass\ndead()", dead + "(dead := dead())",
        "import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())",
        "def helper(): return 1\nasync def f(): return helper()\nf()",
        "def helper(): return 1\nasync def f(x=helper): return x\nf()",
        "def helper(): return 1\ng = lambda x=helper: x\ng()",
        "def deco(fn): return fn\n@deco\ndef f(): return 0\nf()",
        dead + "def f(*, dead=dead()): return dead\nf()",
        dead + "async def f(*, dead=dead()): return dead\nf()",
        dead + "def f(dead=dead()): return dead\nf()",
        dead + "def f(*dead: dead): return dead\nf()",
        dead + "def f(**dead: dead): return dead\nf()",
        dead + "def f():\n    def g(): return dead()\n    return g()\nf()",
        dead + "def f(dead: dead): return dead\nf(0)",
        dead + "def f() -> dead: return 0\nf()",
        dead + "f = lambda dead=dead(): dead\nf()",
        dead + "[dead for dead in (dead(),)]",
        dead + "def f():\n    global dead\n    return dead()\nf()",
        "def f():\n    def g(): return 1\n    def h():\n        nonlocal g\n        return g()\n    return h()\nf()",
        dead + "type A[T: dead] = list[T]",
        dead + "type A[T = dead] = list[T]",
        dead + "type A = dead",
    ]:
        python_inventory(source)


def controls(files, data):
    # Each failure must be from the intended guard, including the specific dead name.
    a, b = "Track92A.lean", "Track92B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track92"
    fixture = {
        AUDIT: files[AUDIT],
        MASTER: imports + "A\n" + imports + "B\n" + pre +
        "theorem " + CAP + " : (type_of% @ok) ∧ (type_of% @ok2) := ⟨@ok, @ok2⟩\nend " + PRE,
        a: pre + "theorem ok : True := trivial\n",
        b: pre + "theorem ok2 : True := trivial\n",
    }
    inventory(fixture)
    tests = []
    for word in FORBIDDEN:
        tests.append((a, "-- " + word.upper(), "banned"))
    tests += [(a, "-- " + URI, "URL"), (a, "\n"*1500, "LOC")]
    quote = "example : Char := '\"'\n"
    for kind in ("lemma", "theorem"):
        tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl", "public proof coverage"))
        tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl\n" + quote,
                      "public proof coverage"))
    chars = r"""'c' '"' '\'' '\\' '\x22' '\u0022' '\U00000022'"""
    for literal in chars.split():
        check(clean(literal) == " "*len(literal), "character masking")
    primes = "private def x' := 1\nprivate theorem good (k' : Nat) : x' + k' = 1 + k' := rfl"
    check(clean(primes) == primes, "identifier primes")
    inventory({**fixture, a: fixture[a] + "\n".join("example : Char := " + c for c in chars.split()) +
               "\n" + primes})
    for header in ["lemma missed", "public protected theorem\n lost", "@[simp [f [g [h]]]]\n"
                   "@[simp]\npublic\nprotected\nlemma\n «has spaces»", "theorem «def theorem»"]:
        tests.append((a, header + " : True := trivial", "public proof coverage"))
    for k in ["def", "lemma", "theorem", "abbrev", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        "(h : True ∧ True) : True := by\n  rcases h with ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => exact dead",
        "(n : Nat) : True := by\n  cases n\n  case zero => trivial\n  case\n    succ dead => have : dead = dead := rfl; trivial",
        ": True → True := by\n  intro\n    dead\n  exact dead",
        ": True → True → True := by\n  intro a\n    dead\n  exact dead",
        ": True → True := by\n  intros\n    dead\n  exact dead",
        ": True ∧ True → True := by\n  rintro ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  obtain ⟨\n    dead, _⟩ := h\n  exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k\n    dead =>\n    exact dead",
        "(n : Nat) := match n with\n  | 0 => 0\n  | Nat.succ\n    dead => dead",
        "(h : True ∧ True) : True := by\n  have ⟨dead, _⟩ : True ∧ True := h\n  exact dead",
        "(h : True ∧ True) : True := by\n  rcases h\n    with ⟨dead, _⟩\n  exact dead",
        "(n : Nat) : True := by\n  induction n\n  case zero => trivial\n  case succ dead ih =>\n"
        "    have : dead = dead := rfl\n    exact ih",
        ": True := (fun (_ : 1 = 1) dead => dead) rfl trivial",
        "(h : Nat × Nat) : h.1 = h.1 := by\n  let (dead, _) : Nat × Nat := h\n  exact Eq.refl dead",
        "(h : (True ∧ True) ∧ True) : True := by\n  obtain ⟨⟨dead, _⟩, _⟩ := h\n  exact dead",
        ": True := (fun ((dead, _), _) => dead) ((trivial, 0), 0)",
        ": True ∧ True → True := by\n  rintro ⟨dead, _⟩\n  exact dead",
        ": ∀ (x : Nat) (dead : Nat), dead = dead := by intros; rfl",
        "(h : True ∨ True) : True := by\n  rcases h with _ | dead\n  · trivial\n  · exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k dead => exact dead",
        "(dead : Nat) : Nat := dead", "(dead) := dead", "dead := dead",
        ": Nat := by\n  let dead := 0\n  exact dead",
        ": Nat := by\n  have dead : Nat := 0\n  exact dead",
        ": Nat := by\n  by_cases dead : True <;> exact 0",
        ": Nat := by\n  cases dead : x <;> simp [dead]",
        ": Nat := if dead : True then 0 else 1",
        ": Nat := by\n  rcases h with ⟨dead, a⟩\n  exact dead",
        ": Nat := by\n  obtain ⟨dead, a⟩ := h\n  exact dead",
        ": Nat := ∑ dead ∈ xs, dead", ": Nat := f (dead := 1)",
        ": Nat := (fun (dead) => dead) 0", ": Nat := (fun (x) (dead) => dead) 0 0",
        ": Nat := (fun dead => dead) 0", ": Nat := (fun ⟨x, dead⟩ => dead) h",
        ": Nat := match a with | some dead => dead | none => 0",
        ": Nat := by\n  let some dead := x | exact 0\n  exact dead",
        ": R := { r with dead := 0 }", ": R := { r with dead }", ": R := { dead := 1 }",
        ": Nat := Other.dead", ": Nat := val.dead", ': String := "dead" /- outer /-dead-/ -/',
        ": Nat := 0 -- dead", ": Nat := by\n  let foo (dead) := dead\n  exact foo 0",
        "(x : T) := fun y => (fun (dead : T) => dead) y",
    ]:
        tests.append((a, decl + "private theorem fake " + body, "unused declarations ['dead']"))
    tests += [
        (a, "private theorem prior : dead = 0 := rfl\n" + decl, "unused declarations ['dead']"),
        (a, "namespace Probe\n" + decl + "end Probe\nprivate theorem foo := dead", "unused declarations ['Probe.dead']"),
        (a, "def x.dead := 0\nprivate theorem use (x : X) := x.dead", "unused declarations ['x.dead']"),
        (a, "def univ.toList := 0\nprivate theorem use := univ.toList", "unused declarations ['univ.toList']"),
        (MASTER, "\n" + pre + "lemma more : True := trivial", "capstone declaration"),
    ]
    method = "structure Box where\n  field : Nat\ndef Box.dead (s : Box) := s.field\n"
    for body in [
        "(v : Other) := v.dead", "(v : Other) := by\n  exact v.dead\n  let v : Box := h",
        "(v : Box) := by\n  let v : Other := t\n  exact v.dead",
        "(v : Box) := by\n  let v := t\n  exact v.dead",
        "(v : Other) := ((fun (v : Box) => v.field) h, v.dead)",
        "(v : Other) := by\n  have h (v : Box) := v.field\n  exact v.dead",
        "(v : Other) := by\n  have h := by\n    let v : Box := z\n    exact v.field\n  exact v.dead",
        "(v : Other) := (v.dead, (fun (v : Box) => v.field) h)",
        "(v : Box) := (fun (v : Other) => v.dead) h",
        "(v : Box) := (fun v => v.dead) h",
        "(s : Box) (v : Other) := v.dead",
    ]:
        tests.append((a, method + "private theorem fake " + body, "unused declarations ['Box.dead']"))
    for body in ["(v : Box) := v.dead", ":= (fun (v : Box) => v.dead) h",
                 ":= by\n  let v : Box := h\n  exact v.dead", ":= Box.dead h"]:
        inventory({**fixture, a: fixture[a] + method + "private theorem good " + body})
    other = "structure Other : Type where\n  dead : True\n"
    for shadow in ["rcases h with ⟨\n    x, _⟩", "cases h\n  case mk\n    x _ =>",
                   "cases h with\n  | mk\n    x _ =>", "obtain ⟨\n    x, _⟩ := h",
                   "let\n    x : Other := h.1", "have ⟨\n    x, _⟩ := h",
                   "rcases h with ⟨x, _⟩", "rcases h\n    with ⟨x, _⟩", "obtain ⟨x, _⟩ := h",
                   "cases h with\n  | mk x _ =>", "let (x, _) : Other × Nat := h", "have ⟨x, _⟩ := h",
                   "let x := h.1", "have x := h.1"]:
        use = "private theorem fake (x : Box) (h : Other × Nat) : True := by\n  let _ := x.field\n  " + shadow
        use += (" " if shadow.endswith("=>") else "\n  ") + "exact x.dead"
        tests.append((a, method + other + use, "unused declarations ['Box.dead']"))
    for term in ["intro\n    x\n  exact x.dead", "intros\n    x\n  exact x.dead", "exact fun\n    x => x.dead"]:
        use = "private theorem fake (x : Box) : Other → True := by\n  let _ := x.field\n  " + term
        tests.append((a, method + other + use, "unused declarations ['Box.dead']"))
    tests += [
        (a, decl + "namespace Inner\ndef dead := 1\nprivate theorem t : dead = 1 := rfl\nend Inner",
         "unused declarations ['dead']"),
        (a, method + "namespace Inner\nstructure Box where\n  dead : True\n"
         "private theorem t (x : Box) : True := x.dead\nend Inner", "unused declarations ['Box.dead']"),
        (AUDIT, "\nprivate def dead : Nat := 23\n", "audit final command"),
        (AUDIT, "\n#check Nat\n", "audit final command"),
        (AUDIT, '\n"more"\n', "audit final command"),
    ]
    for body in ["(v : Box) := ((fun (v : Other) => v.dead) t, v.dead)",
                 "(v : Box) := by\n  have h := by\n    rcases p with ⟨v,_⟩\n    exact v.other\n  exact v.dead",
                 "(v : Box) := by\n  let v := v.dead\n  exact v"]:
        inventory({**fixture, a: fixture[a] + method + "private theorem good " + body})
    for body in ["by\n  intro\n    h\n  exact dead", "by\n  rcases h with ⟨\n    a, b⟩\n  exact dead",
                 "match x with\n  | some\n    dead => dead\n  | none => dead",
                 "by\n  cases h with\n  | inl\n    dead => exact dead\n  | inr h => exact dead",
                 "(fun dead => dead) dead", "let dead := dead; dead",
                 "by\n  let _ ← dead\n  pure ()", "by\n  have h := by\n    intro dead\n    exact dead\n  exact dead"]:
        inventory({**fixture, a: fixture[a] + decl + "private theorem good := " + body})
    cases = [(inventory, ({**fixture, file: fixture[file] + snippet},), category)
             for file, snippet, category in tests]
    audit = fixture[AUDIT].replace("def main", decl + "def main")
    for header in ["rcases h with ⟨\n      dead, _⟩", "cases h\n    case intro\n      dead _ =>"]:
        probe = "  let _ : True ∧ True → True := by\n    intro h\n    " + header
        probe += (" " if header.endswith("=>") else "\n    ") + "exact dead\n"
        changed = audit.replace("  Lean.initSearchPath", probe + "  Lean.initSearchPath")
        cases.append((inventory, ({**fixture, AUDIT: changed},), "unused declarations ['dead']"))
    inventory({**fixture, AUDIT: fixture[AUDIT] + "/- nested /- comment -/ -/\n-- done"})
    inline = re.sub(r"private def cap := [^\n]*\n", "", fixture[AUDIT])
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track92.track92_master_capstone", inline)
    inventory({**fixture, AUDIT: inline})
    cases.append((inventory, ({**fixture, AUDIT: inline.replace("def main", decl + "def main")},),
                  "unused declarations ['dead']"))
    local = {**fixture, a: fixture[a] + "def dead := 1\n",
             b: imports + "A\n" + fixture[b] + decl + "private theorem use : dead = 0 := rfl"}
    cases.append((inventory, (local,), "unused declarations ['dead']"))
    for old, new, why in [("@ok,", "@ok2,", "public proof coverage"), ("@ok)", "@ok2)", "public proof coverage"),
                          ("@ok,", "(by exact @ok),", "public proof coverage"),
                          ("public import", "import", "import coverage")]:
        cases.append((inventory, ({**fixture, MASTER: fixture[MASTER].replace(old, new)},), why))
    for marker in ["isDefEq", "declRangeExt.find?", "getProjectionFnInfo?", "trustLevel := 0", "pf.isConstOf",
                   "usedDefinitions env distinctNames", "usedDefinitions env (Std.HashSet.ofList locals)",
                   "distinctNames.insert n", "env.checked.get.constants", "moduleSizes.size",
                   "distinctNames.size == 1710", "roots.size == 1711", "row == (m,"]:
        cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT].replace(marker, "missing")},), "audit missing"))
    for hidden, link in [(False, False), (True, True), (False, True)]:
        test = {**fixture, a: fixture[a] + (decl if hidden else decl.removeprefix("private ")),
                b: ((imports + "A\n") if link else "") + fixture[b] + "private theorem use := dead"}
        if hidden or not link:
            cases.append((inventory, (test,), "unused declarations ['dead']"))
        else:
            inventory(test)
    cases.append((inventory, ({**fixture, a: imports + "A\n" + fixture[a]},), "import DAG"))
    python_controls(cases)
    for key in HASHES:
        cases.append((provenance, ({**data, key: data[key] + b"!"},), "Stage 1 hash"))
    for i, (test, args, expected) in enumerate(cases):
        try:
            test(*args)
        except ValueError as err:
            check(str(err).startswith(expected), f"control {i} expected {expected}, got {err}")
        else:
            raise AssertionError(f"control {i} survived, expected {expected}")
    return len(cases)


def components(n, edges, removed):
    graph = [set() for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        if j not in removed:
            graph[a].add(b)
            graph[b].add(a)
    todo = set(range(n))
    while todo:
        stack = [todo.pop()]
        part = set(stack)
        while stack:
            fresh = graph[stack.pop()] & todo
            todo -= fresh
            stack.extend(fresh)
            part.update(fresh)
        yield part


def mask(vertices):
    return sum(1 << v for v in set(vertices))


def board(files, name, edges, demands):
    raw = files["Track92Boards.lean"].split("def " + name + " : Board where")[1]
    for field, data in [("edges", edges), ("pairs", demands)]:
        actual = ast.literal_eval(raw.split(field + " := ")[1].splitlines()[0])
        check(actual == data, name + " " + field)


def heawood(files, frozen):
    edges, demands = [], []
    for x, y in product(range(1, 8), repeat=2):
        (demands if (x & y).bit_count() % 2 else edges).append((x-1, y+6))
    board(files, "heawood", edges, demands)
    # Incidence determines the image of each line from its three points.
    lines = {frozenset(a for a, b in edges if b == j): j for j in range(7, 14)}
    group = []
    for perm in permutations(range(7)):
        dual = [lines.get(frozenset(perm[a] for a in line)) for line in lines]
        if None not in dual:
            g = perm + tuple(dual)
            group.extend((g, tuple((v+7) % 14 for v in g)))
    orbit, reps = {}, []
    for m in range(1 << 14):
        if m not in orbit:
            for g in group:
                image = mask(g[v] for v in range(14) if m >> v & 1)
                orbit[image] = len(reps)
            reps.append(m)
    check((len(group), len(set(group)), len(reps)) == (336, 336, 146), "automorphisms")
    geo = files["Track92Geometry.lean"]
    check(ast.literal_eval(geo.split("def representatives : List ℕ := ")[1].splitlines()[0]) == reps,
          "orbit order")

    stored = [int(n) for n in re.findall(r"^  ⟨(\d+),\d+,\d+,\d+,\d+⟩", geo, re.M)]
    check(stored == sorted(sum(v << (6*i) for i, v in enumerate(g)) for g in group),
          "packed permutations")

    def touched(m):
        return {i for i, e in enumerate(edges) if mask(e) & m}

    def live(m):
        return [c for c in components(14, edges, touched(m)) if any(set(d) <= c for d in demands)]

    def forced(m):
        groups = live(m)
        return {j for j, d in enumerate(demands) if not any(set(d) <= c for c in groups)}

    pt = files["Track92Point.lean"]
    point = ast.literal_eval(pt.split("def point : List ℕ := ")[1].splitlines()[0])
    check(tuple(point) == frozen["POINT"] and point[0] == 72, "point coordinates")

    samples = ast.literal_eval(pt.split("def samples : List (ℕ × ℕ × ℕ) := ")[1].splitlines()[0])
    values = {m: i for m, i, _ in samples}
    check(len(values) == len(samples) and all(orbit[m] == i for m, i in values.items()), "point lookups")

    def h(m):
        check(m in values, "missing sample")
        return point[orbit[m]] if m else 0

    def mi(a, b, z=0):
        return h(a | z) + h(b | z) - h(z) - h(a | b | z)

    a, b = 455, 9091
    check((mi(a, b), len(forced(a) & forced(b))*point[0]) == (1842, 1872), "overlap")
    profile = [mi(1, 14, z) for z in [0, 1792, 2048]] + [mi(1792, 2048)]
    check(profile == [260, 10, 129, 112] and profile[0]-sum(profile[1:]) == 9, "Ingleton")
    costs = [mi(1 << u, 1 << v, 1) for u, v in demands if u]
    check(costs == [44]*24 and point[-1]-h(1)-sum(costs) == 432, "conditional deficit")
    print("PASS 336 permutations, 146 orbits, old point gaps 30/256, 9/256 and 432/256")

    raw = files["Track92Heawood.lean"]
    multipliers = re.findall(r"(\d+) \* row(\d+) H", raw)
    check([int(j) for _, j in multipliers] == list(range(47)), "weighted row order")
    check(Counter(r[1] for r in frozen["DUAL"]) == {"s": 25, "d": 18, "c": 3, "partition": 1}, "mix")
    coeff = Counter()

    def add(m, sign):
        for part in live(m):
            idx = orbit[16383 ^ mask(part)]
            coeff[idx or "B"] += sign * (1 if idx else 28)

    def subtract_cmi(t, u, v, weight):
        check(not t & mask([u, v]) and 0 <= u < v < 14, "conditioning")
        for piece in (0, 1 << u, 1 << v, mask([u, v])):
            add(t | piece, weight if piece.bit_count() == 1 else -weight)

    for j, (w, kind, *args) in enumerate(frozen["DUAL"]):
        body = raw.split(f"private theorem row{j} :")[1].split("include")[0]
        check(w > 0 and w == int(multipliers[j][0]), "row multiplier")
        if kind == "d":
            m, *sets = args
            pairs = [(i, d) for i, d in enumerate(demands) if not mask(d) & m]
            claimed = ast.literal_eval(re.search(rf"adaptive_decoder H {m} \((\[.*?\]) :", body)[1])
            check(claimed == [(i, t) for (i, _), t in zip(pairs, sets, strict=True)], "adaptive row")
            add(m, w)
            for (_, (u, v)), t in zip(pairs, sets, strict=True):
                check(t | m == m, "conditioning subset")
                subtract_cmi(t, u, v, w)
        elif kind == "s":
            check("cmi_nonneg H " + " ".join(map(str, args)) + "\n" in body, "CMI row")
            subtract_cmi(*args, w)
        elif kind == "c":
            u, v = args
            shared = forced(u) & forced(v)
            check(f"common_named H {u} {v} (fun j => ({mask(shared)} : ℕ)" in body, "shared row")
            for m, sign in [(u, w), (v, w), (u | v, -w)]:
                add(m, sign)
            coeff["B"] += w * (len(shared)-28)
        else:
            blocks = [138, 273, 1540, 6208, 8224]
            check(str(blocks).replace(" ", "") + " 12 " in body, "partition row")
            check(sum(blocks) == 16383 and sum(m.bit_count() for m in blocks) == 14 and
                  sum(len(touched(m)) for m in blocks) == 21+12, "crossing price")
            for m in blocks:
                add(m, -w)
            coeff["B"] += 112*w
            coeff["M"] -= 12*w
    check(coeff == Counter(B=168*36900499, M=-168*9942840) and
          f'finalRow : {coeff["B"]} * B - {-coeff["M"]} * M ≤ 0' in raw, "integer cancellation")
    check(F(9942840, 36900499) < F(9, 32), "rate comparison")
    print("PASS 47 rows, 168*(36900499 B - 9942840 M)")


def tutte(files):
    pts = [set(p) for p in combinations(range(6), 2)]
    lines = [set(c) for c in combinations(range(15), 3) if len(set.union(*(pts[i] for i in c))) == 6]
    edges = [(a, i+15) for i, line in enumerate(lines) for a in sorted(line)]
    demands = [(i, j) for i, j in combinations(range(15), 2) if pts[i] & pts[j]]
    demands += [(i+15, j+15) for i, j in combinations(range(15), 2) if not lines[i] & lines[j]]
    board(files, "tutte", edges, demands)

    def cross(data, s):
        return {i for i, (a, b) in enumerate(data) if (a in s) != (b in s)}

    raw = files["Track92Quartets.lean"]
    charts = []
    for six in combinations(range(15), 6):
        side = set(six) | {i+15 for i, line in enumerate(lines) if len(line.intersection(six)) > 1}
        y, f = cross(edges, side), cross(demands, side)
        if len(y) == 9 and len(f) == 72:
            charts.append((side, y, f))
    check([(mask(s), mask(y), mask(f) << 45) for s, y, f in charts] ==
          [tuple(map(int, t)) for t in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", raw)], "cut table")
    check(len(charts) == 10 and Counter(e for _, y, _ in charts for e in y) ==
          Counter({e: 2 for e in range(45)}), "two cuts per edge")
    pairs = {(i, j): charts[i][1] & charts[j][1] for i, j in combinations(range(10), 2)}
    check(all(len(y) == 1 for y in pairs.values()), "pair intersection")
    groups, inner, outer, uncovered = [], Counter(), Counter(), Counter()
    for q in combinations(range(10), 4):
        missing = set(range(120)).difference(*(charts[i][2] for i in q))
        if not missing:
            continue
        uncovered.update(missing)
        core = set.union(*(pairs[p] for p in combinations(q, 2)))
        check(len(missing) == 4 and len(core) == 6, "quartet")
        groups.append((q, core, [demands[d] for d in sorted(missing)]))
        for i in q:
            inner[i, mask(charts[i][1] & core)] += 1
    check(uncovered == Counter(range(120)) and len(groups) == 30 and
          len(inner) == 120 and all(m.bit_count() == 3 for _, m in inner), "inner triples")
    table = [list(map(int, re.findall(r"\d+", row))) for row in raw.splitlines() if "⟨getCut " in row]
    for (q, core, free), row in zip(groups, table, strict=True):
        endpoints = set().union(*free)
        union = set.union(*(charts[i][1] for i in q))
        check(len(endpoints) == 8 and list(q) == row[:4], "free terminals")
        islands = []
        for a, b in combinations(q, 2):
            seen = charts[a][1] | charts[b][1]
            e, = core - seen
            island, = (part for part in components(30, edges, seen) if edges[e][0] in part)
            check(set(edges[e]) <= island and not island & endpoints, "component replay")
            islands.append(mask(island))
        check(islands == row[8:], "island masks")
        chosen = {}
        for pick in product(*free):
            star = {e for e, uv in enumerate(edges) if set(uv).intersection(pick)}
            check(len(star) == 12 and star <= union and not star & core, "endpoint stars")
            keys = [(i, mask(star & charts[i][1])) for i in q]
            if all(key in inner for key in keys):
                outer.update(keys)
                chosen[mask(pick)] = mask(star)
        check(len(chosen) == 2 and chosen == dict(zip(row[4:6], row[6:8], strict=True)), "2 of 16")
    check(outer == inner + inner and F(108, 883) < F(9, 73) < F(11, 89), "double cover")
    print("PASS 10 cuts, 30 quartets, 180 pair replays, 60 stars, 120 triples twice, 108/883")
    twist(files, edges, demands, charts)


def twist(files, edges, demands, charts):
    raw = files["Track92Twist.lean"]
    route, hops = [ast.literal_eval(raw.split(f"def {n} : List ℕ := ")[1].splitlines()[0])
                   for n in ("detour", "hops")]
    check(len(hops) == len(set(hops)) == 12 and demands[17] == (route[0], route[-1]) and
          [edges[e] for e in hops] == [tuple(sorted(p)) for p in zip(route, route[1:])], "detour")
    seen = [y.intersection(hops) for _, y, _ in charts]
    check([i for i, (_, _, ds) in enumerate(charts) if 17 not in ds] == list(range(4)) and
          [seen[i] & seen[(i+1) % 4] for i in range(4)] == [{1}, {8}, {2}, {7}], "overlaps")

    def solve(indices, gain):
        for vals in product((1, 2), repeat=len(indices)):
            slots = {}
            if any(i >= 4 and v != 1 for i, v in zip(indices, vals)):
                continue
            for i, v in zip(indices, vals):
                for e in seen[i]:
                    slots.setdefault(e, set()).add((v*gain if (i, e) == (0, 1) else v) % 3)
            if all(len(values) == 1 for values in slots.values()):
                return [1] + [next(iter(slots.get(e, {1}))) for e in hops]
        return None

    profiles = set()
    for gain in (1, 2):
        for k in (2, 3):
            for sub in combinations(range(10), k):
                co = solve(sub, gain)
                check(co and all(co), "local lift")
                support = mask(i for i, x in enumerate(co) if x % 3)
                profiles.add(bytes(int(bool(s & support)) for s in range(8192)))
        for n in (4, 10):
            check(bool(solve(range(n), gain)) == (gain == 1), "global lift")
    check(profiles == {bytes([0] + [1]*8191)}, "scalar rank profile")
    check([any(all(not (s >> i & 1) or p[i] < p[(i+1) % 3] for i in range(3))
               for p in permutations(range(3))) for s in range(8)] == [True]*7 + [False], "cycle")
    print("PASS F3 45 pairs, 120 triples, identical 8192-byte ranks, twisted cycle impossible")


def pads():
    tables = set()
    for last in (1, 4):
        steps = [1]*7 + [last]
        windows, profile = [], []
        for i in range(8):
            slots = [-1] + [(i+k) % 8 for k in range(4)]
            atoms = []
            for x, pad in product(range(11), repeat=2):
                row = {-1: x, i: pad}
                for j in slots[1:4]:
                    row[(j+1) % 8] = (row[j] + x*steps[j]) % 11
                atoms.append(row)
            windows.append(atoms)
            for m in range(32):
                keep = [slot for k, slot in enumerate(slots) if m >> k & 1]
                count = len({tuple(row[j] for j in keep) for row in atoms})
                rank = min(len(keep), 2)
                check(count == 11**rank, "pad rank")
                profile.append(rank)
        for a, b in combinations(windows, 2):
            overlap = sorted(a[0].keys() & b[0].keys())
            x, y = [Counter(tuple(r[j] for j in overlap) for r in w) for w in (a, b)]
            check(x == y, "pad marginals")
        tables.add(bytes(profile))
        for delta in range(11):
            closes = sum((p+delta*sum(steps)) % 11 == p for p in range(11))
            check(closes == (11 if delta == 0 or last == 4 else 0), "pad closure")
    check(len(tables) == 1, "window ranks")
    print("PASS F11 window ranks and common marginals, 0 versus 11 starting pads at difference 1")


def binary(files):
    a, b, c = [[1 << (i+5*j) for i in range(5)] for j in range(3)]
    u, v, w, s = [[a[i] ^ b[i] for i in range(3)] + [a[4], b[4], a[0]],
                  [a[i] ^ c[i] for i in range(3)] + [a[3], c[4], a[1]],
                  [b[i] ^ c[i] for i in range(3)] + [b[3], c[3], b[2]],
                  [a[i] ^ b[i] ^ c[i] for i in range(3)] + [a[3] ^ b[3], a[4] ^ c[3], b[4] ^ c[4]]]
    for tag, expected in zip("UVWS", (u, v, w, s)):
        block = files["Track92Binary.lean"].split("def slot" + tag)[1].split("map_add'")[0]
        coords = re.findall(r"!\[[^\]]*\]|\b0\b", block.split("toFun z := ")[1])
        cols = [0]*6
        for j, expr in enumerate(coords):
            if expr != "0":
                for i, terms in enumerate(expr[2:-1].split(",")):
                    for k in re.findall(r"z (\d+)", terms):
                        cols[int(k)] ^= 1 << (5*j+i)
        check(cols == expected, "slot " + tag)

    def spans(known, want):
        basis = {}
        for x in known:
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            if x:
                basis[x.bit_length()] = x
        for x in want:
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            check(x == 0, "binary decoding")

    for fano in (False, True):
        if fano:
            u, v, w = [[x ^ y for x, y in zip(p, q)] for p, q in [(a, b), (a, c), (b, c)]]
            s = [x ^ y ^ z for x, y, z in zip(a, b, c)]
            spans(w+c, b)
            spans(u+a, b)
            spans(v+a, c)
        else:
            spans(u+v+w, a+b+c)
        spans(a+b, u)
        spans(a+c, v)
        spans(u+v if fano else b+c, w)
        spans(a+b+c, s)
        spans(s+w, a)
        spans(s+v, b)
        spans(s+u, c)
    print("PASS F2 code B=5 M=6, all local spans and receivers on both boards")


def main():
    check(os.sched_getaffinity(0) == {1}, "run pinned to CPU 1")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    files = {p.name: p.read_text() for p in [*FRONT.glob("Track92*.lean"), HERE/AUDIT]}
    for path in HERE.iterdir():
        if path.is_file():
            check(len(path.read_text().splitlines()) < 1500, "LOC " + path.name)
            check(URI not in path.read_text().lower(), "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (28, 124, 178), "component count")
    frozen = {node.targets[0].id: ast.literal_eval(node.value)
              for node in ast.parse(data["probe_leap16c.py"]).body
              if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
              and node.targets[0].id in {"POINT", "DUAL"}}
    heawood(files, frozen)
    tutte(files)
    binary(files)
    pads()
    print(f"PASS CPU 1, hashes 2/2, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data)} category-checked negative controls")


if __name__ == "__main__":
    main()
