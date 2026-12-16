#!/usr/bin/env python3
"""Track 99. Scope scanners adapted from the Track 96 verifier.
The replay is independent of Lean and the probe."""
import ast
import dis
import operator
import os
import re
from collections import Counter, namedtuple
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations, product
from operator import or_, xor
from pathlib import Path
from random import Random
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_19a_adaptive_period_3n_influence"
HASHES = {
    "SEAM_REPORT.md": "dc980f1b74f6d1e149a7bd70288b9de6ebd8ebe51201010d3bc18156ed46c05f",
    "probe_seam19a.py": "49caa328f5a44ebb3a0dda45ec41e179f0360c70ac1829f4fde8165fba803fd8",
}
DIGESTS = {
    "Track99.lean": "e41ba34c4f6424b3130b5843ada9b1a67bcee0bbd7872049ceddbb971dd5a4af",
    "Track99Checks.lean": "721a4ad31d9d3e30da25d781f98beffda4695a015d899df23b343a47428f65fb",
    "Track99Circuit.lean": "f12e144f7c80a2ea4474613d71e80a5cb99724c4c486dc363e9ac14220c35847",
    "Track99Cover.lean": "c11c4b12a0b98fb4b0045f5e8d09973898ec8a184f4da4e5c0f0427acddf490e",
    "Track99Flats.lean": "07125590b5d4d9fa2875f541d99956a8262218313c702eb71e1bbd1c10b1d4c5",
    "Track99Fourier.lean": "dd36debbda95bbbc76bb9ecd9923a08f806f8d521bdf6a9bc3a6e5a843640e30",
    "Track99Growth.lean": "4bb4295c2f8a8db3e17102df738d60235547b576455ae76f6a2eab550005b44f",
    "Track99History.lean": "436a07d56e4de25c6d6b3d820f7e3c4d236efb48635b97470b53ca3b4b0a270e",
    "Track99Mixture.lean": "4f4f4461ba413f800b4e617103f57b684e5eb5a480704b830815031b97863e04",
    "Track99Moments.lean": "1ba2a4ed4c94ee1cd3ffac7580cc32753ad7b110833d2378064b48df5228ed45",
    "Track99Periods.lean": "76263c9f02739aed90f8507df754f3a12259139dfc7f2f05c183a7676472b263",
    "Track99Pinning.lean": "a4dadf9dab71f453b62c601473841a4078715a832e0f418d9f4ee44d1d717288",
    "Track99Potential.lean": "0ff06e69e91843863aa605c0aead3016b7d27e1e9eb96e50e9916416260dec13",
    "Track99Rank.lean": "856aa4542cbea0614259a628c0bdd0ca6164d9dd55c6985ffb55343baea97964",
    "Track99Readout.lean": "d8634916c8efc7b976c0eb1ac4cbd9994dc7539f6f9d579e7249418ec0dfb9b8",
    "Track99Tensor.lean": "fc4783270f08133733ad6e6bf794e1f3fd8308175302492cbfa0f0e52c3c1980",
    "Track99Threshold.lean": "4d38daf5e40480b0bc49265e7c04f05bd97893b633d9c6ea92a0f71313bbe8ae",
    "Track99Tree.lean": "f6b9013589731a56b1f2658a0644729a9fb665ed574f558cd1ee288d0a5f8a05",
    "Track99Wedge.lean": "25791516f09357c6bd90982b23556a32b36cfb1858905c28b2f052ffa9fb5686",
    "Track99Witnesses.lean": "7576d0a63c4b79ae49e322a0480bac5e18cf4c384813517e1d13afb98b768f86",
    "Audit.lean": "78c828a434f953c5757959100a7509fe8aa6207cd9b94082e502fe0aa7b608ae",
    "BRIEF.md": "a0433c558fbbf91f5082c1ee72af511b3321b814c799bc62598ae5a74b6d1440",
    "PROOF_DRAFT.md": "76d11ddba23a969fddd1582f87ad8e93fa375ecaad7ada4e5005b32996aed915",
}
FORBIDDEN = ("sor" "ry ad" "mit ax" "iom native_" "decide un" "safe implemented_" "by ex" "tern "
             "max" "Heartbeats max" "RecDepth lint" "er.").lower().split()
URI = "file:" + "//"
IDENT = r"(?:«[^»\n]+»|[\w'₀-₉]+)"
NAME = IDENT + r"(?:\." + IDENT + r")*"
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
    r"((?:(?:private|public|protected|noncomputable|partial|meta|scoped|local)\s+)*)"
    r"(?:(namespace|end)[ \t]+(" + NAME + r")"
    r"|(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\s+(" + NAME + r"))"
)
KEYWORDS = set("""
by fun let have show from at with using only in do if then else match where return mut for while unless
continue pure rw rwa simp simpa dsimp exact exact_mod_cast apply refine intro rintro obtain choose cases
induction next subst specialize unfold change funext congr ext rcases decide kernel ring omega linarith
nlinarith positivity norm_num field_simp push_cast classical trivial rfl calc true false none some Type Prop
Sort Nat Int Bool Unit List Fin Option Finset Fintype Function ℕ ℚ ℤ _ by_cases
""".split())

def check(ok, message):
    if not ok:
        raise ValueError(message)

def verify_digests(raw):
    check(raw.keys() == DIGESTS.keys(), "source inventory")
    for name, expected in DIGESTS.items():
        check(sha256(raw[name]).hexdigest() == expected, "SHA-256 " + name)

def provenance(data):
    check({name: sha256(src).hexdigest() for name, src in data.items()} == HASHES, "Stage 1 hash")

CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|[^xuU\n]))'")

@lru_cache(maxsize=384)
def clean(text, mark_literals=False):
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
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\b")
MASTER = "Track99.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track99"
CAP = "track99_master_capstone"

@lru_cache(maxsize=384)
def strip_attrs(text):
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
    return subblock_end(text, 0, True, (":=", ":", "←", "|", "where"))

def subblock_end(text, pos, strict_less=False, stops=(), start=None):
    """Bound a tactic or expression by its brackets, separators and indentation."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = nested = lets = 0
    tokens = re.compile(r"«[^»]*»|\w+'*|\n[ \t]*|:=|=>|<;>|\S")
    for m in tokens.finditer(text, pos if start is None else start):
        i, c = m.start(), m[0]
        if c in CLOSE and not depth:
            return i
        depth += (c in OPEN) - (c in CLOSE)
        if depth:
            continue
        if c == "if":
            nested += 1
        elif c == "else" and nested:
            nested -= 1
        elif not nested and c == "let" and "else" in stops:
            lets += 1
        elif not nested and lets and c in (":=", ";", "in"):
            lets -= c != ":="
        elif not nested and (c in stops or not strict_less and c in (";", "in")):
            return i
        elif not nested and c.startswith("\n") and len(c)-1 < indent + (not strict_less):
            # A required operand may start even to the left of its header.
            if not (re.match(r"(?:\n|↦|=>|,|then\b|else\b)", text[m.end():])
                    or re.search(r"(?:[↦,λ=∧∨→↔]|[∀∃∑∏]!?|=>|\b(?:fun|then|else|let))\s*$", text[:i])):
                return i
    return len(text)

def binders(body, prior):
    """Each binding has a start, a scope end and an optional known receiver type."""
    events, sites = [(-1, len(body), var, ty) for var, ty in prior.items()], set()

    def record(pos, name, ty, end, start=None):
        if name != "_" and name not in KEYWORDS:
            sites.add(pos)
            events.append((pos if start is None else start, end, name, ty))

    def pattern(lo, hi, end, start=None):
        # Type annotations apply to a grouped binder, never its components.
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
        if m[1] == "let" and re.search(r"\bif\s+$", body[:m.start()]):
            # A pattern binding scopes over the success branch alone.
            sep = subblock_end(body, m.start(), stops=(":=",), start=lo)
            branch = subblock_end(body, m.start(), stops=("then",), start=sep + 2)
            if body.startswith("then", branch):
                end = subblock_end(body, m.start(), stops=("else",), start=branch+4)
                pattern(lo, sep, end, branch+4)
                continue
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

    arrows = ("=>", "↦")
    # Include continued headers, stopping before a sibling tactic or arm.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        arrow = subblock_end(body, m.start(), stops=(*arrows, "|", ":="), start=m.end())
        if body.startswith(arrows, arrow):
            end = subblock_end(body, m.start(), stops=("|",) if m[0] == "|" else (":=", "else"),
                               start=arrow + (1 if body[arrow] == "↦" else 2))
            pattern(m.end(), arrow, end)
    for m in re.finditer(r"\b(?:r?cases|intro|intros|rintro|rename_i|funext|ext|next)\b", body):
        if re.search(r"(?:\bcase|\|)\s*$", body[:m.start()]):  # constructor tag such as case intro
            continue
        hi = subblock_end(body, m.start(), stops=(*arrows, ":=", "<;>"))
        lo = m.end()
        if m[0] in ("cases", "rcases"):
            with_kw = re.compile(r"\bwith\b").search(body, lo, hi)
            if not with_kw or body.startswith(arrows, hi):
                continue
            lo = with_kw.end()
            while re.match(r"\n[ \t]*\|", body[hi:]):
                sibling = subblock_end(body, m.start(), stops=(*arrows, ":=", "<;>"), start=hi+1)
                if body.startswith(arrows, sibling):
                    break
                hi = sibling
        pattern(lo, hi, subblock_end(body, m.start(), True))
    for pat in (
        r"\b(?:by_cases|by_contra!?|set|for)\s+(" + IDENT + ")",
        r"\b(?:cases|if|match|induction)\s+(" + IDENT + r")\s*:(?!=)",
        r"\bchoose\s+(" + GROUP + r")\s+using\b",
        r"\bgeneralize\b[^\n;]*?=\s*(" + IDENT + ")",
        r"[∀∃∑∏]!?\s*(" + GROUP + r")\s*(?:,|:|∈|≤|≥|<|>)",
    ):
        for m in re.finditer(pat, body):
            term = m[0].startswith("if") or m[0][0] in "∀∃∑∏"
            pattern(m.start(1), m.end(1), subblock_end(body, m.start(), not term, (":=", "else") if term else ()))
    for m in re.finditer(r"[∀∃]!?\s*(?=[({⦃⟨])", body):
        comma = subblock_end(body, m.start(), stops=(",",))
        if body.startswith(",", comma):
            pattern(m.end(), comma, subblock_end(body, m.start(), stops=(":=", "else"), start=comma))
    events.sort(key=lambda event: event[0])
    return events, sites

def receiver_type(events, var, pos):
    # None is a real shadow with unknown type. False means no binding at all.
    return next((ty for start, end, name, ty in reversed(events) if name == var and start <= pos < end), False)

def parse(files):
    entries, imports, fields = [], {}, {}
    for file, raw in sorted(files.items()):
        check(len(raw.splitlines()) < 1500, "LOC " + file)
        check(URI not in raw.lower(), "URL " + file)
        check(not any(s in raw.lower() for s in FORBIDDEN), "banned " + file)
        text = flatten(strip_attrs(clean(raw)))
        text = re.sub(r"(?m)^attribute \[local instance\] ", "", text)
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track99\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track99."):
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
        if dot and value and value.kind in ("def", "abbrev", "opaque"):
            yield value.index
        elif target := resolve(m[0]):
            yield target.index

def check_defs(entries, fields, visible):
    # Resolve by declaration identity. Locals precede imports and children precede parents.
    public, previous, edges, defs = {}, {}, {}, {}
    roots, bindings = [], []
    for i, (file, ns, name, hidden, kind, part, prior) in enumerate(entries):
        sig = {m[2] for m in TYPED.finditer(part[:head_end(part)])}
        info = Binding(i, name, kind, sig)
        bindings.append(info)
        if not hidden:
            public.setdefault(file, {})[name] = info
        if kind in ("def", "abbrev", "opaque") and (file, name) != (AUDIT, "main"):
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

AUDIT_MARKERS = ["let signature := fmt.pretty 120", "remaining.startsWith signature", "declRangeExt.find?",
                   "typePins[count]?", "hash (reprStr ci.type) == typeHash", "hash text == textHash",
                   "liftTermElabM do signatures true", "signatures false", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants", ".opaqueInfo",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 307", "roots.size == 307", "unless seen.contains n",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track99\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track99\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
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
    declarations, stacks, headers, generators, mros = [], {}, {}, set(), {}

    def scope(key, names=()):
        local[key], glob[key], nonlocal_names[key] = set(names), set(), set()
        return key

    def visit(node, stack):
        stacks[node] = stack
        current, bound = stack[-1], local[stack[-1]]
        if isinstance(node, (ast.Yield, ast.YieldFrom)):
            generators.add(current)

        def walk(child, context=stack):
            if child is not None:
                if node in headers and context[-1] is not node:
                    headers[node].append(child)
                visit(child, context)

        if isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            headers[node] = []
            if isinstance(node, functions):
                declarations.append(node)
            if not isinstance(node, ast.Lambda):
                bound.add(node.name.id if isinstance(node, ast.TypeAlias) else node.name)
                for item in getattr(node, "decorator_list", ()):
                    walk(item)
            # PEP 695 names cover bounds, defaults, annotations and body, excluding decorators.
            outer = stack
            if params := getattr(node, "type_params", ()):
                outer += (scope(("type", node), (p.name for p in params)),)
                for param in params:
                    walk(param.bound if isinstance(param, ast.TypeVar) else None, outer)
                    walk(param.default_value, outer)
            if isinstance(node, ast.TypeAlias):
                return walk(node.value, outer)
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
                for item in (*args.defaults, *args.kw_defaults, getattr(node, "returns", None)):
                    walk(item, outer)
            for stmt in [node.body] if isinstance(node, ast.Lambda) else node.body:
                walk(stmt, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk(gen.iter, inner if i else stack)
                for child in (gen.target, *gen.ifs):
                    walk(child, inner)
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
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            (glob if isinstance(node, ast.Global) else nonlocal_names)[current].update(node.names)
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
    # Carry possible bindings through finalizers to the relevant loop or call.
    reached, active, cache, transfers = set(), set(), {}, []
    unknown, absent = frozenset([None]), object()

    def join(*paths):
        return {key: frozenset().union(*(p.get(key, frozenset([absent]) if isinstance(key[0], tuple) else unknown) for p in paths))
                for key in set().union(*paths)}

    def take(start):
        result = transfers[start:]
        del transfers[start:]
        return result

    comparisons = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt, ast.LtE: operator.le,
                   ast.Gt: operator.gt, ast.GtE: operator.ge, ast.Is: operator.is_, ast.IsNot: operator.is_not,
                   ast.In: lambda a,b: a in b, ast.NotIn: lambda a,b: a not in b}
    def comparison(expr, state=None):
        left, result = expr.left, True
        if state is not None:
            step(left, state)
        for op, right in zip(expr.ops, expr.comparators):
            if state is not None:
                step(right, state)
            a, b = constant(left), constant(right)
            try:
                if a is absent or b is absent:
                    result = absent
                elif not comparisons[type(op)](a, b):
                    return False
            except TypeError:
                return absent
            left = right
        return result

    @lru_cache(None)
    def constant(expr):
        # Inspect literals and compiler-folded values without executing source code.
        if isinstance(expr, ast.Compare):
            return comparison(expr)
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            return absent if (t := truth(expr.operand)) is None else not t
        if isinstance(expr, ast.IfExp):
            return absent if (t := truth(expr.test)) is None else constant(expr.body if t else expr.orelse)
        if isinstance(expr, ast.BoolOp):
            for item in expr.values:
                if (t := truth(item)) is None or t == isinstance(expr.op, ast.Or):
                    break
            return absent if t is None else constant(item)
        try:
            if isinstance(expr, (ast.UnaryOp, ast.BinOp)):
                ops = list(dis.get_instructions(compile(ast.Expression(expr), "", "eval")))
                if [op.opname for op in ops[1:]] in (["RETURN_CONST"], ["LOAD_CONST", "RETURN_VALUE"], ["LOAD_SMALL_INT", "RETURN_VALUE"]):
                    return ops[1].argval
            return ast.literal_eval(expr)
        except (ValueError, TypeError, SyntaxError):
            return absent

    @lru_cache(None)
    def truth(expr):
        if isinstance(expr, ast.BoolOp):
            stop, tests = isinstance(expr.op, ast.Or), set(map(truth, expr.values))
            return stop if stop in tests else None if None in tests else not stop
        if isinstance(expr, ast.IfExp):
            if (t := truth(expr.test)) is not None:
                return truth(expr.body if t else expr.orelse)
            return truth(expr.body) if truth(expr.body) == truth(expr.orelse) else None
        if literal_items(expr):
            return True
        return None if (v := constant(expr)) is absent else bool(v)

    def block(items, state, errors=None):
        for item in items:
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or constant(item.value) is not absent)
                pure |= isinstance(item, ast.Assign) and constant(item.value) is not absent and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure:
                    errors.append(state.copy())
            if step(item, state) is None:
                return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True

    def linearize(cls, bases):
        # C3 merge preserves override order, including diamonds.
        order, pending = [cls], [mros[b] for b in bases] + [bases]
        while head := next((p[0] for p in pending if p and all(p[0] not in q[1:] for q in pending)), None):
            order.append(head)
            pending = [p[1:] if p[0] == head else p for p in pending if p]
        return order

    def attribute(owner, name, state):
        start = None
        if isinstance(owner, tuple) and owner[0] == "super":
            _, start, owner = owner
        instance = isinstance(owner, tuple) and owner[0] == "inst"
        cls = owner[1] if instance else owner
        order = mros.get(cls, ())
        if start is not None:
            order = order[order.index(start)+1:] if start in order else ()
        values = next((state[c, name] for c in order if (c, name) in state), unknown)
        if not instance:
            return values
        methods = frozenset(("bound", fn, owner) if isinstance(fn, functions) and not fn.decorator_list else fn
                            for fn in values)
        shadow = state.get((owner, name), frozenset([absent])) if start is None else {absent}
        return (shadow - {absent}) | methods if absent in shadow else shadow

    def pack(kind, site, items):
        # Widen recursive containers at their construction site to keep loops finite.
        groups = dict(items).values() if kind == "dict" else (items,) if kind == "await" else items
        sites = frozenset().union(*(v[2] for group in groups for v in group
                                    if isinstance(v, tuple) and v[0] in ("seq", "dict", "await")))
        return unknown if site in sites else frozenset([(kind, items, sites | {site})])

    def invoke(values, state, site=None, args=(), keywords=()):
        paths, results = [], set()
        for value in values:
            path = state.copy()
            paths.append(path)
            if isinstance(value, ast.ClassDef):
                inst = ("inst", value, site)
                invoke(attribute(value, "__new__", path), path)
                invoke(attribute(inst, "__init__", path), path, site, args, keywords)
                results.add(inst)
            elif isinstance(value, tuple) and value[0] == "inst":
                invoke(attribute(value, "__call__", path), path, site, args, keywords)
            else:
                fn = value[1] if isinstance(value, tuple) else value
                if not isinstance(fn, (*functions, ast.Lambda)) or fn in active:
                    continue
                reached.add(fn)
                context = {k: v for k, v in state.items() if k[0] in stacks[fn] or isinstance(k[0], (ast.ClassDef, tuple))}
                actual = (frozenset([value[2]]), *args) if isinstance(value, tuple) else args
                params, named = fn.args, dict(keywords)
                positional = params.posonlyargs + params.args
                for i, p in enumerate(positional + params.kwonlyargs):
                    default = state.get((("defaults", fn), p.arg), unknown)
                    context[fn, p.arg] = actual[i] if i < min(len(actual), len(positional)) else named.pop(p.arg, default)
                if params.vararg:
                    context[fn, params.vararg.arg] = pack("seq", params.vararg, tuple(actual[len(positional):]))
                if params.kwarg:
                    context[fn, params.kwarg.arg] = pack("dict", params.kwarg, tuple(named.items()))
                key = fn, frozenset(context.items())
                if key not in cache:
                    active.add(fn)
                    start = len(transfers)
                    if isinstance(fn, ast.Lambda):
                        context[fn, None] = step(fn.body, context)
                    normal = isinstance(fn, ast.Lambda) or block(fn.body, context)
                    exits = [p for kind, p in take(start) if kind is ast.Return]
                    if normal:
                        exits.append(context)
                    active.remove(fn)
                    out = join(*exits)
                    cache[key] = {k: v for k, v in out.items() if k[0] is not fn}, out.get((fn, None), unknown)
                effects, result = cache[key]
                if fn not in generators:
                    if isinstance(fn, ast.AsyncFunctionDef):
                        results.update(pack("await", fn, result))
                    else:
                        results.update(result)
                        if not getattr(fn, "decorator_list", ()):
                            path.update(effects)
        state.update(join(*paths))
        return frozenset(results) or unknown

    def literal_items(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(not isinstance(e, ast.Starred) for e in expr.elts)

    def sequence(values, site=None):
        v = next(iter(values)) if len(values) == 1 else None
        return v[1] if isinstance(v, tuple) and v[0] == "seq" and site not in v[2] else None

    def element(values, i):
        def get(v):
            if isinstance(v, tuple) and v[0] == "seq":
                if isinstance(i, slice):
                    return {("seq", v[1][i], v[2])}
                if isinstance(i, int) and -len(v[1]) <= i < len(v[1]):
                    return v[1][i]
            if isinstance(v, tuple) and v[0] == "dict" and isinstance(i, str):
                return dict(v[1]).get(i, unknown)
            return unknown
        return frozenset().union(*(get(v) for v in values))

    def step(node, state, alias=False):
        if node is None:
            return unknown
        stack = stacks[node]

        def slot(name):
            return resolve(stack, name), name

        def store(target, values=unknown):
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, (ast.Tuple, ast.List)):
                offset = 0
                for i, child in enumerate(target.elts):
                    if isinstance(child, ast.Starred):
                        offset = len(target.elts)
                        store(child.value, element(values, slice(i, i+1-offset or None)))
                    else:
                        store(child, element(values, i-offset))
            elif isinstance(target, ast.Attribute):
                owners = step(target.value, state)
                for obj in owners:
                    if isinstance(obj, ast.ClassDef) or isinstance(obj, tuple) and obj[0] == "inst":
                        key = obj, target.attr
                        state[key] = values if len(owners) == 1 else state.get(key, unknown) | values
            else:
                step(target, state)

        def merge(*paths):
            result = join(*paths)
            state.clear()
            state.update(result)
            return unknown if paths else None

        def expand(items, as_alias=False):
            groups = [sequence(step(x.value, state, as_alias), node) if isinstance(x, ast.Starred)
                      else (step(x, state, as_alias),) for x in items]
            if None in groups and not isinstance(node, ast.Call):
                return None
            return tuple(v for group in groups for v in ((unknown,) if group is None else group))

        def read(values):
            reached.update(v[1] if isinstance(v, tuple) and v[0] == "bound" else v for v in values)
            if not alias:
                invoke([v for v in values if isinstance(v, (*functions, ast.Lambda))
                        or isinstance(v, tuple) and v[0] == "bound"], state.copy())
            return values

        if isinstance(node, (ast.Name, ast.Tuple, ast.List, ast.Attribute)) and not isinstance(node.ctx, ast.Load):
            store(node)
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state:
                key = tree, node.id  # class bodies fall back to globals before a store
            return read(state.get(key, unknown))
        elif isinstance(node, (ast.Tuple, ast.List)):
            return pack("seq", node, items) if (items := expand(node.elts, alias)) is not None else unknown
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            a, b = (sequence(step(x, state, alias), node) for x in (node.left, node.right))
            if isinstance(node.op, ast.Add):
                return pack("seq", node, a+b) if a is not None and b is not None else unknown
            items, n = (a, constant(node.right)) if a is not None else (b, constant(node.left))
            if items is not None and isinstance(n, int) and n * len(items) <= 4096:
                return pack("seq", node, items * max(0, n) if items else ())
        elif isinstance(node, ast.Compare):
            comparison(node, state)
        elif isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and type(node.slice.value) in (int, str):
            return read(element(step(node.value, state, True), node.slice.value))
        elif isinstance(node, ast.Attribute):
            owners = step(node.value, state)
            return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            args, named = expand(node.args), {}
            for kw in node.keywords:
                values = step(kw.value, state)
                if kw.arg is None:
                    named.update(pair for v in values if isinstance(v, tuple) and v[0] == "dict" for pair in v[1])
                else:
                    named[kw.arg] = values
            if isinstance(node.func, ast.Name) and node.func.id == "super" and slot("super")[0] is None:
                fn = stack[-1]
                if not args and isinstance(fn, functions) and (params := fn.args.posonlyargs + fn.args.args):
                    args = [[next((c for c in reversed(stack) if isinstance(c, ast.ClassDef)), None)],
                            state.get((fn, params[0].arg), unknown)]
                if len(args) == 2:
                    return frozenset(("super", c, obj) for c in args[0] for obj in args[1] if isinstance(c, ast.ClassDef)) or unknown
            return invoke(callee, state, node, args, named)
        elif isinstance(node, ast.Dict) and all(isinstance(k, ast.Constant) and isinstance(k.value, str) for k in node.keys):
            return pack("dict", node, tuple((k.value, step(v, state)) for k, v in zip(node.keys, node.values)))
        elif isinstance(node, ast.Await):
            return frozenset().union(*(v[1] for v in step(node.value, state) if isinstance(v, tuple) and v[0] == "await")) or unknown
        elif isinstance(node, ast.Return):
            state[stack[-1], None] = step(node.value, state)
        elif isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            # Defaults, decorators and bases are evaluated in the defining scope.
            header = {item: step(item, state) for item in headers[node]}
            if isinstance(node, ast.TypeAlias):
                state[slot(node.name.id)] = unknown
                return unknown
            if isinstance(node, (*functions, ast.Lambda)):
                a = node.args
                params = a.posonlyargs + a.args
                for p, default in zip(params[len(params)-len(a.defaults):] + a.kwonlyargs, a.defaults + a.kw_defaults):
                    if default is not None:
                        state[("defaults", node), p.arg] = header[default]
                if isinstance(node, ast.Lambda):
                    return read(frozenset([node]))
            else:
                mros[node] = linearize(node, [c for b in node.bases for c in header[b] if isinstance(c, ast.ClassDef)])
                block(node.body, state)
            for deco in reversed(node.decorator_list):
                invoke([v for v in header[deco] if isinstance(v, tuple) and v[0] == "inst"], state, deco, [unknown])
            state[slot(node.name)] = frozenset([node])
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, alias=True)
                for target in targets:
                    store(target, values)
                if isinstance(node, ast.NamedExpr):
                    return read(values)
            if isinstance(node, ast.AnnAssign):
                step(node.annotation, state)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                reached.update(state.get(slot(node.target.id), unknown))
            elif isinstance(node.target, ast.Attribute):
                owners = step(node.target.value, state)
                reached.update(*(state.get((c, node.target.attr), unknown) for c in owners if isinstance(c, ast.ClassDef)))
            step(node.value, state)
            store(node.target)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                state[slot(item.asname or item.name.split(".")[0])] = unknown
        elif isinstance(node, (ast.If, ast.IfExp)):
            step(node.test, state)
            test, paths, values = truth(node.test), [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if test is not None and flag != test:
                    continue
                path = state.copy()
                if isinstance(node, ast.IfExp):
                    values.update(step(arm, path, alias))
                elif not block(arm, path):
                    continue
                paths.append(path)
            merged = merge(*paths)
            return frozenset(values) or merged
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias)
                t = bool(items) if (items := sequence(value)) is not None else truth(item)
                if t in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    values.update(value)
                if t is stop:
                    break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # A break skips else. Feed continue states back until a fixed point.
            loop = isinstance(node, ast.While)
            step(node.test if loop else node.iter, state)
            if loop and truth(node.test) is False:
                return unknown if block(node.orelse, state) else None
            nonempty = not loop and literal_items(node.iter)
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop:
                    step(node.target, path)
                start = len(transfers)
                if block(node.body, path):
                    back.append(path)
                for kind, branch in take(start):
                    if kind in (ast.Break, ast.Continue):
                        (exits if kind is ast.Break else back).append(branch)
                    else:
                        transfers.append((kind, branch))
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
            infinite = loop and truth(node.test) is True
            if not infinite and (back or not nonempty) and block(node.orelse, state):
                exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            start, errors, normal, paths = len(transfers), [], state.copy(), []
            falls_through = block(node.body, normal, errors)
            if any(h.type is None for h in node.handlers):
                transfers[start:] = [exit for exit in transfers[start:] if exit[0] is not ast.Raise]
            elif errors and node.finalbody:
                transfers.append((ast.Raise, join(*errors)))
            if falls_through and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers if errors else []:
                path = join(*errors)
                step(handler.type, path)
                if handler.name:
                    path[slot(handler.name)] = unknown
                if block(handler.body, path):
                    if handler.name:
                        path[slot(handler.name)] = unknown
                    paths.append(path)
            if node.finalbody:
                for kind, path in take(start):
                    if block(node.finalbody, path):
                        transfers.append((kind, path))
                paths = [p for p in paths if block(node.finalbody, p)]
            return merge(*paths)
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths = []
            for case in node.cases:
                path = state.copy()
                step(case.pattern, path)
                step(case.guard, path)
                pattern = case.pattern
                while isinstance(pattern, ast.MatchAs):
                    pattern = pattern.pattern
                capture = pattern is None
                if case.guard:
                    merge(path if capture else join(state, path))
                if truth(case.guard) is not False and block(case.body, path):
                    paths.append(path)
                if capture and (not case.guard or truth(case.guard) is True):
                    break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            # Collect each possible skip *after* the iterable or filter runs.
            path, skips = state.copy(), []
            for gen in node.generators:
                step(gen.iter, path)
                if isinstance(node, ast.GeneratorExp) or not literal_items(gen.iter):
                    skips.append(path.copy())
                step(gen.target, path)
                for cond in gen.ifs:
                    step(cond, path)
                    test = truth(cond)
                    if (isinstance(cond, ast.Name) and isinstance(gen.target, ast.Name) and cond.id == gen.target.id
                            and literal_items(gen.iter) and len(gen.iter.elts) == 1):
                        test = truth(gen.iter.elts[0])
                    if test is not True:
                        skips.append(path.copy())
                    if test is False:
                        return merge(*skips)
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            return merge(path, *skips)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                state[slot(node.name)] = unknown
            if isinstance(node, ast.MatchMapping) and node.rest:
                state[slot(node.rest)] = unknown
            return unknown if block(ast.iter_child_nodes(node), state) else None
        return unknown

    block(tree.body, {})
    unused = [fn.name for fn in declarations if fn not in reached]
    check(not unused, f"unused Python function {unused}")

def python_controls(cases):
    source = Path(__file__).read_text()
    for name, site, padding in [("message", "def check(", ""), ("product", "from itertools import " "combinations, product", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{padding}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    def reject(source):
        cases.append((python_inventory, (source,), "unused Python function ['dead']"))

    cls = "class C:\n    def dead(self): pass\n"
    python_inventory("def live(): pass\nif not (False and True): live()")
    for expr in ["if not (True or False): dead()", "(not (True or False)) and dead()", "(not (False and True)) or dead()",
                 "dead() if not (True if [] == [] else False) else 1", "if not ((1,) and 1 <= 2 != 3): dead()",
                 "if False: dead()", "while False: dead()", "if True: pass\nelse: dead()", "False and dead()", "True or dead()",
                 "flag and False and dead()", "flag or True or dead()", "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + expr)
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    unpack += ["D, = " + rhs for rhs in ("(C,) + ()", "() + (C,)", "(C,) * 1", "1 * (C,)", "(C,) or ()",
                                         "() or (C,)", "(1,) and (C,)", "(*(C,),)")]
    unpack += ["*_, D = (1, C)", "D, *_ = (C, 1)", "[_, (D,)] = [1, [C] + []]"]
    for assignment in unpack:
        python_inventory(cls + assignment + "\nD.dead(None)")
        reject(cls + assignment + "\nD.dead = 1; _ = C.dead")
    for code in ["def run(x): x.f()\nrun(C())", "def run(x): x.f()\nrun(x=C())",
                 "def run(x=C()): x.f()\nrun()", "def run(*a): a[0].f()\nrun(*(C(),))",
                 "def run(**kw): kw['x'].f()\nrun(**{'x': C()})", "def g(x): return x\ng(C()).f()",
                 "async def run(x=C()): x.f()\nrun()", "async def g(): return C()\nasync def run(): (await g()).f()\nrun()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
        reject(cls + code.replace(".f()", ".dead()").replace("C()", "other"))
    python_inventory("class B:\n    def f(self): pass\nclass C(B): pass\nC().f()")
    python_inventory("class C:\n    def f(self): pass\ndef g(x=C()): return x\ndef run(): g().f()\nrun()")
    reject(cls + "class Child(C):\n    def dead(self): pass\nChild().dead()")
    reject(cls + "def run(x=C()): x.dead()\nrun(other)")
    for code in ["C.dead = 1", "D = C; D.dead = 1", "del C.dead", "C.dead, x = 1, 2", "def live(): return 1\nC.dead = live"]:
        reject(cls + code + "\n_ = C.dead")
    for rhs in ["D, = (C,)", "C, D = 1, C", "(E, (D,)) = (1, (C,))", "[D] = [C]", "D = (C,)[0]"]:
        reject(cls + "saved = C\n" + rhs + "\nD.dead = 1\n_ = saved.dead")
    for code in ["C.dead = 1; C().dead()", "obj = C(); C.dead = 1; obj.dead()", "obj = C(); obj.dead = 1; obj.dead()"]:
        reject(cls + code)
    python_inventory("class C:\n    def f(): pass\nD, = (C,); D.f()")
    for code in ["D = C; D.f(None)", "C().f()", "obj = C(); obj.f()", "obj = C(); obj.f = 1; C.f(obj)",
                 "obj = C(); obj.f = 1; C().f()", "g = C().f; g()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
    python_inventory("class C:\n    def __new__(cls): pass\n    def __init__(self): self.helper()\n"
                     "    def helper(self): pass\n    def __call__(self): pass\nC()()")
    base = "class B:\n    def live(self): pass\n"
    for receiver in ("super()", "super(C, self)"):
        call = f"class M(B): pass\nclass C(M):\n    def run(self): {receiver}.live()\nC().run()"
        python_inventory(base + call)
        reject(base + "    def dead(self): pass\n" + call)
    for deco in ("@C()", "alias = C\n@alias()"):
        body = "    def __call__(self, f): return f\n" + deco + "\ndef f(): pass\nf()"
        python_inventory("class C:\n" + body)
        reject(cls + body)
    for scope_name in ("global", "nonlocal"):
        def reset(body, call="reset()"):
            src = dead + f"def reset():\n    {scope_name} dead\n" + indent(body, "    ") + "\n" + call + "\n_ = dead"
            return src if scope_name == "global" else "def outer():\n" + indent(src, "    ") + "\nouter()"
        for assignment in unpack:
            reject(reset("dead = 1", "C = reset\n" + assignment + "\nD()"))
        for call in ("reset()", "r = reset; r()", "r, = (reset,); r()"):
            for body in ("dead = 1", "if flag: dead = 1; return\ndead = 2", "try: return\nfinally: dead = 1"):
                reject(reset(body, call))
        for body in ("if flag: return\ndead = 1", "dead = 1; yield", "try: return\nfinally: pass", "try: work(); dead = 1\nfinally: return"):
            python_inventory(reset(body))
        python_inventory(reset("dead = 1", "r = reset\nif flag: r = other\nr()"))
    for code in ["match 1:\n    case _ as dead if False: pass", "match 1:\n    case dead if False: pass",
                 "[i for i in (1,) if True if (dead := i)]", "[i for i in [1] if i if (dead := i)]",
                 "try: dead = 1 + 1; raise ValueError\nexcept ValueError: pass"]:
        reject(dead + code + "\n_ = dead")
    for code in ["[i for i in (1,) if (dead := i)]", "match 1:\n    case dead if False: pass\n    case _: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "for i in (1,):\n    try: continue\n    finally: dead = 1",
                 "try:\n    dead = 1\n    raise ValueError\nexcept: pass"]:
        reject(dead + code + "\n_ = dead")
    for code in ["[i for i in () if (dead := i)]", "[i for i in xs if (dead := i)]",
                 "match 1:\n    case [dead] if False: pass\n    case _: pass", "try: work(); dead = 1\nexcept: pass"]:
        python_inventory(dead + code + "\n_ = dead")
    for body in [
        "[(dead := i) for i in (1,)]\ndead()", "with cm as dead: pass\ndead()",
        "dead = 1; dead", "dead, x = pair; dead", "dead: int = 1; dead", "del dead; dead",
        "def dead(): return 1\ndead()", "class dead: pass\ndead()", "import dead\ndead",
        "from math import prod as dead\ndead", "(dead := 1); dead", "with cm as dead: dead",
        "for dead in [1]: pass\ndead", "while True:\n    dead = 1\n    break\ndead",
        "def inner(x): return dead()\ninner(dead := 1)", "for dead in xs: dead", "while flag:\n    dead = 1\n    print(dead)",
        "if flag: dead = 1\nelse: dead = 2\ndead", "try: dead = 1\nexcept: dead = 2\ndead",
        "try: work()\nfinally: dead = 1\ndead", "try: work()\nexcept Exception as dead: print(dead)",
        "match x:\n    case 0: dead = 1\n    case _: dead = 2\ndead",
        "def inner(): return dead()\nfrom math import prod as dead\ninner()",
        "def inner(): return dead()\nalias = inner\ndead = 2\nalias()", "inner = lambda: dead()\ndead = 1\ninner()",
        "def f(dead): return dead\nf(1)", "def f():\n    dead = 1\n    return dead\nf()",
        "def f(): return [dead for dead in (1,)]\nf()", "async def f(dead): return dead\nf(1)",
        "def f():\n    import sys as dead\n    return dead\nf()",
        "def f():\n    try: pass\n    except Exception as dead: return dead\nf()",
        "def f():\n    async def g(x=(dead := 1)): return x\n    return g(), dead\nf()",
        "def f(): return [(dead := i) for i in (1,)], dead\nf()", "def f():\n    match 1:\n        case dead: return dead\nf()",
        "def f():\n    match []:\n        case [*dead]: return dead\nf()",
        "def f():\n    match {}:\n        case {**dead}: return dead\nf()", "def f(): return (lambda dead: dead)(1)\nf()",
        "def f():\n    g = lambda x=(dead := 1): x\n    return dead\nf()",
        "def f():\n    def g(x=(dead := 1)): return x\n    return g(), dead\nf()", "type A[dead] = list[dead]",
        "def f[dead](x: dead): return dead\nf(1)", "def f():\n    type dead = int\n    return dead\nf()",
        "def f():\n    dead = 1\n    def g():\n        nonlocal dead\n        return dead\n    return g()\nf()",
    ]:
        reject(dead + body)
    for source in [
        "def f():\n    def dead(): pass\n    with cm as dead: pass\n    dead()\nf()",
        "def f():\n    def dead(): pass\n    match x:\n        case dead: return dead\nf()",
        "def f():\n    def dead(): pass\n    del dead\n    return dead\nf()",
        "class C:\n    def dead(): pass\n    def dead(): pass\nC.dead()",
        "class C:\n    def dead(): pass\n    dead = 1\n    dead",
        "def f():\n    def dead(): pass\n    def g(): return dead()\n    dead = 1\n    g()\nf()",
        "def prod(): pass\ndef inner(): return prod()\nfrom math import " "ceil, prod\ninner()",
        "def f(): return g()\ndef g(): return f()", "def f():\n    def inner(): return 1\n    return 0\nf()",
        "def f():\n    def inner(): return 1\n    return inner()\n"
        "def g():\n    def inner(): return 2\n    return 0\nf(); g()",
    ]:
        cases.append((python_inventory, (source,), "unused Python function"))
    for source in [dead + "[(dead := i) for i in xs]\ndead()", "def a(): return b()\ndef b(): return 1\na()",
                   "def a(): return b()\ndef b(): return a()\na()",
                   "def outer():\n    def a(): return b()\n    def b(): return 1\n    a()\nouter()",
                   "class C:\n    def f(): return g()\ndef g(): pass\nC.f()", "class C:\n    def f(): pass\n    f()\n    f = 1",
                   "class C:\n    def f(self): pass\nif flag: C.f = 1\n_ = C.f", "class C:\n    def f(self): pass\nC.f += 1",
                   "class C1:\n    def f(self): pass\nclass C2:\n    def f(self): pass\nD = C1 if flag else C2\nD.f = 1\n_ = C1.f; _ = C2.f",
                   dead + "class C:\n    dead = dead()", dead + "for x in xs:\n    if x: break\nelse: dead = 1\ndead()",
                   dead + "def inner(x): return dead()\ninner(dead())", dead + "x = dead(); dead = 2; print(x, dead)",
                   dead + "dead = dead()", dead + "def inner(): return dead()\ninner()\nfrom math import prod as dead",
                   dead + "def inner(): return dead()\ninner()\ndef dead(): pass\ninner()", dead + "if flag: dead = 2\ndead()",
                   dead + "while flag: dead = 2\ndead()", dead + "try: dead = work()\nexcept: pass\ndead()",
                   dead + "for dead in xs: pass\ndead()", dead + "match x:\n    case 0: dead = 1\ndead()",
                   dead + "with dead() as dead: pass", dead + "if flag:\n    def dead(): pass\ndead()",
                   dead + "(dead := dead())",
                   "import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())",
                   "def helper(): return 1\nasync def f(): return helper()\nf()",
                   "def helper(): return 1\nasync def f(x=helper): return x\nf()",
                   "def helper(): return 1\ng = lambda x=helper: x\ng()",
                   "def deco(fn): return fn\n@deco\ndef f(): return 0\nf()", dead + "def f(*, dead=dead()): return dead\nf()",
                   dead + "async def f(*, dead=dead()): return dead\nf()", dead + "def f(dead=dead()): return dead\nf()",
                   dead + "def f(*dead: dead): return dead\nf()", dead + "def f(**dead: dead): return dead\nf()",
                   dead + "def f():\n    def g(): return dead()\n    return g()\nf()",
                   dead + "def f(dead: dead): return dead\nf(0)", dead + "def f() -> dead: return 0\nf()",
                   dead + "f = lambda dead=dead(): dead\nf()", dead + "[dead for dead in (dead(),)]",
                   dead + "def f():\n    global dead\n    return dead()\nf()",
                   "def f():\n    def g(): return 1\n    def h():\n        nonlocal g\n        return g()\n    return h()\nf()",
                   dead + "type A[T: dead] = list[T]", dead + "type A[T = dead] = list[T]", dead + "type A = dead"]:
        python_inventory(source)

def controls(files, data, raw):
    a, b = "Track99A.lean", "Track99B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track99"
    fixture = {
        AUDIT: files[AUDIT],
        MASTER: imports + "A\n" + imports + "B\n" + pre +
        "theorem " + CAP + " : (type_of% @ok) ∧ (type_of% @ok2) := ⟨@ok, @ok2⟩\nend " + PRE,
        a: pre + "theorem ok : True := trivial\n",
        b: pre + "theorem ok2 : True := trivial\n",
    }
    inventory(fixture)
    tests = [(a, "-- " + word.upper(), "banned") for word in FORBIDDEN]
    tests += [(a, "-- " + URI, "URL"), (a, "\n"*1500, "LOC")]
    quote = "example : Char := '\"'\n"
    for kind in ("lemma", "theorem"):
        for suffix in ("", "\n" + quote):
            tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl" + suffix, "public proof coverage"))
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
    for k in ["def", "opaque", "lemma", "theorem", "abbrev", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "opaque", "private opaque", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        "(h : True ∧ True) : True := by\n  rcases h with ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => exact dead",
        "(n : Nat) : True := by\n  cases n\n  case zero => trivial\n  case\n    succ dead => have : dead = dead := rfl; trivial",
        ": True → True := by\n  intro\n    dead\n  exact dead", ": True → True → True := by\n  intro a\n    dead\n  exact dead",
        ": True → True := by\n  intros\n    dead\n  exact dead",
        ": True ∧ True → True := by\n  rintro ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  obtain ⟨\n    dead, _⟩ := h\n  exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k\n    dead =>\n    exact dead",
        "(n : Nat) := match n with\n  | 0 => 0\n  | Nat.succ\n    dead => dead",
        "(h : True ∧ True) : True := by\n  have ⟨dead, _⟩ : True ∧ True := h\n  exact dead",
        "(h : True ∧ True) : True := by\n  rcases h\n    with ⟨dead, _⟩\n  exact dead",
        "(n : Nat) : True := by\n  induction n\n  case zero => trivial\n  case succ dead ih =>\n"
        "    have : dead = dead := rfl\n    exact ih", ": True := (fun (_ : 1 = 1) dead => dead) rfl trivial",
        "(h : Nat × Nat) : h.1 = h.1 := by\n  let (dead, _) : Nat × Nat := h\n  exact Eq.refl dead",
        "(h : (True ∧ True) ∧ True) : True := by\n  obtain ⟨⟨dead, _⟩, _⟩ := h\n  exact dead",
        ": True := (fun ((dead, _), _) => dead) ((trivial, 0), 0)",
        ": True ∧ True → True := by\n  rintro ⟨dead, _⟩\n  exact dead",
        ": ∀ (x : Nat) (dead : Nat), dead = dead := by intros; rfl",
        "(h : True ∨ True) : True := by\n  rcases h with _ | dead\n  · trivial\n  · exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k dead => exact dead",
        "(dead : Nat) : Nat := dead", "(dead) := dead", "dead := dead", ": Nat := by\n  let dead := 0\n  exact dead",
        ": Nat := by\n  have dead : Nat := 0\n  exact dead", ": Nat := by\n  by_cases dead : True <;> exact 0",
        ": Nat := by\n  cases dead : x <;> simp [dead]", ": Nat := if dead : True then 0 else 1",
        ": Nat := by\n  rcases h with ⟨dead, a⟩\n  exact dead", ": Nat := by\n  obtain ⟨dead, a⟩ := h\n  exact dead",
        ": Nat := ∑ dead ∈ xs, dead", ": Nat := f (dead := 1)",
        ": Nat := (fun (dead) => dead) 0", ": Nat := (fun (x) (dead) => dead) 0 0",
        ": Nat := (fun dead => dead) 0", ": Nat := (fun ⟨x, dead⟩ => dead) h",
        ": Nat := match a with | some dead => dead | none => 0", ": Nat := by\n  let some dead := x | exact 0\n  exact dead",
        ": R := { r with dead := 0 }", ": R := { r with dead }", ": R := { dead := 1 }",
        ": Nat := Other.dead", ": Nat := val.dead", ': String := "dead" /- outer /-dead-/ -/',
        ": Nat := 0 -- dead", ": Nat := by\n  let foo (dead) := dead\n  exact foo 0",
        ": Prop := ∃! dead : Nat, dead = 0", ": Prop := ∃!\n    dead : Nat, dead = 0",
        ": Prop := ∃!\n    (dead : Nat), dead = 0",
        "(x : T) := fun y => (fun (dead : T) => dead) y", ": True → True := fun dead ↦ dead",
    ]:
        tests.append((a, decl + "private theorem fake " + body, "unused declarations ['dead']"))
    tests += [(a, "private theorem prior : dead = 0 := rfl\n" + decl, "unused declarations ['dead']"),
              (a, "namespace Probe\n" + decl + "end Probe\nprivate theorem foo := dead", "unused declarations ['Probe.dead']"),
              (a, "def x.dead := 0\nprivate theorem use (x : X) := x.dead", "unused declarations ['x.dead']"),
              (a, "def univ.toList := 0\nprivate theorem use := univ.toList", "unused declarations ['univ.toList']"),
              (MASTER, "\n" + pre + "lemma more : True := trivial", "capstone declaration")]
    method = "structure Box where\n  field : Nat\ndef Box.dead (s : Box) := s.field\n"
    for term in ["∃! dead : Nat,\n  dead = 0", "∃\n  dead : Nat,\n  dead = 0", "∀\n    (dead : Nat),\n  dead = 0",
                 "fun\n  dead =>\n  dead", "if let .some dead := some 1 then if False then 0 else dead else 0",
                 "if let .some dead := some 1 then if let some x := y then x else dead else 0",
                 "∃! dead : Nat,\n    dead = 0", "∃! (dead : Nat),\n    dead = 0",
                 "fun dead ↦\n    dead", "fun\n    dead ↦ dead", "fun dead\n    ↦ dead",
                 "if let .some dead := some 1 then dead else 0", "if let .some dead := some 1\n    then dead\n    else 0",
                 "if let .some dead := some 1\n    then\n    dead\n    else 0"]:
        tests.append((a, decl + "private theorem fake :=\n    " + term, "unused declarations ['dead']"))
        shadow = term.replace("dead", "v", 1).replace("dead", "v.dead")
        snippet = method + "private theorem fake (v : Box) :=\n    " + shadow
        tests.append((a, snippet, "unused declarations ['Box.dead']"))
        if "else 0" in term:
            inventory({**fixture, a: fixture[a] + snippet.replace("else 0", "else v.dead")})
    for body in ["(v : Other) := v.dead", "(v : Other) := by\n  exact v.dead\n  let v : Box := h",
                 "(v : Box) := by\n  let v : Other := t\n  exact v.dead", "(v : Box) := by\n  let v := t\n  exact v.dead",
                 "(v : Other) := ((fun (v : Box) => v.field) h, v.dead)",
                 "(v : Other) := by\n  have h (v : Box) := v.field\n  exact v.dead",
                 "(v : Other) := by\n  have h := by\n    let v : Box := z\n    exact v.field\n  exact v.dead",
                 "(v : Other) := (v.dead, (fun (v : Box) => v.field) h)", "(v : Box) := (fun (v : Other) => v.dead) h",
                 "(v : Box) := (fun v => v.dead) h", "(v : Box) := (fun (v : Other) ↦ v.dead) h",
                 "(s : Box) (v : Other) := v.dead", "(v : Box) := if let some v := other then v.dead else 0",
                 "(v : Box) := if let ⟨v, y⟩ := other then v.dead else y",
                 "(v : Box) := if let some\n    v := other then v.dead else 0"]:
        tests.append((a, method + "private theorem fake " + body, "unused declarations ['Box.dead']"))
    for body in ["(v : Box) := v.dead", ":= (fun (v : Box) => v.dead) h",
                 ":= by\n  let v : Box := h\n  exact v.dead", ":= Box.dead h"]:
        inventory({**fixture, a: fixture[a] + method + "private theorem good " + body})
    other = "structure Other : Type where\n  dead : True\n"
    for shadow in ["rcases h with ⟨\n    x, _⟩", "cases h\n  case mk\n    x _ =>", "cases h with\n  | mk\n    x _ =>",
                   "obtain ⟨\n    x, _⟩ := h", "let\n    x : Other := h.1", "have ⟨\n    x, _⟩ := h", "rcases h with ⟨x, _⟩",
                   "rcases h\n    with ⟨x, _⟩", "obtain ⟨x, _⟩ := h", "cases h with\n  | mk x _ =>",
                   "let (x, _) : Other × Nat := h", "have ⟨x, _⟩ := h", "let x := h.1", "have x := h.1"]:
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
    for body in ["if let .some dead := some 1 then if h : False then 0 else dead else dead",
                 "by\n  intro\n    h\n  exact dead", "by\n  rcases h with ⟨\n    a, b⟩\n  exact dead",
                 "match x with\n  | some\n    dead => dead\n  | none => dead",
                 "by\n  cases h with\n  | inl\n    dead => exact dead\n  | inr h => exact dead",
                 "(fun dead => dead) dead", "let dead := dead; dead",
                 "by\n  let _ ← dead\n  pure ()", "by\n  have h := by\n    intro dead\n    exact dead\n  exact dead"]:
        inventory({**fixture, a: fixture[a] + decl + "private theorem good := " + body})
    inventory({**fixture, a: fixture[a] + decl + "private theorem good :\n    ∃! dead : Nat,\n  dead = 0 := ⟨dead, rfl, fun _ h => h⟩"})
    cases = [(inventory, ({**fixture, file: fixture[file] + snippet},), category)
             for file, snippet, category in tests]
    audit = fixture[AUDIT].replace("def main", decl + "def main")
    for header in ["rcases h with ⟨\n      dead, _⟩", "cases h\n    case intro\n      dead _ =>"]:
        probe = "  let _ : True ∧ True → True := by\n    intro h\n    " + header
        probe += (" " if header.endswith("=>") else "\n    ") + "exact dead\n"
        changed = audit.replace("  Lean.initSearchPath", probe + "  Lean.initSearchPath")
        cases.append((inventory, ({**fixture, AUDIT: changed},), "unused declarations ['dead']"))
    for extra, term, name in [(decl, "(fun dead ↦ dead : True → True)", "dead"),
                              ("structure Box where\n  field : Nat\nprivate def v : Nat := 23\n", "fun (v : Box) ↦ v.field", "v")]:
        why = f"unused declarations ['{name}']"
        changed = fixture[AUDIT].replace("def main", extra + "def main").replace("  Lean.init", f"  let _ := {term}\n  Lean.init")
        cases.append((inventory, ({**fixture, AUDIT: changed},), why))
        cases.append((inventory, ({**fixture, a: fixture[a] + extra + "private theorem probe := " + term},), why))
    inventory({**fixture, AUDIT: fixture[AUDIT] + "/- nested /- comment -/ -/\n-- done"})
    inline = re.sub(r"private def cap := [^\n]*\n", "", fixture[AUDIT])
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track99.track99_master_capstone", inline)
    inventory({**fixture, AUDIT: inline})
    cases.append((inventory, ({**fixture, AUDIT: inline.replace("def main", decl + "def main")},),
                  "unused declarations ['dead']"))
    local = {**fixture, a: fixture[a] + "def dead := 1\n",
             b: imports + "A\n" + fixture[b] + decl + "private theorem use : dead = 0 := rfl"}
    cases.append((inventory, (local,), "unused declarations ['dead']"))
    for old, new, why in [("@ok,", "@ok2,", "public proof coverage"), ("@ok)", "@ok2)", "public proof coverage"),
        ("@ok,", "(by exact @ok),", "public proof coverage"), ("public import", "import", "import coverage")]:
        cases.append((inventory, ({**fixture, MASTER: fixture[MASTER].replace(old, new)},), why))
    for marker in AUDIT_MARKERS:
        cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT].replace(marker, "missing")},), "audit missing"))
    for hidden, link in [(False, False), (True, True), (False, True)]:
        test = {**fixture, a: fixture[a] + (decl if hidden else decl.removeprefix("private ")),
                b: ((imports + "A\n") if link else "") + fixture[b] + "private theorem use := dead"}
        if hidden or not link:
            cases.append((inventory, (test,), "unused declarations ['dead']"))
        else:
            inventory(test)
    cases.append((inventory, ({**fixture, a: imports + "A\n" + fixture[a]},), "import DAG"))
    cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT].replace("run_cmd do", "private opaque orphan : Nat := 23\nrun_cmd do", 1)},), "unused declarations ['orphan']"))
    python_controls(cases)
    for name in raw:
        changed = raw[name] + b" "
        if name == "Track99Pinning.lean":
            changed = raw[name].replace(b"exponent_squeeze (c", b"exponent_squeeze (_impossible : False) (c")
        cases.append((verify_digests, ({**raw, name: changed},), "SHA-256 " + name))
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

def quotient_replay():
    cube, mask = set(range(64)), 0x1e44e8482877f45c
    spaces, total = {frozenset({0}): [0]}, 0
    expected = [(63,11,10,0), (651,1,0,0), (1395,2,1,1), (651,2,1,1), (63,2,2,1), (1,1,1,1)]
    for d, result in enumerate(expected, 1):
        extended = {}
        for sub, order in spaces.items():
            for pivot in cube - sub:
                basis_order = order + [x ^ pivot for x in order]
                extended[frozenset(basis_order)] = basis_order
        spaces, worst = extended, (64,64,64)
        width = 1 << d
        affine = {tuple((x & a).bit_count() % 2 ^ b for x in range(width))
                  for a in range(width) for b in (0,1)}
        for order in spaces.values():
            unseen, full, fragile, strong = cube.copy(), 0, False, 0
            while unseen:
                origin = unseen.pop()
                unseen.difference_update(origin ^ x for x in order)
                f = [mask >> (origin ^ x) & 1 for x in order]
                derivatives = [tuple(y ^ f[i ^ v] for i, y in enumerate(f)) for v in range(1,width)]
                distance = min(map(sum, derivatives)) // 2
                full += distance > 0
                fragile |= distance == 1
                strong += affine.isdisjoint(derivatives)
                total += 1
            worst = tuple(map(min, worst, (full,full-fragile,strong)))
        check((len(spaces), *worst) == result, "quotients " + str(d))
    check(total == 26323, "fiber total")
    print(f"PASS {mask:#x}, all {total} fibers, six minima triples and direction counts")

def wedge_replay():
    def coefficient(a,b,i,j):
        return sum(((x & a).bit_count() * (x & b).bit_count())
                   for x in (0, 1 << i, 1 << j, (1 << i) | (1 << j))) % 2
    weights = Counter(tuple(coefficient(a,b,i,j) for i,j in combinations(range(4),2))
                      for a,b in product(range(16),repeat=2))
    check(weights[(0,)*6] == 46 and Counter(weights.values()) == {6:35,46:1}, "seeding")
    print("PASS four-variable wedge, 46 zero and 35 nonzero values of multiplicity six")

def gauss(values):
    # Probe basis translates for a polar pair, then eliminate it.
    if len(values) == 1:
        return 1 - 2*values[0]
    bits = [1 << i for i in range(len(values).bit_length()-1)]
    for a,b in combinations(bits,2):
        if values[0] ^ values[a] ^ values[b] ^ values[a ^ b]:
            return 2*gauss([c ^ ((c ^ values[x ^ a]) & (c ^ values[x ^ b]))
                            for x,c in enumerate(values) if not x & (a|b)])
    return 0 if any(values[b] != values[0] for b in bits) else len(values)*(1-2*values[0])

def solver_replay():
    rng = Random(990619)
    for _ in range(60):
        coefficients = [rng.getrandbits(9) for _ in range(25)]
        values = []
        for x in range(256):
            row = [((x+256) & m).bit_count() % 2 for m in coefficients]
            values.append((row[0] + sum(a*b for a,b in zip(row[1::2],row[2::2]))) % 2)
        check(gauss(values) == 256-2*sum(values), "Gauss elimination")
    for gates in (4,8,12,16,24):
        for _ in range(12):
            # Track operands pointwise, and partition the actual ordered cube.
            pairs = [(rng.getrandbits(min(i,gates-2)+10),rng.getrandbits(min(i,gates-2)+10)) for i in range(gates)]
            output = rng.getrandbits(10+gates)
            def evaluate(x,t):
                row, history = x+256+512*t, []
                for a,b in pairs:
                    u,v = (a & row).bit_count()%2, (b & row).bit_count()%2
                    history.append((u,v))
                    row |= (u*v) << (len(history)+9)
                return history, (row & output).bit_count()%2
            table = [[evaluate(x,t) for x in range(256)] for t in (0,1)]
            for paired in (0,1):
                leaves = [list(range(256))]
                f = [a[1] ^ paired*b[1] for a,b in zip(*table)]
                for gate in range(gates-2):
                    children = []
                    for cell in leaves:
                        deltas = {(table[0][x][0][gate][0] ^ table[paired][x][0][gate][0],
                                   table[0][x][0][gate][1] ^ table[paired][x][0][gate][1]) for x in cell}
                        check(len(deltas) == 1, "constant input differences")
                        u,v = deltas.pop()
                        buckets = [[],[]]
                        for x in cell:
                            a,b = table[0][x][0][gate]
                            buckets[(a*v ^ b*u) if u|v else a].append(x)
                        check(not all(buckets) or len(buckets[0]) == len(buckets[1]), "affine split")
                        children.extend(filter(bool,buckets))
                    leaves = children
                check(len(leaves) <= 2**min(8,gates-2), "leaf count")
                # Sorting a binary affine subspace gives the order of a triangular basis.
                check(sum(gauss([f[x] for x in c]) for c in leaves) == 256-2*sum(f), "DAG signs")
    print("PASS 60 Gauss sums and 120 single/paired DAG sums against exhaustive truth tables")

def grouping_replay():
    for m, expected in [(3,[25,13,7,7,7]), (4,[129,69,33,15,15,15])]:
        h = 1 << m
        # Packed polar vectors: each component is a bit plane over all (z,d).
        planes = [[sum(((d >> j) & 1) << ((z-1)*(h-1)+d-1)
                       for z in range(1,h) for d in range(1,h) if (z & c).bit_count()%2)
                   for j in range(m)] for c in range(h)]
        updates = {}
        for a,b,c in product(range(h),repeat=3):
            u,v = (reduce(xor,(planes[c][j] for j in range(m) if row >> j & 1),0) for row in (a,b))
            updates.setdefault(tuple((u*(b >> j & 1)) ^ (v*(a >> j & 1)) for j in range(m)))
        state, history = (0,)*m, []
        for _ in expected:
            scored = [tuple(map(xor,state,t)) for t in updates]
            potentials = [(h-1)**2-reduce(or_,s).bit_count() for s in scored]
            old = history[-1] if history else (h-1)**2
            new = min(potentials)
            check(8*h*new <= 5*h*old + 6*(h-1)**2, "conditional potential")
            state = scored[potentials.index(new)]
            history.append(new)
        check(history == expected, "greedy trajectory")
    rows = 0
    for width in range(1,12):
        r = (width+1).bit_length()-1
        columns = range(1,2**r)
        def syndrome(x):
            return reduce(xor,(j for j in columns if x >> (j-1) & 1),0)
        counts = Counter()
        for x in range(2**width):
            s = syndrome(x)
            center = x ^ ((1 << (s-1)) if s else 0)
            check(syndrome(center) == 0 and (x ^ center).bit_count() <= 1, "decoding")
            counts[center] += 1
            rows += 1
        check(len(counts) == 2**(width-r) and set(counts.values()) == {2**r}, "syndrome groups")
    check(rows == 4094, "row total")
    print("PASS greedy potentials for m=3,4 and 4094 syndrome rows through width 11")

def main():
    check(os.sched_getaffinity(0) == {3}, "run pinned to CPU 3")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track99*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md"]}
    verify_digests(raw)
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500, "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (21, 153, 36), "component count")
    quotient_replay()
    wedge_replay()
    solver_replay()
    grouping_replay()
    print(f"PASS CPU 3, hashes 2/2 frozen + {len(raw)} pinned, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data, raw)} category-checked negative controls")

if __name__ == "__main__":
    main()
