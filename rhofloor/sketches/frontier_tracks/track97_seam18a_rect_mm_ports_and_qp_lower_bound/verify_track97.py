#!/usr/bin/env python3
"""Independent Track 97 checks. Scanner core and fixtures adapted from Tracks 92 and 96.
The AST analysis never evaluates candidate code. Use CPython 3.14 for the syntax controls.
"""
import ast
import operator as op
import os
import re
from collections import Counter, namedtuple
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import isqrt, prod
from pathlib import Path
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_18a_ports_clockgap_and_matrices"
HASHES = {
    "SEAM_REPORT.md": "3eabf827308154a69e0efc37e7d3aead28f43f33a2a60dbd32bf33a487f02613",
    "probe_seam18a.py": "a442d144f4928b96700dbe70e3147586c8aac965fb026b21c9361143129cd9b8",
}
DIGESTS = {
    "Track97.lean": "9339d0d6547e257cd8024b2c14900890988173d4b973d383a01036d00ea125a5",
    "Track97Batch.lean": "bfe2b7bf76620354702c12b7b3fcbde20cd2ffb6c7161e0db07408789678d4b2",
    "Track97Ceiling.lean": "3d06e77b4c0b2187ff170eeba468dfcd2186dc968f80cde1d01e0b2e56f97751",
    "Track97Charge.lean": "83c61dc3e298f248674959fe7c044555a0c1f3f9214dc4e15d7b07b956f32419",
    "Track97Derivative.lean": "661c543c73df880b0086eed751ef25d1ccb69cfc7e57adbe37e30fe9c7008e96",
    "Track97Dichotomy.lean": "048c12c80ea97af44f758daddacda32f3a6e93670ffd76ae22f589b5e95ab4d6",
    "Track97Feedback.lean": "e0a527d4d082cd74c9e574b8e71384241970cc64ee6bcd3498e185e19d2f18b8",
    "Track97Growth.lean": "35caef0855352866d3ba2173c8173bb903ab93cc1d1c1fea773b1f5569f06434",
    "Track97Motif.lean": "c091cd05f7a7eebb86962c83e02a300115e7f81c7c21b190efa3147e0d9dbd17",
    "Track97Oracle.lean": "329f2cfec06f054a924a3b9386cf5adaf46509dfc25612cf7c69fc83d0262986",
    "Track97Padding.lean": "ad3c10210b6c08c3b535482ec2c1a60e3451631d0856d7f804846377e25ff8c9",
    "Track97Processor.lean": "7df281a6c8e25c88b717c5750654203de4f542a8e083e1a26083369a10bebbe1",
    "Track97Scale.lean": "8230ab0c38db15e19214f42a56cac4bcac42efc7049aeb5781368232c1cf1028",
    "Track97Selector.lean": "3bfd9650ed40ff19be08894a074a5dadd2da0d375b2af6b004c34b87a24754e7",
    "Audit.lean": "b88af04d939bb1696f575bd60c9121727e0e11d3c82960f52d715b434fe6b2f0",
    "BRIEF.md": "e78220a975cca7bd62f58e3a07c8bd1f9618b3e7c9b0ffbd05da632d18e31d32",
    "PROOF_DRAFT.md": "a87f44f9fd8f50fcafad98fc0a4fc4b0fb916eb6ce6e5f436f054a9f644e9b78",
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
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\b")
MASTER = "Track97.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track97"
CAP = "track97_master_capstone"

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

DELIMITER = re.compile(r"«[^»]*»|:=|=>|<;>| in |\b(?:where|if|then|else)\b|[({\[⦃⟨)}\]⦄⟩:←|↦∀∃∑∏,;\n]")

@lru_cache(maxsize=384)
def head_end(text):
    return subblock_end(text, 0, head=True)

def subblock_end(text, pos, strict_less=False, stops=(), start=None, term=False, head=False):
    """Track brackets for all scopes, nested branches for terms and indentation for tactics."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = nested = quantifiers = 0
    for token in DELIMITER.finditer(text, pos if start is None else start):
        i, c = token.start(), token[0]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            if not depth:
                return i
            depth -= 1
        elif not depth:
            if head:
                if c in (":", ":=", "←", "|", "where"):
                    return i
                continue
            if term and c in ("if", "then", "else"):
                if not nested and c != "if":
                    return i
                nested += (c == "if") - (c == "else")
            if nested:
                continue
            quantifiers += term and c in "∀∃∑∏"
            if c == "," and quantifiers:
                quantifiers -= 1
                continue
            if c in stops or (term and c in (":=", "|")) or (not strict_less and c in (";", " in ")):
                return i
            if c == "\n":
                line = text[i+1:].split("\n", 1)[0]
                following = len(line) - len(line.lstrip())
                if term:
                    if following <= indent and re.match(r"\s*(?:exact|have|apply|refine|return)\b", line):
                        return i
                elif line.strip() and following <= indent:
                    if following == indent and (strict_less or re.match(r"\s*(?:↦|=>|then\b|else\b)", line)
                            or re.search(r"(?:[↦,λ]|=>|:=|\b(?:fun|then|else|let))\s*$", text[:i])):
                        continue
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
        if m[1] == "let" and re.search(r"\bif\s+$", body[:m.start()]):
            # A pattern binding scopes over the success branch alone.
            sep = subblock_end(body, lo, term=True)
            branch = subblock_end(body, sep+2, term=True)
            if body.startswith("then", branch):
                pattern(lo, sep, subblock_end(body, branch+4, term=True), branch+4)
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
    # Scan complete headers, allowing line breaks inside groups and indented
    # continuations. A sibling tactic or arm must not become part of a pattern.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        term = m[0] in ("fun", "λ")
        arrow = subblock_end(body, m.start(), stops=(*arrows, "|", ":="), start=m.end(), term=term)
        if body.startswith(arrows, arrow):
            start = arrow + (1 if body[arrow] == "↦" else 2)
            end = subblock_end(body, m.start(), stops=("|", ",") if term else ("|",), start=start, term=term)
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
    ):
        for m in re.finditer(pat, body):
            pattern(m.start(1), m.end(1), subblock_end(body, m.start(), True))
    for m in re.finditer(r"[∀∃∑∏]!?\s*", body):
        comma = subblock_end(body, m.end(), stops=(",",), term=True)
        if body.startswith(",", comma):
            hi = re.compile(r"[∈≤≥<>]").search(body, m.end(), comma)
            end = subblock_end(body, m.start(), start=comma+1, stops=(",",), term=True)
            pattern(m.end(), hi.start() if hi else comma, end)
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track97\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track97."):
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
                   "signatures true", "pp.explicit true", "hash raw == explicitHash", "signatures false", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants", ".opaqueInfo",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 201", "roots.size == 201", "unless seen.contains n",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track97\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track97\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and "Parser.parseCommand input" in audit and "input.atEnd state.pos" in audit
          and audit.count(tail) == 1 and audit.rstrip().endswith(tail + "\n  main"), "audit final command")
    return len(names), check_defs(entries, fields, visible)

def python_inventory(source):
    """Determine lexical scopes first, then follow reaching definitions in evaluation order."""
    tree = ast.parse(source)
    functions = (ast.FunctionDef, ast.AsyncFunctionDef)
    comps = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    local, glob, nonlocal_names = {}, {}, {}
    declarations, stacks, headers, generators = [], {}, {}, set()

    def scope(key, names=()):
        local[key], glob[key], nonlocal_names[key] = set(names), set(), set()
        return key

    def visit(node, stack):
        stacks[node] = stack
        current = stack[-1]
        bound = local[current]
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
                walk(node.value, outer)
                return
            inner = outer + (scope(node),)
            if isinstance(node, ast.ClassDef):
                for item in (*node.bases, *node.keywords):
                    walk(item, outer)
            else:
                args = node.args
                for arg in filter(None, (*args.posonlyargs, *args.args, *args.kwonlyargs, args.vararg, args.kwarg)):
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
                for item in (gen.target, *gen.ifs):
                    walk(item, inner)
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
            if name in glob[s] or name in local[s] and name not in nonlocal_names[s]:
                return tree if name in glob[s] else s
        return None

    visit(tree, (scope(tree),))
    # States map slots to possible values. A transfer carries its own state
    # through intervening finally blocks until its loop or call consumes it.
    reached, active, pending, transparent = set(), set(), set(), set()
    cache, transfers = {}, []
    unknown, absent = frozenset([None]), object()

    def join(*paths):
        return {key: frozenset().union(*(p.get(key, frozenset([absent]) if isinstance(key[0], tuple) else unknown) for p in paths))
                for key in set().union(*paths)}

    def take(start):
        result = transfers[start:]
        del transfers[start:]
        return result

    operators = {ast.Not: op.not_, ast.UAdd: op.pos, ast.USub: op.neg, ast.Invert: op.invert,
                 ast.Add: op.add, ast.Sub: op.sub, ast.Mult: op.mul, ast.Div: op.truediv, ast.FloorDiv: op.floordiv,
                 ast.Mod: op.mod, ast.Pow: op.pow, ast.LShift: op.lshift, ast.RShift: op.rshift, ast.BitOr: op.or_,
                 ast.BitAnd: op.and_, ast.BitXor: op.xor, ast.Eq: op.eq, ast.NotEq: op.ne, ast.Lt: op.lt,
                 ast.LtE: op.le, ast.Gt: op.gt, ast.GtE: op.ge, ast.Is: op.is_, ast.IsNot: op.is_not,
                 ast.In: lambda a, b: a in b, ast.NotIn: lambda a, b: a not in b}
    @lru_cache(None)
    def constant(x):
        # Only built-in literals and primitive operations. Never execute candidate code.
        try:
            if isinstance(x, ast.Constant):
                return x.value
            if isinstance(x, ast.BoolOp):
                for part in x.values:
                    value = constant(part)
                    if value is absent or bool(value) == isinstance(x.op, ast.Or) or part is x.values[-1]:
                        return value
            if isinstance(x, ast.IfExp) and (test := truth(x.test)) is not None:
                return constant(x.body if test else x.orelse)
            if isinstance(x, ast.UnaryOp) and (a := constant(x.operand)) is not absent:
                return operators[type(x.op)](a)
            if isinstance(x, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
                items = [constant(e) for e in ast.iter_child_nodes(x) if isinstance(e, ast.expr)]
                if absent in items:
                    return absent
                if isinstance(x, ast.Dict):
                    return absent if None in x.keys else dict(zip(items[:len(x.keys)], items[len(x.keys):]))
                return {ast.Tuple: tuple, ast.List: list, ast.Set: set}[type(x)](items)
            if isinstance(x, ast.BinOp):
                a, b = constant(x.left), constant(x.right)
                if absent in (a, b) or isinstance(x.op, ast.Mod) and isinstance(a, (str, bytes)):
                    return absent
                if isinstance(x.op, (ast.Pow, ast.LShift)) and b > 1024:
                    return absent
                if isinstance(x.op, ast.Mult) and any(isinstance(v, (str, bytes, tuple, list)) for v in (a, b)):
                    seq, n = (b, a) if isinstance(a, int) else (a, b)
                    if not isinstance(n, int) or len(seq)*n > 4096:
                        return absent
                value = operators[type(x.op)](a, b)
                return absent if isinstance(value, int) and value.bit_length() > 65536 else value
            if isinstance(x, ast.Compare):
                a = constant(x.left)
                for kind, part in zip(x.ops, x.comparators):
                    if a is absent or (b := constant(part)) is absent:
                        return absent
                    if not operators[type(kind)](a, b):
                        return False
                    a = b
                return True
        except (ArithmeticError, ValueError, TypeError, KeyError):
            pass
        return absent

    def literal_items(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(not isinstance(e, ast.Starred) for e in expr.elts)

    def truth(expr):
        value = constant(expr)
        return bool(value) if value is not absent else (True if literal_items(expr) else None)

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

    def attribute(owner, name, state):
        instance = isinstance(owner, tuple) and owner[0] in ("inst", "super")
        cls = owner[1] if instance else owner
        if not isinstance(cls, ast.ClassDef):
            return unknown
        parent = instance and owner[0] == "super"
        values = None if parent else state.get((cls, name))
        if values is None:
            values = frozenset().union(*(attribute(b, name, state) for b in state.get((cls, None), ()))) or unknown
        if not instance:
            return values
        receiver = owner[2] if parent else owner
        methods = frozenset(("bound", fn, receiver) if isinstance(fn, functions) and
                            (not fn.decorator_list or fn in transparent) else fn for fn in values)
        if parent:
            return methods
        shadow = state.get((owner, name), frozenset([absent]))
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
                results.update(invoke(attribute(value, "__call__", path), path, site, args, keywords))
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
                    asynchronous = isinstance(fn, ast.AsyncFunctionDef)
                    results.update(pack("await", fn, result) if asynchronous else result)
                    if not asynchronous and (fn in transparent or not getattr(fn, "decorator_list", ())):
                        path.update(effects)
        state.update(join(*paths))
        return frozenset(results) or unknown

    def element(values, i):
        result = set()
        for v in values:
            if isinstance(v, tuple) and v[0] == "seq" and isinstance(i, slice):
                result.add(("seq", v[1][i], v[2]))
            elif isinstance(v, tuple) and v[0] == "seq" and isinstance(i, int) and -len(v[1]) <= i < len(v[1]):
                result.update(v[1][i])
            elif isinstance(v, tuple) and v[0] == "dict" and isinstance(i, str):
                result.update(dict(v[1]).get(i, unknown))
            else:
                result.update(unknown)
        return frozenset(result)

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

        def read(values):
            # Returning a decorator argument alone does not call the decorated function.
            uses = values - pending
            reached.update(v[1] if isinstance(v, tuple) and v[0] == "bound" else v for v in uses)
            if not alias:
                invoke([v for v in uses if isinstance(v, (*functions, ast.Lambda))
                        or isinstance(v, tuple) and v[0] == "bound"], state.copy())
            return values

        if isinstance(node, (ast.Name, ast.Attribute, ast.Tuple, ast.List)) and not isinstance(node.ctx, ast.Load):
            store(node)
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state:
                key = tree, node.id  # class bodies can fall back to globals before a store
            return read(state.get(key, unknown))
        elif isinstance(node, (ast.Tuple, ast.List)):
            return pack("seq", node, tuple(step(x, state, alias) for x in node.elts))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            # Preserve element identities, and widen repeated loop sites as in pack.
            left, right = step(node.left, state, alias), step(node.right, state, alias)
            if isinstance(node.op, ast.Mult):
                count = constant(node.left)
                left, right = (right, [count]) if isinstance(count, int) else (left, [constant(node.right)])
            result = set()
            for a, b in product(left, right):
                if isinstance(a, tuple) and a[0] == "seq" and node not in a[2]:
                    if isinstance(b, int) and len(a[1])*b <= 4096:
                        result.update(pack("seq", node, a[1]*max(0, b)))
                    elif isinstance(b, tuple) and b[0] == "seq" and node not in b[2] and len(a[1])+len(b[1]) <= 4096:
                        result.update(pack("seq", node, a[1]+b[1]))
            return frozenset(result) or unknown
        elif isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and type(node.slice.value) in (int, str):
            return read(element(step(node.value, state, True), node.slice.value))
        elif isinstance(node, ast.Attribute):
            owners = step(node.value, state)
            return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            args, named = [], {}
            for arg in node.args:
                if isinstance(arg, ast.Starred):
                    for v in step(arg.value, state):
                        args.extend(v[1] if isinstance(v, tuple) and v[0] == "seq" else [unknown])
                else:
                    args.append(step(arg, state))
            for kw in node.keywords:
                value = step(kw.value, state)
                if kw.arg is not None:
                    named[kw.arg] = value
                else:
                    named.update(pair for v in value if isinstance(v, tuple) and v[0] == "dict" for pair in v[1])
            if isinstance(node.func, ast.Name) and node.func.id == "super" and resolve(stack, "super") is None:
                if not args and isinstance(fn := stack[-1], functions):
                    cls = next((s for s in reversed(stack) if isinstance(s, ast.ClassDef)), None)
                    if params := fn.args.posonlyargs + fn.args.args:
                        args = [[cls], state.get((fn, params[0].arg), unknown)]
                if len(args) == 2:
                    return frozenset(("super", base, obj) for base, obj in product(*args))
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
                state[node, None] = frozenset().union(*(header[b] for b in node.bases))
                block(node.body, state)
            decorated = frozenset([node])
            for dec in reversed(node.decorator_list):
                if any(isinstance(v, tuple) and v[0] == "inst" for v in header[dec]):
                    pending.add(node)
                    decorated = invoke(header[dec], state, dec, (decorated,))
                    pending.remove(node)
                    if node in decorated:
                        transparent.add(node)
            state[slot(node.name)] = decorated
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
        elif isinstance(node, ast.Compare):
            step(node.left, state)
            for i, part in enumerate(node.comparators, 1):
                step(part, state)
                if i < len(node.ops) and constant(ast.Compare(node.left, node.ops[:i], node.comparators[:i])) is False:
                    break
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias)
                if (test := truth(item)) in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    values.update(value)
                if test is stop:
                    break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Iterate to a fixed point. A break bypasses else, a continue feeds
            # the next iteration, and a possibly empty iterable permits zero trips.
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
    for name, site, padding in [("message", "def check(", ""), ("product", "from itertools import " "product", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{padding}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    def reject(source):
        cases.append((python_inventory, (source,), "unused Python function ['dead']"))

    cls = "class C:\n    def dead(self): pass\n"
    for test in ["not (False or True)", "True and False", "~-1", "1 > 2", "0 if +1 else 1", "[]", "()", "{}", "2-2"]:
        reject(dead + f"if {test}: dead()")
        python_inventory(dead + f"if {test}: pass\nelse: dead()")
    for expr in ["if False: dead()", "while False: dead()", "if True: pass\nelse: dead()", "False and dead()",
                 "True or dead()", "flag and False and dead()", "flag or True or dead()", "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + expr)
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    unpack += ["[D, *tail] = [C, 0, 1]", "[*head, D] = [1, C]", "*_, (D, _) = ((C, 0),)"]
    for rhs in ("(C,) + ()", "() + (C,)", "(C,) * 1", "(C,) * 2", "(C,) or ()", "() or (C,)", "[C] + []"):
        fixed = ("D, _", "_, D") if "* 2" in rhs else ("D,",)
        unpack.extend(f"{lhs} = {rhs}" for lhs in ("D, *_", "*_, D", *fixed))
    for assignment in unpack:
        reject(cls + assignment + "\nD.dead = 1; _ = C.dead")
    for code in ["def run(x): x.f()\nrun(C())", "def run(x): x.f()\nrun(x=C())",
                 "def run(x=C()): x.f()\nrun()", "def run(*a): a[0].f()\nrun(*(C(),))",
                 "def run(**kw): kw['x'].f()\nrun(**{'x': C()})", "def g(x): return x\ng(C()).f()",
                 "async def run(x=C()): x.f()\nrun()", "async def g(): return C()\nasync def run(): (await g()).f()\nrun()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
        reject(cls + code.replace(".f()", ".dead()").replace("C()", "other"))
    for proxy in ("super()", "super(D, self)"):
        python_inventory(cls + f"class D(C):\n    def run(self): {proxy}.dead()\nD().run()")
    decorator = "class C:\n    def __call__(self, f): return f\n@C()\n"
    reject(decorator + dead)
    python_inventory(decorator + dead + "dead()")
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
    for code in ["(True and C()).f()", "(False or C()).f()", "D = C; D.f(None)", "C().f()", "obj = C(); obj.f()",
                 "obj = C(); obj.f = 1; C.f(obj)", "obj = C(); obj.f = 1; C().f()", "g = C().f; g()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
    python_inventory("class C:\n    def __new__(cls): pass\n    def __init__(self): self.helper()\n"
                     "    def helper(self): pass\n    def __call__(self): pass\nC()()")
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
                 "try: dead = 1 + 1; raise ValueError\nexcept ValueError: pass",
                 "[i for i in (1,) if (dead := i)]", "match 1:\n    case dead if False: pass\n    case _: pass",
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
        "def inner(x): return dead()\ninner(dead := 1)",
        "for dead in xs: dead", "while flag:\n    dead = 1\n    print(dead)",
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
        "def f():\n    dead = 1\n    def g():\n        nonlocal dead\n        return dead\n    return g()\nf()",
    ]:
        reject(dead + body)
    for source in [
        dead + "[(dead := i) for i in xs]\ndead()",
        "def a(): return b()\ndef b(): return 1\na()", "def a(): return b()\ndef b(): return a()\na()",
        "def outer():\n    def a(): return b()\n    def b(): return 1\n    a()\nouter()",
        "class C:\n    def f(): return g()\ndef g(): pass\nC.f()", "class C:\n    def f(): pass\n    f()\n    f = 1",
        "class C:\n    def f(self): pass\nif flag: C.f = 1\n_ = C.f", "class C:\n    def f(self): pass\nC.f += 1",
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
        "def helper(): return 1\ng = lambda x=helper: x\ng()", "def deco(fn): return fn\n@deco\ndef f(): return 0\nf()",
        dead + "def f(*, dead=dead()): return dead\nf()", dead + "async def f(*, dead=dead()): return dead\nf()",
        dead + "def f(dead=dead()): return dead\nf()", dead + "def f(*dead: dead): return dead\nf()",
        dead + "def f(**dead: dead): return dead\nf()",
        dead + "def f():\n    def g(): return dead()\n    return g()\nf()", dead + "def f(dead: dead): return dead\nf(0)",
        dead + "def f() -> dead: return 0\nf()", dead + "f = lambda dead=dead(): dead\nf()",
        dead + "[dead for dead in (dead(),)]", dead + "def f():\n    global dead\n    return dead()\nf()",
        "def f():\n    def g(): return 1\n    def h():\n        nonlocal g\n        return g()\n    return h()\nf()",
        dead + "type A[T: dead] = list[T]", dead + "type A[T = dead] = list[T]", dead + "type A = dead",
    ]:
        python_inventory(source)

def controls(files, data, raw):
    # Each failure must be from the intended guard, including the specific dead name.
    a, b = "Track97A.lean", "Track97B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track97"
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
        ": True → True := by\n  intro\n    dead\n  exact dead",
        ": True → True → True := by\n  intro a\n    dead\n  exact dead",
        ": True → True := by\n  intros\n    dead\n  exact dead",
        ": True ∧ True → True := by\n  rintro ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  obtain ⟨\n    dead, _⟩ := h\n  exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k\n    dead =>\n    exact dead",
        "(n : Nat) := match n with\n  | 0 => 0\n  | Nat.succ\n    dead => dead",
        "(dead : Nat) : Nat := dead", "(dead) := dead", "dead := dead", ": Nat := by\n  let dead := 0\n  exact dead",
        ": Nat := by\n  have dead : Nat := 0\n  exact dead", ": Nat := by\n  by_cases dead : True <;> exact 0",
        ": Nat := by\n  cases dead : x <;> simp [dead]", ": Nat := if dead : True then 0 else 1",
        ": Nat := by\n  rcases h with ⟨dead, a⟩\n  exact dead", ": Nat := by\n  obtain ⟨dead, a⟩ := h\n  exact dead",
        ": Nat := ∑ dead ∈ xs, dead", ": Nat := f (dead := 1)",
        ": Nat := (fun (dead) => dead) 0", ": Nat := (fun (x) (dead) => dead) 0 0",
        ": Nat := (fun dead => dead) 0", ": Nat := (fun ⟨x, dead⟩ => dead) h",
        ": Nat := match a with | some dead => dead | none => 0",
        ": Nat := by\n  let some dead := x | exact 0\n  exact dead",
        ": R := { r with dead := 0 }", ": R := { r with dead }", ": R := { dead := 1 }",
        ": Nat := Other.dead", ": Nat := val.dead", ': String := "dead" /- outer /-dead-/ -/',
        ": Nat := 0 -- dead", ": Nat := by\n  let foo (dead) := dead\n  exact foo 0",
        ": Prop := ∃! dead : Nat, dead = 0", ": Prop := ∃!\n    dead : Nat, dead = 0",
        ": Prop := ∃!\n    (dead : Nat), dead = 0",
        "(x : T) := fun y => (fun (dead : T) => dead) y", ": True → True := fun dead ↦ dead",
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
    for term in ["∃! dead : Nat,\n  dead = 0", "∃!\n    (dead : Nat),\n    dead = 0", "fun\n    dead\n  ↦\n  dead",
                 "if let .some dead := some 1\n    then (if False then 0 else dead)\n  else 0",
                 "if let .some dead := some 1\n  then if False then 0 else dead\n  else 0",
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
    inventory({**fixture, a: fixture[a] + decl + "private theorem probe :\n    ∃! dead : Nat,\n  dead = 0 := by exact dead"})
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
    for old, new, why in [("@ok,", "@ok2,", "public proof coverage"), ("@ok)", "@ok2)", "public proof coverage"),
                          ("@ok,", "(by exact @ok),", "public proof coverage"),
                          ("public import", "import", "import coverage")]:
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
    for suffix in ("private def tail : Nat := 1", "private opaque tail : Nat := 1", "#eval 1"):
        cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT] + "\n" + suffix},), "audit final command"))
    python_controls(cases)
    for name in raw:
        changed = raw[name] + b" "
        if name == "Track97Growth.lean":
            changed = raw[name].replace(b"exponent (k", b"exponent (_absurd : False) (k")
        cases.append((verify_digests, ({**raw, name: changed},), "SHA-256 " + name))
    name = "Track97Growth.lean"
    cases.append((verify_digests, ({**raw, name: raw[name].replace("exponent (k : ℝ)".encode(),
                    "exponent (k : ℕ)".encode())},), "SHA-256 " + name))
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

def charged_graph(matrix):
    # Port numbers index wires. A counter over consumed ports checks linear use.
    gates, inputs, uses = [], [], Counter()
    def emit(op, *src):
        arity = {"split": 2, "eq": 0, "ignore": 0}.get(op, 1)
        dst = tuple(range(len(inputs), len(inputs)+arity))
        inputs.extend(dst)
        uses.update(src)
        gates.append((op, src, dst))
        return dst
    x, y = [[emit("leg")[0] for _ in range(3)] for _ in range(2)]
    x.append(emit(0)[0])
    leaves = [[v for child in emit("split", s) for v in emit("split", child)] for s in x]
    for i in range(4):
        terms = []
        for j in range(4):
            bit = (matrix >> (3*i+j)) & 1 if max(i, j) < 3 else 0
            terms.append(emit("and", emit(bit)[0], leaves[j][i])[0])
        while len(terms) > 1:
            terms.append(emit("xor", terms.pop(), terms.pop())[0])
        if i < 3:
            emit("eq", terms[0], y[i])
        else:
            emit("ignore", terms[0])
    check(uses == Counter(inputs), "dangling or duplicated wire")
    check(Counter(g[0] for g in gates) == Counter({"leg": 6, "split": 12, "eq": 3, "and": 16,
          "xor": 12, "ignore": 1, 0: 17-matrix.bit_count(), 1: matrix.bit_count()}), "node census")
    check(len(gates)-6 + len(inputs) == 136, "tables plus wires including named legs")
    # All 64 (x,y) assignments at once. Pins and both outputs of each splitter are evaluated.
    mask = valid = (1 << 64)-1
    values = []
    for op, src, dst in gates:
        check(len(src)+len(dst) <= 3 and all(p < len(values) for p in src), "arity or cycle")
        args = [values[p] for p in src]
        if op == "leg":
            values.append(sum(((a >> dst[0]) & 1) << a for a in range(64)))
        elif op == "split":
            values.extend(args * 2)
        elif op == "eq":
            valid &= mask ^ args[0] ^ args[1]
        elif op == "ignore":
            check(len(args) == 1, "unary table")
        elif op == "and":
            values.append(args[0] & args[1])
        elif op == "xor":
            values.append(args[0] ^ args[1])
        else:
            values.append(mask * op)
    reference = 0
    for a in range(8):
        b = sum((((matrix >> (3*i)) & a).bit_count() % 2) << i for i in range(3))
        reference |= 1 << (a + 8*b)
    check(valid == reference, "charged graph truth relation")

def rectangles():
    # Verify the rank-seven tensor coefficient by coefficient before squaring two blocks.
    left, right, out = (9, 12, 1, 8, 3, 5, 10), (9, 1, 10, 5, 8, 3, 12), (89, 20, 10, 39)
    for a, b, c in product(range(4), repeat=3):
        pair = sum(((x >> a) & (y >> b) & (out[c] >> i) & 1)
                   for i, (x, y) in enumerate(zip(left, right, strict=True)))
        check(pair % 2 == (a % 2 == b // 2 and c == a // 2 * 2 + b % 2), "rank identity")
    xor = [2*sum(x.bit_count()-1 for x in masks) for masks in (left, right, out)]
    arithmetic = 14**2 + sum(n*c for n, c in zip((4+14, 8+14, 14+8), xor, strict=True))
    check(arithmetic == 948, "arithmetic-only gate count")
    for matrix in range(512):
        charged_graph(matrix)
    print("PASS 948 arithmetic gates only. Separate padded 3x3 graphs, 512 matrices x 64 assignments,")
    print("     61 tables including 12 splitters and 17 pins, 69 internal wires + 6 named legs, volume 136")

def selectors():
    # GF(4) with u^2 = u + 1, including the degree-s coefficient.
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    failures = odd = lists = 0
    for s in range(6):
        test = {}
        for xs in product(range(4), repeat=s):
            poly = [1] + [0]*s
            for x in xs:
                for i in range(s, 0, -1):
                    poly[i] ^= mul[poly[i-1]][x]
            test[xs] = not any(poly[1::2])
            check(test[xs] == all(xs.count(x) % 2 == 0 for x in (1, 2, 3)), "derivative")
        for xs in test:
            lists += 1
            hits = [m for m in range(1 << s) if test[tuple(v if m >> i & 1 else 0 for i, v in enumerate(xs))]]
            pinned = sum(m.bit_count() % 2 == 0 for m in hits)
            check(pinned == 2**(s-len(set(xs))), "masked kernel")
            failures += len(hits) % 2 != pinned % 2
            odd += s % 2 and pinned % 2
    check(failures > 0 and odd == 28, "missing pin and odd-length negative controls")
    print(f"PASS GF(4) selectors on {lists} lists, {failures} unpinned and {odd} literal odd failures")

def scalar_checks():
    for table in range(256):
        a = [(table >> i) & 1 for i in range(8)]
        for p, q in product(range(2), repeat=2):
            direct = sum(a[4*z+i]*a[4*z+2+j]*p**(i+j)*q**(2-i-j) for z, i, j in product(range(2), repeat=3))
            joined = sum(prod(a[4*z+k]*q + a[4*z+k+1]*p for k in (0, 2)) for z in range(2))
            check(direct == joined, "shared contraction")
    for first, second in product(range(4), range(16)):
        solutions = [(x, y) for x, y in product(range(2), repeat=2)
                     if x == ((first & first >> 1) & 1) and y == ((second >> (2*x)) & (second >> (2*x+1)) & 1)]
        check(len(solutions) == 1, "triangular history")
    for g in range(1, 9):
        for k in range(g):
            check(sum(t >> k == 0 and (t & (2**k-1)) == 0 for t in range(1 << g)) == 1, "suffix")
            check(2**(g-k) % 2 == 0, "loose suffix")
    for J, H in ((512, 78), (64, 27)):
        for count in range(96):
            fill = [0]
            for i in range(count):
                if J - fill[-1] < H:
                    check(2*fill[-1] > J, "rollover")
                    fill.append(0)
                fill[-1] += 6 + (7*i) % (H-5)
            check(max(fill) <= J and (len(fill)-1)*J <= 2*sum(fill), "chunk capacity")
    print("PASS weighted private contractions, triangular feedback, suffix multiplicity and chunk fill")

def budgets():
    for delta, A in product((F(1, 16), F(1, 10**10)), (0, 1, 127)):
        lam = delta / 2
        D = A + 1 + lam
        eps = (delta-lam)/(2*D)
        k = int(1/(4*eps))+1
        loss = F(1, 4*k)
        check(loss == F((2*k+1)**2, 4*k)-k-1 and loss < eps and lam+D*eps < delta, "block choice")
    for c in (1, 99, 10**9):
        a = F(1, 20)
        z = a/(8*c)
        b, p = z/8, 37
        delta, rho = b/4, b/(8*p)
        sigma = rho/2
        K = int(max(1/sigma, 1/(2*delta)))+1
        record = a+2*c*z+p*rho
        check(0 < sigma < rho and K*rho > K*sigma > 1 and K*delta > F(1, 2), "rescaling")
        check(record < F(1, 4) < F(1, 2) and 2*a+5*c*z < 13*a/4 < 2-p*rho, "private records")
        check(delta+p*rho < b and 2*b+p*rho < min(a-c*z, z, 1+b), "public and evaluator")
    check(F(1, 4) < F(3, 8) < F(1, 2), "length and guess caps alone need less slack")
    for h, A in product((32, 128, 512), (0, 1, 3)):
        Q = 1 << h
        check((4*Q*(h+1))**A*Q <= Q**(A+2), "extended batch")
    print("PASS exact rectangular, rescaling, record, evaluator and polynomial batch budgets")

def motif():
    def log_bounds(x):
        t = (x-1)/(x+1)
        s = 2*sum(t**i/i for i in range(1, 25, 2))
        return s, s+2*t**25/(25*(1-t*t))
    lo, hi = log_bounds(F(32, 31))
    a, b = log_bounds(F(2))
    for beta in (lo/(2*b), hi/(2*a)):
        e = beta/(11+beta)
        check(F("0.02290184") < beta < F("0.02290185"), "beta")
        check(F("0.0020776") < e < F("0.0020777") and F("0.0010388") < e/2 < F("0.00103885"), "ratio")
    widths = [*range(96), 2**62-1, 2**128]
    for x, y in product(widths, repeat=2):
        w = (6, 3, 10, 12)
        terms = [isqrt(((x+y)*i)**2//(31*32)) for i in w]
        mass = sum(F(t*t*93, 4*i) for t, i in zip(terms, w, strict=True))
        check(32*(sum(terms)+4)**2 >= 31*(x+y)**2 and 32*mass <= 31*(3*x*x+y*y), "motif")
    print(f"PASS {len(widths)**2} balanced widths, rational beta, minimax and half-exponent intervals")

def main():
    check(os.sched_getaffinity(0) == {2}, "run pinned to CPU 2")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track97*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md"]}
    verify_digests(raw)
    status = (HERE/"TRACK97_LEAN_STATUS.md").read_bytes()
    check(sha256(status).hexdigest() == "976d54faa565748aa13b98c1a70b460ee438b89944d69f1c6b1d159dca5a3c11",
          "status and stdout digest")
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500, "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (15, 96, 48), "component inventory")
    print(f"PASS CPU 2, {len(data)} frozen inputs, {len(raw)} sealed files, {len(files)-1} modules and Audit")
    print(f"PASS {n} direct components plus capstone, {d} non-entry definitions, no unused functions")
    print(f"PASS {controls(files, data, raw)} negative controls and live counterparts")
    rectangles()
    scalar_checks()
    selectors()
    budgets()
    motif()

if __name__ == "__main__":
    main()
