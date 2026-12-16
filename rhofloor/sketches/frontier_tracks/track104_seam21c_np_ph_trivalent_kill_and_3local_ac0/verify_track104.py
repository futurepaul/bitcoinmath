#!/usr/bin/env python3
"""Independent Track 104 checks.
Source scanners and adversarial fixtures adapted from Tracks 101 and 102.
The AST analysis never evaluates candidate code. Use CPython 3.14 for the syntax controls.
"""
import ast
import operator as op
import os
import re
from collections import Counter, namedtuple
import sys
from functools import lru_cache
from hashlib import sha256
from itertools import product, combinations
from math import prod
from pathlib import Path
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector"
HASHES = {
    "SEAM_REPORT.md": "dca769c6b39214058ac8950131c7b4cb663f2a2612e19aad4a4955d397046f8c",
    "probe_seam21c.py": "ff24e40b1c700f94df481939ccae03561042e3419f45460f88212f8b2ed577f6",
}
DIGESTS = {
    "Audit.lean": "b9c80e26cddd10d840011ef8497f2b973717091ea5d95230412ae5ae22f027f3",
    "BRIEF.md": "4b510fe56d18b92865e1bb9c8bf8897e542c1b963a5e9da6c4ecaafdd5cc25c5",
    "PROOF_DRAFT.md": "2fac6c3a3c7c3b832db5247b6b9265f7c5eda206488c77f87197660a73bea562",
    "TRACK104_LEAN_STATUS.md": "a42c1b20846deda523c0f921c814358bd06c3986e4c1560c856dbc50a39a3681",
    "Track104.lean": "bfd4dc0d2726f94736c64a7bda662d2f86008ca22533acc2ab4ba0813c733bdc",
    "Track104Adder.lean": "d44134165d43cd0e5e2ff7166541ed9b2684fc80a9b36295b6112b691163316b",
    "Track104Approximation.lean": "0f062851dedc2cb554f0fdd1ef695749e52db72aacb5bf05e0dda23e75115b10",
    "Track104Barriers.lean": "f27558a4b5ac932972d2db8c099369daf886a80a3fb78797c84fed21c63829f8",
    "Track104Baseline.lean": "212cd1e158233dfe871ca9e03cddb24df02206878a409d91675557c58fdf13a3",
    "Track104Circuits.lean": "58f84c06ea3a973775537cfcc92ac40d2ccf74c918da0a513d9c9401c35024dc",
    "Track104Compiler.lean": "9310eb9ffefbe8f1034f248f4f8b05491f546c7e989588ed7a8b4025c849a759",
    "Track104Cover.lean": "b1116d829736de1864ced01c91a810fc4d13c019d19c288257542ae6d2fd7c42",
    "Track104Degree.lean": "f5434e45b14b9ab18894d988b64cd8ab503e84d1f67678b8834aa8e42dc6b883",
    "Track104Forest.lean": "ac6789fc91f08cda2bb6452761ebca0a7d1f3a2731af0c93791b8d73b20a72cb",
    "Track104Hierarchy.lean": "44b23f6ef6c2e75aeae03a34e8ba7663e91d3dca2bc8b26a4f441c64c026ef2c",
    "Track104Hole.lean": "a20d516d8cda11d1d81814454d6b4954e7634ab6e2f35f4e8f59999a210d3134",
    "Track104Isolation.lean": "665c37cb687f4c5309ae792534fb29b32f7daa4a66c630c8c46c0e318da6279e",
    "Track104Majority.lean": "b55a4d59fdf7f744c65a6ceb1d2480ac2e160b66a8075378fe87e04811421dff",
    "Track104Models.lean": "ce5d96be32f82a941d415a01a69d8ca5c783bba42b90e4a943583bfa90327305",
    "Track104Obstruction.lean": "8c0d9350f44f13059973aa7d88bd8ecb361bef799b77be00c8d5c7a0d19e794f",
    "Track104Optimal.lean": "98b3799a7120d9186160fdfef1409e1feeb442a7f020470be5c8a83b7a75bd2e",
    "Track104Screen.lean": "7d499706e724e3a3454f1969360af2fcfe3e8ce4ac2ab54bd5d6447d7bcc10e9",
    "Track104Sparse.lean": "944b3c965bec14ac13c19b2df29e1c02770c6935c2c2513fc6876536e291455e",
    "Track104Tensor.lean": "30a9f4f3bfd6ac15f4adf6bab3217cd22cd2bf53ee445133c078912bedd51d2b",
    "Track104Transfer.lean": "5d0eef5bb8bda73a3806ae71b20cb0a580dbce0e1d262166543962466fb3e341",
    "Track104Unroll.lean": "7c7f34713535ed1390d232d88d8547f7f8732db6131a67a28e02103f6e2c456b",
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
    if not ok: raise ValueError(message)

def verify_digests(raw):
    check(raw.keys() == DIGESTS.keys(), "source inventory")
    for name, expected in DIGESTS.items():
        check(sha256(raw[name]).hexdigest() == expected, "SHA-256 " + name)

def provenance(data):
    check({name: sha256(src).hexdigest() for name, src in data.items()} == HASHES, "Stage 1 hash")

CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|[^xuU\n]))'")
TOKEN = re.compile(r"""«[^»]*»|''|--[^\n]*|/-|"(?:[^"\\]|\\[\s\S])*"|(?<![\w'!?»])""" + CHAR.pattern +
                   r"""|(?<![\w'!?»])'|["«]""")
COMMENT = re.compile(r"/-|-/")

@lru_cache(maxsize=384)
def clean(text, mark_literals=False):
    # Tokenize outside comments only. Nested block comments ignore all quoting.
    out, pos = list(text), 0
    while match := TOKEN.search(text, pos):
        token, pos = match[0], match.end()
        check(token != "'", "malformed character literal")
        check(token != '"', "comment or string nesting")
        check(token != "«", "unclosed identifier")
        if token.startswith("«") or token == "''": continue
        if token == "/-":
            depth = 1
            while depth:
                sep = COMMENT.search(text, pos)
                check(sep, "comment or string nesting")
                depth += 1 if sep[0] == "/-" else -1
                pos = sep.end()
        out[match.start():pos] = re.sub(r"[^\n]", " ", text[match.start():pos])
        if mark_literals and token[0] in "\"'": out[match.start()] = "!"
    return "".join(out)

GROUP = IDENT + r"(?:\s+" + IDENT + r")*"
TYPED = re.compile(r"[(\{⦃]\s*(" + GROUP + r")\s*:\s*(?![=])(" + NAME + r")")
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\b")
MASTER, AUDIT = "Track104.lean", "Audit.lean"
PRE, CAP = "RhoFloor.Track104", "track104_master_capstone"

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
DELIMITER = re.compile(r"«[^»]*»|:=|=>|<;>|\|\|| in |\b(?:where|if|then|else)\b|[({\[⦃⟨)}\]⦄⟩:←|↦∀∃∑∏,;\n]")

@lru_cache(maxsize=384)
def head_end(text):
    return subblock_end(text, 0, head=True)

def subblock_end(text, pos, strict_less=False, stops=(), start=None, term=False, head=False, arm=False):
    """Track brackets for all scopes, nested branches for terms and indentation for tactics."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = nested = quantifiers = 0
    for token in DELIMITER.finditer(text, pos if start is None else start):
        i, c = token.start(), token[0]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            if not depth: return i
            depth -= 1
        elif not depth:
            if head:
                if c in (":", ":=", "←", "|", "where"):
                    return i
                continue
            if (term or arm) and c in ("if", "then", "else"):
                if not nested and c != "if": return i
                nested += (c == "if") - (c == "else")
            # A whole success arm runs up to its matching else regardless of layout.
            # Local declarations inside it still respect their own indentation.
            if nested or (arm and not strict_less): continue
            quantifiers += term and c in "∀∃∑∏"
            if c == "," and quantifiers:
                quantifiers -= 1
                continue
            if c in stops or (term and c in (":=", "|")) or (not strict_less and c in (";", " in ")):
                return i
            if c == "\n":
                line = text[i+1:].split("\n", 1)[0]
                following = len(line) - len(line.lstrip())
                if re.search(r"(?:[=+*/∧∨↔→≤≥≠⊔⊓∈∉<>-]|&&|\|\|)\s*$", text[:i]) or re.match(
                        r"\s*(?:[=+*/∧∨↔→≤≥≠⊔⊓∈∉<>-]|&&|\|\|)", line):
                    continue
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
        # Types on pattern groups do not propagate to their components.
        i = lo
        if ctor := re.compile(r"\." + NAME).match(body, i, hi):
            i = ctor.end()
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
                end = subblock_end(body, branch+4, arm=True)
                pattern(lo, sep, end, branch+4)
                continue
        end = subblock_end(body, m.start(), True, arm=True)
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
    # Stop at sibling tactics or arms, respecting nested headers.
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
            if not with_kw or body.startswith(arrows, hi): continue
            lo = with_kw.end()
            while re.match(r"\n[ \t]*\|", body[hi:]):
                sibling = subblock_end(body, m.start(), stops=(*arrows, ":=", "<;>"), start=hi+1)
                if body.startswith(arrows, sibling): break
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track104\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track104."):
            if name.startswith(prefix):
                return available.get(name[len(prefix):])
        for prefix in prefixes:
            if prefix + name in available:
                return available[prefix + name]
        return None
    for m in re.finditer(r"(?<![.\w'₀-₉])" + NAME, body):
        if m[0][0].isdigit(): continue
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
        if root in KEYWORDS or root == "univ": continue
        value = resolve(root)
        if dot and value and value.kind in ("def", "abbrev", "opaque"):
            yield value.index
        elif target := resolve(m[0]):
            yield target.index

def check_defs(entries, fields, visible):
    # Local declarations shadow imports. Search inner namespaces first.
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
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 447", "roots.size == 447", "unless seen.contains n",
                   "afterMain.pos == pos", "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track104\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track104\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and re.search(r"\{ env := env \}\s+run_cmd do", audit) and audit.count("Parser.parseCommand input") == 2 and "input.atEnd state.pos" in audit
          and audit.count(tail) == 1 and tail + "\n  let mods ← moduleList" in audit
          and audit.rstrip().endswith("fileMap := default } { env := env }"), "audit final command")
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
        stacks[node], current, bound = stack, stack[-1], local[stack[-1]]
        if isinstance(node, (ast.Yield, ast.YieldFrom)): generators.add(current)
        def walk(items, context=stack):
            for child in filter(None, items):
                if node in headers and context[-1] is not node: headers[node].append(child)
                visit(child, context)
        if isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            headers[node] = []
            if isinstance(node, functions): declarations.append(node)
            if not isinstance(node, ast.Lambda):
                bound.add(node.name.id if isinstance(node, ast.TypeAlias) else node.name)
                walk(getattr(node, "decorator_list", ()))
            # PEP 695 names cover bounds, defaults, annotations and body, excluding decorators.
            outer = stack
            if params := getattr(node, "type_params", ()):
                outer += (scope(("type", node), (p.name for p in params)),)
                for param in params: walk(ast.iter_child_nodes(param), outer)
            if isinstance(node, ast.TypeAlias):
                walk([node.value], outer)
                return
            inner = outer + (scope(node),)
            if isinstance(node, ast.ClassDef):
                walk((*node.bases, *node.keywords), outer)
            else:
                args = node.args
                params = [p for p in ast.iter_child_nodes(args) if isinstance(p, ast.arg)]
                local[node].update(p.arg for p in params)
                walk((p.annotation for p in params), outer)
                walk((*args.defaults, *args.kw_defaults, getattr(node, "returns", None)), outer)
            walk([node.body] if isinstance(node, ast.Lambda) else node.body, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk([gen.iter], inner if i else stack)
                walk((gen.target, *gen.ifs), inner)
            walk([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], inner)
            return
        if isinstance(node, ast.NamedExpr):
            dest = next(s for s in reversed(stack) if not isinstance(s, comps))
            stacks[node.target] = stack[:stack.index(dest)+1]
            local[dest].add(node.target.id)
            walk([node.value])
            return
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
            bound.add(node.id)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            (glob if isinstance(node, ast.Global) else nonlocal_names)[current].update(node.names)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            bound.update(a.asname or a.name.split(".")[0] for a in node.names)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
            bound.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest: bound.add(node.rest)
        walk(ast.iter_child_nodes(node))
    def resolve(stack, name):
        for s in reversed(stack):
            if isinstance(s, ast.ClassDef) and s is not stack[-1] and not isinstance(stack[-1], tuple):
                continue
            if name in glob[s] or name in local[s] and name not in nonlocal_names[s]:
                return tree if name in glob[s] else s
        return None
    visit(tree, (scope(tree),))
    # Propagate each transfer through intervening finally blocks.
    reached, active, pending, binding = set(), set(), set(), {}
    cache, transfers = {}, []
    unknown, absent = frozenset([None]), object()
    descriptors = {k: frozenset([k]) for k in ("classmethod", "staticmethod")}
    def join(*paths):
        return {key: frozenset().union(*(p.get(key, {absent} if isinstance(key[0], (tuple, ast.ClassDef)) else unknown) for p in paths))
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
            if isinstance(x, ast.Constant): return x.value
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and not x.keywords:
                if x.func.id in ("range", "slice") and resolve(stacks[x], x.func.id) is None:
                    args = list(map(constant, x.args))
                    if all(a is None or isinstance(a, int) for a in args):
                        return (range if x.func.id == "range" else slice)(*args)
            if isinstance(x, ast.Slice):
                parts = [constant(p) if p else None for p in (x.lower, x.upper, x.step)]
                return slice(*parts) if all(p is None or isinstance(p, int) for p in parts) else absent
            if isinstance(x, ast.Subscript): return constant(x.value)[constant(x.slice)]
            if isinstance(x, ast.BoolOp):
                for part in x.values:
                    value = constant(part)
                    if value is absent or bool(value) == isinstance(x.op, ast.Or) or part is x.values[-1]:
                        return value
            if isinstance(x, ast.IfExp):
                if (test := truth(x.test)) is not None: return constant(x.body if test else x.orelse)
                a, b = constant(x.body), constant(x.orelse)
                return a if type(a) is type(b) and a == b else absent
            if isinstance(x, ast.UnaryOp) and (a := constant(x.operand)) is not absent:
                return operators[type(x.op)](a)
            if isinstance(x, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
                items = [constant(e) for e in ast.iter_child_nodes(x) if isinstance(e, ast.expr)]
                if absent in items: return absent
                if isinstance(x, ast.Dict):
                    return absent if None in x.keys else dict(zip(items[:len(x.keys)], items[len(x.keys):]))
                return {ast.Tuple: tuple, ast.List: list, ast.Set: set}[type(x)](items)
            if isinstance(x, ast.BinOp):
                a, b = constant(x.left), constant(x.right)
                if absent in (a, b) or isinstance(x.op, ast.Mod) and isinstance(a, (str, bytes)): return absent
                if isinstance(x.op, (ast.Pow, ast.LShift)) and b > 1024: return absent
                if isinstance(x.op, ast.Mult) and any(isinstance(v, (str, bytes, tuple, list)) for v in (a, b)):
                    seq, n = (b, a) if isinstance(a, int) else (a, b)
                    if not isinstance(n, int) or len(seq)*n > 4096: return absent
                value = operators[type(x.op)](a, b)
                return absent if isinstance(value, int) and value.bit_length() > 65536 else value
            if isinstance(x, ast.Compare):
                a = constant(x.left)
                for kind, part in zip(x.ops, x.comparators):
                    if a is absent or (b := constant(part)) is absent: return absent
                    if not operators[type(kind)](a, b): return False
                    a = b
                return True
        except (ArithmeticError, ValueError, TypeError, LookupError):
            pass
        return absent
    def truth(expr, values=unknown):
        if (value := constant(expr)) is not absent: return bool(value)
        if isinstance(expr, ast.BoolOp):
            stop = isinstance(expr.op, ast.Or)
            if any(truth(e) is stop for e in expr.values): return stop
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not) and (t := truth(expr.operand)) is not None:
            return not t
        if isinstance(expr, ast.IfExp) and (t := truth(expr.body)) is not None and t == truth(expr.orelse):
            return t
        if isinstance(expr, (ast.List, ast.Set, ast.Tuple)) and any(not isinstance(e, ast.Starred) for e in expr.elts):
            return True
        tests = {v if isinstance(v, bool) else True if isinstance(v, (*functions, ast.ClassDef, ast.Lambda))
                 else bool(v[1]) if isinstance(v, tuple) and v[0] in ("seq", "dict", "index", "bound")
                 else None for v in values}
        return tests.pop() if len(tests) == 1 else None
    def flag_key(stmt):
        test = stmt.test if isinstance(stmt, ast.If) else None
        while isinstance(test, (ast.UnaryOp, ast.BoolOp)):
            if isinstance(test, ast.UnaryOp):
                if not isinstance(test.op, ast.Not): return
                test = test.operand
            else:
                parts = [x for x in test.values if truth(x) is not isinstance(test.op, ast.And)]
                if len(parts) != 1: return
                test = parts[0]
        if isinstance(test, ast.Name): return resolve(stacks[test], test.id), test.id
    def block(items, state, errors=None):
        items = list(items)
        for i, item in enumerate(items):
            # Split a repeated flag before the first test. Normal stores invalidate the
            # assumption, and correlated writes stay together through the rest of the block.
            key = flag_key(item)
            flags = state.get(key, unknown)
            if key and flags <= {None, True, False} and truth(None, flags) is None and any(
                    flag_key(t) == key for t in items[i+1:]):
                paths = [state | {key: frozenset([b])} for b in (True, False)]
                paths = [p for p in paths if block(items[i:], p, errors)]
                state.update(join(*paths))
                return bool(paths)
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or constant(item.value) is not absent)
                pure |= isinstance(item, ast.Assign) and constant(item.value) is not absent and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure: errors.append(state.copy())
            if step(item, state) is None: return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True
    def linearizations(cls, header, state):
        # C3 merges the ordered parent MROs and the direct base list. Keep
        # alternatives distinct when a base expression has multiple possible values.
        for bases in product(*(header[b] for b in cls.bases)):
            for rows in product(*(state.get((b, None), ((b,),)) for b in bases)):
                order, tails = [cls], [*rows, bases]
                while any(tails):
                    head = next((r[0] for r in tails if r and all(r[0] not in t[1:] for t in tails if t)), absent)
                    if head is absent: break
                    order.append(head)
                    tails = [t[1:] if t[0] is head else t for t in tails if t]
                else: yield tuple(order)
    def attribute(owner, name, state):
        if owner == "builtins": return descriptors.get(name, unknown)
        parent = isinstance(owner, tuple) and owner[0] == "super"
        receiver = owner[2] if parent else owner
        instance = isinstance(receiver, tuple) and receiver[0] == "inst"
        cls = receiver[1] if instance else receiver
        if not isinstance(cls, ast.ClassDef): return unknown
        methods = set()
        for order in state.get((cls, None), ()):
            if not order or parent and owner[1] not in order: continue
            start = order.index(owner[1])+1 if parent else 0
            values = set()
            for c in order[start:]:
                found = state.get((c, name), {absent})
                values.update(found - {absent})
                if absent not in found: break
            for fn in values:
                kind = binding.get(fn)
                target = cls if kind == "class" else receiver if instance and kind == "instance" else None
                methods.add(("bound", fn, target) if target else fn)
        shadow = state.get((owner, name), {absent}) if instance and not parent else {absent}
        return frozenset(shadow - {absent} | (methods if absent in shadow else set())) or unknown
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
                if not isinstance(fn, (*functions, ast.Lambda)) or fn in active: continue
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
                    if isinstance(fn, ast.Lambda): context[fn, None] = step(fn.body, context)
                    normal = isinstance(fn, ast.Lambda) or block(fn.body, context)
                    exits = [p for kind, p in take(start) if kind is ast.Return]
                    if normal: exits.append(context)
                    active.remove(fn)
                    out = join(*exits)
                    cache[key] = {k: v for k, v in out.items() if k[0] is not fn}, out.get((fn, None), unknown)
                effects, result = cache[key]
                if fn not in generators:
                    asynchronous = isinstance(fn, ast.AsyncFunctionDef)
                    results.update(pack("await", fn, result) if asynchronous else result)
                    if not asynchronous and (fn in binding or isinstance(fn, ast.Lambda)): path.update(effects)
        state.update(join(*paths))
        return frozenset(results) or unknown
    def element(values, i):
        result = set()
        for v in values:
            if isinstance(v, tuple) and v[0] == "seq" and isinstance(i, slice) and i.step != 0:
                result.add(("seq", v[1][i], v[2]))
            elif isinstance(v, tuple) and v[0] == "seq" and isinstance(i, int) and -len(v[1]) <= i < len(v[1]):
                result.update(v[1][i])
            elif isinstance(v, tuple) and v[0] == "dict" and isinstance(i, str):
                result.update(dict(v[1]).get(i, unknown))
            else: result.update(unknown)
        return frozenset(result)
    def matches(pat, value):
        if isinstance(pat, ast.MatchAs): return True if pat.pattern is None else matches(pat.pattern, value)
        if isinstance(pat, ast.MatchOr):
            options = {matches(p, value) for p in pat.patterns}
            return True if True in options else None if None in options else False
        if value is not absent:
            if isinstance(pat, ast.MatchSequence):
                if not isinstance(value, (tuple, list, range)): return False
                pats = pat.patterns
                star = next((i for i,p in enumerate(pats) if isinstance(p, ast.MatchStar)), None)
                gap = len(value) - len(pats)
                if gap < -1 or star is None and gap: return False
                parts = {matches(p, value[i if star is None or i < star else i+gap])
                         for i,p in enumerate(pats) if i != star}
                return False if False in parts else None if None in parts else True
            if isinstance(pat, ast.MatchSingleton): return value is pat.value
            if isinstance(pat, ast.MatchValue) and (literal := constant(pat.value)) is not absent:
                return value == literal
    def scalar(value):
        return frozenset([("index", value) if type(value) in (int, slice) else bool(value)])
    def step(node, state, alias=False):
        if node is None: return unknown
        stack = stacks[node]
        def slot(name):
            return resolve(stack, name), name
        def store(target, values=unknown, state=state):
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, (ast.Tuple, ast.List)):
                offset = 0
                for i, child in enumerate(target.elts):
                    if isinstance(child, ast.Starred):
                        offset = len(target.elts)
                        store(child.value, element(values, slice(i, i+1-offset or None)), state)
                    else: store(child, element(values, i-offset), state)
            elif isinstance(target, ast.Attribute):
                owners = step(target.value, state)
                for obj in owners:
                    if isinstance(obj, ast.ClassDef) or isinstance(obj, tuple) and obj[0] == "inst":
                        key = obj, target.attr
                        if isinstance(target.ctx, ast.Del): values = frozenset([absent])
                        state[key] = values if len(owners) == 1 else state.get(key, frozenset([absent])) | values
            else: step(target, state)
        def merge(*paths):
            if paths:
                state.update(join(*paths))
                return unknown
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
        elif isinstance(node, ast.Constant): return scalar(node.value)
        elif isinstance(node, (ast.UnaryOp, ast.BinOp, ast.Slice, ast.Call)) and type(v := constant(node)) in (int, slice):
            # Folding a conditional value need not make its test side-effect free.
            block(ast.iter_child_nodes(node), state)
            return scalar(v)
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            test = truth(node.operand, step(node.operand, state))
            return unknown if test is None else frozenset([not test])
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state:
                key = tree, node.id  # class bodies can fall back to globals before a store
            return read(state.get(key, descriptors.get(node.id, unknown) if key[0] is None else unknown))
        elif isinstance(node, (ast.Tuple, ast.List)):
            # Expand starred subexpressions in order, including computed sequences.
            paths = [()]
            for item in node.elts:
                if isinstance(item, ast.Starred):
                    values = step(item.value, state, alias)
                    tails = [v[1] for v in values if isinstance(v, tuple) and v[0] == "seq"]
                    if len(tails) < len(values): tails.extend([(), (unknown,)])
                else: tails = [(step(item, state, alias),)]
                paths = [p + t for p in paths for t in tails]
            return frozenset().union(*(pack("seq", node, p) for p in paths)) or unknown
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
        elif isinstance(node, ast.Slice):
            parts = []
            for part in (node.lower, node.upper, node.step):
                if part is None:
                    parts.append([None])
                    continue
                values = step(part, state)
                parts.append([v[1] if isinstance(v, tuple) and v[0] == "index" and type(v[1]) is int
                              else absent for v in values])
            return frozenset(("index",slice(*args)) if absent not in args else None for args in product(*parts))
        elif isinstance(node, ast.Subscript):
            values = step(node.value, state, True)
            indices = step(node.slice, state)
            return read(frozenset().union(*(element(values, i[1] if isinstance(i, tuple) and i[0] == "index"
                                                    else constant(node.slice)) for i in indices)))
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
                else: args.append(step(arg, state))
            for kw in node.keywords:
                value = step(kw.value, state)
                if kw.arg is not None:
                    named[kw.arg] = value
                else:
                    named.update(pair for v in value if isinstance(v, tuple) and v[0] == "dict" for pair in v[1])
            if (isinstance(node.func, ast.Name) and node.func.id == "range" and resolve(stack, "range") is None
                    and not node.keywords and 1 <= len(args) <= 3):
                # Keep bounded ranges as sequences even when the loop reads an alias.
                r = constant(node)
                if not isinstance(r, range):
                    bounds = []
                    for values in args:
                        v = next(iter(values)) if len(values) == 1 else None
                        if not (isinstance(v, tuple) and v[0] == "index" and type(v[1]) is int): return unknown
                        bounds.append(v[1])
                    if len(bounds) == 3 and bounds[2] == 0: return unknown
                    r = range(*bounds)
                if not r[4096:]: return pack("seq", node, tuple(map(scalar, r)))
                return unknown
            if isinstance(node.func, ast.Name) and node.func.id == "super" and resolve(stack, "super") is None:
                if not args and isinstance(fn := stack[-1], functions):
                    cls = next((s for s in reversed(stack) if isinstance(s, ast.ClassDef)), None)
                    if params := fn.args.posonlyargs + fn.args.args:
                        args = [[cls], state.get((fn, params[0].arg), unknown)]
                if len(args) == 2: return frozenset(("super", base, obj) for base, obj in product(*args))
            return invoke(callee, state, node, args, named)
        elif isinstance(node, ast.Dict) and all(isinstance(k, ast.Constant) and isinstance(k.value, str) for k in node.keys):
            return pack("dict", node, tuple((k.value, step(v, state)) for k, v in zip(node.keys, node.values)))
        elif isinstance(node, ast.Await):
            return frozenset().union(*(v[1] for v in step(node.value, state) if isinstance(v, tuple) and v[0] == "await")) or unknown
        elif isinstance(node, ast.Return): state[stack[-1], None] = step(node.value, state)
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
                    if default is not None: state[("defaults", node), p.arg] = header[default]
                if isinstance(node, ast.Lambda): return read(frozenset([node]))
            else:
                state[node, None] = frozenset(linearizations(node, header, state))
                block(node.body, state)
            decorated = frozenset([node])
            for dec in reversed(node.decorator_list):
                for name, marker in descriptors.items():
                    if header[dec] == marker: binding[node] = name.removesuffix("method")
                instance = any(isinstance(v, tuple) and v[0] == "inst" for v in header[dec])
                if instance or any(isinstance(v, functions) for v in header[dec]):
                    pending.add(node)
                    decorated = invoke(header[dec], state, dec, (decorated,))
                    pending.remove(node)
                    if node in decorated: binding.setdefault(node, "instance")
            if not node.decorator_list: binding[node] = "instance"
            state[slot(node.name)] = decorated
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, alias=True)
                for target in targets: store(target, values)
                if isinstance(node, ast.NamedExpr): return read(values)
            if isinstance(node, ast.AnnAssign): step(node.annotation, state)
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
                value = unknown
                if isinstance(node, ast.Import) and item.name == "builtins": value = frozenset(["builtins"])
                if isinstance(node, ast.ImportFrom) and node.module == "builtins" and not node.level:
                    value = descriptors.get(item.name, unknown)
                state[slot(item.asname or item.name.split(".")[0])] = value
        elif isinstance(node, (ast.If, ast.IfExp)):
            test, paths, values = truth(node.test, step(node.test, state)), [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if test is not None and flag != test: continue
                path = state.copy()
                if isinstance(node, ast.IfExp): values.update(step(arm, path, alias))
                elif not block(arm, path): continue
                paths.append(path)
            merged = merge(*paths)
            return frozenset(values) or merged
        elif isinstance(node, ast.Compare):
            left = step(node.left, state)
            for i, part in enumerate(node.comparators, 1):
                right = step(part, state)
                if len(node.ops) == 1 and isinstance(node.ops[0], (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
                    if all(isinstance(v, tuple) and v[0] == "index" and type(v[1]) is int for v in left | right):
                        return frozenset(operators[type(node.ops[0])](a[1], b[1]) for a,b in product(left, right))
                if i < len(node.ops) and constant(ast.Compare(node.left, node.ops[:i], node.comparators[:i])) is False:
                    break
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias)
                test = truth(item, value)
                if test in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    # A short-circuit result necessarily has the stopping truth value.
                    if test is None and item is not node.values[-1]:
                        value = (stop if v is None else v for v in value if truth(None, (v,)) in (None, stop))
                    values.update(value)
                if test is stop: break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Unroll small known sequences. Use a fixed point for larger or unknown loops.
            loop = isinstance(node, ast.While)
            expr = node.test if loop else node.iter
            values = step(expr, state)
            initial = truth(expr, values)
            if initial is False: return unknown if block(node.orelse, state) else None
            sequence, target = None, unknown
            if isinstance(node, ast.For):
                v = next(iter(values)) if len(values) == 1 else None
                if isinstance(v, tuple) and v[0] == "seq":
                    if len(v[1]) <= 4096: sequence = v[1]
                    else: target = frozenset().union(*v[1])
                elif isinstance(r := constant(expr), (range, str, bytes)) and not r[4096:]: sequence = tuple(map(scalar, r))
            nonempty, exits, iteration = initial is True, [], 0
            while True:
                path, back = state.copy(), []
                if not loop: store(node.target, target if sequence is None else sequence[iteration], path)
                start = len(transfers)
                if block(node.body, path): back.append(path)
                for kind, branch in take(start):
                    if kind in (ast.Break, ast.Continue):
                        (exits if kind is ast.Break else back).append(branch)
                    else: transfers.append((kind, branch))
                if not back: break
                path = join(*back)
                if sequence is not None:
                    iteration += 1
                    if iteration == len(sequence): break
                    merge(path)
                    continue
                if loop and truth(expr, step(expr, path)) is False: break
                combined = join(state, path)
                if combined == state: break
                merge(combined)
            if nonempty: merge(*back)
            infinite = loop and truth(expr) is True
            if not infinite and (back or not nonempty) and block(node.orelse, state): exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            start, errors, normal, paths = len(transfers), [], state.copy(), []
            falls_through = block(node.body, normal, errors)
            if any(h.type is None for h in node.handlers):
                transfers[start:] = [exit for exit in transfers[start:] if exit[0] is not ast.Raise]
            elif errors and node.finalbody: transfers.append((ast.Raise, join(*errors)))
            if falls_through and block(node.orelse, normal): paths.append(normal)
            for handler in node.handlers if errors else []:
                path = join(*errors)
                step(handler.type, path)
                if handler.name: path[slot(handler.name)] = unknown
                if block(handler.body, path):
                    if handler.name: path[slot(handler.name)] = unknown
                    paths.append(path)
            if node.finalbody:
                for kind, path in take(start):
                    if block(node.finalbody, path): transfers.append((kind, path))
                paths = [p for p in paths if block(node.finalbody, p)]
            return merge(*paths)
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths, subject = [], constant(node.subject)
            for case in node.cases:
                hit = matches(case.pattern, subject)
                if hit is False: continue
                path = state.copy()
                step(case.pattern, path)
                guard = truth(case.guard, step(case.guard, path)) if case.guard else True
                if case.guard: merge(path if hit else join(state, path))
                if guard is not False and block(case.body, path): paths.append(path)
                if hit and guard is True: break
            else: paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            # Collect each possible skip *after* the iterable or filter runs.
            path, skips = state.copy(), []
            for gen in node.generators:
                populated = truth(gen.iter, step(gen.iter, path))
                if populated is False: return merge(path, *skips)
                if isinstance(node, ast.GeneratorExp) or populated is None: skips.append(path.copy())
                step(gen.target, path)
                for cond in gen.ifs:
                    test = truth(cond, step(cond, path))
                    if (isinstance(cond, ast.Name) and isinstance(gen.target, ast.Name) and cond.id == gen.target.id
                            and isinstance(gen.iter, (ast.List, ast.Tuple, ast.Set)) and len(gen.iter.elts) == 1):
                        test = truth(gen.iter.elts[0])
                    if test is not True: skips.append(path.copy())
                    if test is False: return merge(*skips)
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            return merge(path, *skips)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name: state[slot(node.name)] = unknown
            if isinstance(node, ast.MatchMapping) and node.rest: state[slot(node.rest)] = unknown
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
        cases.append((python_inventory, injected, f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    def reject(source):
        cases.append((python_inventory, source, "unused Python function ['dead']"))
    cls = "class C:\n    def dead(self): pass\n"
    for setup, name in (("def check(): pass", "check"), ("class C: pass", "C")):
        reject(dead + f"{setup}\nif not ({name},)[0]: dead()")
        python_inventory(dead + f"{setup}\nif ({name},)[0]: dead()")
    for guard in ("not flag and True", "True and not flag", "False or not flag", "not flag or False", "not not not flag"):
        reject(dead + f"if flag: dead = 1\nif {guard}: dead = 2\n_ = dead")
    for body in ("i and dead()", "i == 1 and dead()"): reject(dead + "for i in (0,): " + body)
    python_inventory(cls + "for D in (C,): D().dead()")
    loop = dead + "flag = False\nfor i in (0,):\n    if flag: dead()\n    flag = True"
    reject(loop)
    python_inventory(loop.replace("(0,)", "(0,)*2"))
    for test in ["not (False or True)", "True and False", "~-1", "1 > 2", "0 if +1 else 1", "[]", "()", "{}", "2-2",
                 "(False,)[0]", "(1,False)[-1]", "[1][:0]", "False if flag else False", "flag and False",
                 "not (flag or True)", "not (flag or (1==1))", "not (flag or (C,)*1)", "(False if flag else False) == True"]:
        reject(dead + f"if {test}: dead()")
        python_inventory(dead + f"if {test}: pass\nelse: dead()")
    for expr in ["if False: dead()", "while False: dead()", "while not True: dead()", "if True: pass\nelse: dead()", "False and dead()",
                 "True or dead()", "flag and False and dead()", "flag or True or dead()", "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + expr)
    for seq in ("()", "(0,)*0", "(*(),)", "(1,)[1:]", "range(0)"):
        reject(dead + f"for i in {seq}: dead()")
        python_inventory(dead + f"for i in {seq}: break\nelse: dead()")
    for seq in ("(0,)*1", "(1,)+()", "(*(1,),)", "(1,)[::-1]", "(C,)*1 or ()", "range(1)"):
        reject(dead + f"for i in {seq}: break\nelse: dead()")
        reject(dead + f"def run():\n    for i in {seq}: return\n    dead()\nrun()")
        python_inventory(dead + f"for i in {seq}: dead()")
    for setup, seq in (("r = range({})", "r"), ("n = {}", "range(n)"), ("n = {}\nr = range(n)", "r")):
        reject(dead + f"{setup.format(0)}\nfor i in {seq}: dead()")
        python_inventory(f"def live(): return 1\n{setup.format(1)}\nfor i in {seq}: live()")
    reject(dead + "n = 1\nr = range(n)\nfor dead in r: pass\n_ = dead")
    python_inventory(dead + "n = 0\nr = range(n)\nfor dead in r: pass\n_ = dead")
    for args in ("2,2", "0,2,-1", "3*2%3", "1-1"):
        reject(dead + f"for i in range({args}): dead()")
        python_inventory(dead + f"for dead in range({args}): pass\n_ = dead")
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    unpack += ["[D, *tail] = [C, 0, 1]", "[*head, D] = [1, C]", "*_, (D, _) = ((C, 0),)"]
    for rhs in ("(C,) + ()", "() + (C,)", "(C,) * 1", "(C,) * 2", "(C,) or ()", "() or (C,)", "[C] + []", "(*(C,),)", "[*(C,)]", "(*((C,) + ()),)"):
        fixed = ("D, _", "_, D") if "* 2" in rhs else ("D,",)
        unpack.extend(f"{lhs} = {rhs}" for lhs in ("D, *_", "*_, D", *fixed))
    unpack += ["_, D, *tail = (0, *(C,), 1)", "(D,), *_ = ((*(C,),),)", "_, *mid, D = (0, *(C,))"]
    unpack += ["D = (C,)[-1]", "D = (C,)[+0]", "i=-1; D = [other,C][i] or other", "i=-1; D, = [other,C][i:]", "D, = (C,)[:1]", "D, = (0,C)[-1::-2]", "D = (C,)[::-1][0]"]
    unpack += ["D, = ((C,) if flag else ()) or (C,)", "i = -1; D = (C,)[i]", "s = slice(-1,None); D, = (0,C)[s]"]
    unpack += [f"D, = {seq} or ()" for seq in ("(C,)+()", "(C,)*1", "(*(C,),)", "(C,)[-1:]")]
    for seq in ("[C] + []", "[0,C][-1:]", "((C,) if flag else ()) or (C,)", "(((C,) if flag else ()) and ()) or (C,)", "(C,0)[:-1]", "(0,C)[::-1][:1]", "(C,) or (other,)", "() or (C,)"):
        unpack.extend([f"D, *_ = {seq}", f"D = ({seq})[-1]", f"v = {seq}; D, = v or ()"])
    unpack += ["for D, in [(C,)]: pass", "for [_, (*fs, _)] in [(0, (C, 1))]: D = fs[0]", "i=-1; D=(0,C)[i] or other"]
    for seq in ("range(3)", "range(2,-1,-1)", "(0,1,2)"):
        reject(dead + f"for i in {seq}:\n    if i == 4: dead()")
        python_inventory(dead + f"for i in {seq}:\n    if i == 2: dead()")
    for assignment in unpack:
        python_inventory(cls + assignment + "\nD().dead()")
        reject(cls + assignment + "\nD.dead = 1; _ = C.dead")
    for code in ["def run(x): x.f()\nrun(C())", "def run(x): x.f()\nrun(x=C())",
                 "def run(x=C()): x.f()\nrun()", "def run(*a): a[0].f()\nrun(*(C(),))",
                 "def run(**kw): kw['x'].f()\nrun(**{'x': C()})", "def g(x): return x\ng(C()).f()",
                 "async def run(x=C()): x.f()\nrun()", "async def g(): return C()\nasync def run(): (await g()).f()\nrun()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
        reject(cls + code.replace(".f()", ".dead()").replace("C()", "other"))
    for proxy in ("super()", "super(D, self)"):
        python_inventory(cls + f"class D(C):\n    def run(self): {proxy}.dead()\nD().run()")
    bases = cls.replace("class C", "class A") + cls.replace("class C", "class B")
    for body in (" pass\nD.dead(D())", " pass\nD().dead()", "\n    def run(self): super().dead()\nD().run()"):
        reject(bases + "class D(A,B):" + body)
        python_inventory("class A: dead = 1\ndel A.dead\n" + cls + "class D(A,C):" + body)
    python_inventory("class A:\n    def run(self): super().dead()\n" + cls + "class D(A,C): pass\nD().run()")
    reject(cls + "class A(C): pass\nclass B(C):\n    def dead(self): pass\nclass D(A,B): pass\nD().dead()")
    for call, method in [("cls().live()", "def live(self): pass"), ("cls.live()", "@classmethod\n    def live(cls): pass")]:
        base = f"class A:\n    @classmethod\n    def run(cls): {call}\n"
        for name in ("A", "S"):
            src = base + ("class S(A):\n" if name == "S" else "") + "    " + method + "\n"
            python_inventory(src + name + ".run()")
            reject(src + "    def dead(self): pass\n" + name + ".run()")
    reject(cls + "    @staticmethod\n    def run(cls=None): cls().dead()\nC.run()")
    for setup, dec in (("cm=classmethod", "cm"), ("from builtins import classmethod as cm", "cm"), ("import builtins", "builtins.classmethod")):
        src = setup + "\n" + cls + f"    @{dec}\n    def run(cls=None): cls().dead()\nC.run()"
        python_inventory(src)
        reject(src.replace("classmethod", "staticmethod"))
    reject("def deco(f): return lambda: 0\n@deco\n" + dead + "dead()")
    python_inventory("def passthrough(f): return f\n@passthrough\ndef live(): return 1\nlive()")
    decorator = "class C:\n    def __call__(self, f): return f\n"
    python_inventory("def deco(f): return f\nclass A:\n    @deco\n    def f(self): self.g()\n    def g(self): pass\nA().f()")
    python_inventory(decorator + "class A:\n    @C()\n    def f(self): self.g()\n    def g(self): pass\nA().f()")
    reject(decorator + "@C()\n" + dead)
    python_inventory(decorator + "@C()\n" + dead + "dead()")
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
        for assignment in unpack: reject(reset("dead = 1", "C = reset\n" + assignment + "\nD()"))
        for call in ("reset()", "r = reset; r()", "r, = (reset,); r()"):
            for body in ("dead = 1", "if flag: dead = 1; return\ndead = 2", "try: return\nfinally: dead = 1"):
                reject(reset(body, call))
        for body in ("if flag: return\ndead = 1", "dead = 1; yield", "try: return\nfinally: pass", "try: work(); dead = 1\nfinally: return"):
            python_inventory(reset(body))
        python_inventory(reset("dead = 1", "r = reset\nif flag: r = other\nr()"))
    for code in ["match (0,):\n    case (0,*rest): dead=1", "if cond: flag=True\nelse: flag=False\nif cond: dead=1\nif not flag: dead=2",
                 "match 0:\n    case 0: dead = 1", "match -1:\n    case 1|-1: dead = 1", "match (1,2):\n    case (1,2): dead=1",
                 "if flag: dead = 1\nif not flag: dead = 2", "if not flag: dead = 1\nx = 0\nif flag: dead = 2",
                 "match 1:\n    case _ as dead if False: pass", "match 1:\n    case dead if False: pass",
                 "[i for i in (1,) if True if (dead := i)]", "[i for i in [1] if i if (dead := i)]",
                 "try: dead = 1 + 1; raise ValueError\nexcept ValueError: pass",
                 "[i for i in (1,) if (dead := i)]", "match 1:\n    case dead if False: pass\n    case _: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "for i in (1,):\n    try: continue\n    finally: dead = 1",
                 "try:\n    dead = 1\n    raise ValueError\nexcept: pass"]:
        reject(dead + code + "\n_ = dead")
    for code in ["match (0,):\n    case (1,*rest): dead=1", "if flag: dead = 1\nflag = other\nif not flag: dead = 2", "match 1:\n    case 0: dead = 1",
                 "[i for i in () if (dead := i)]", "[i for i in xs if (dead := i)]",
                 "match 1:\n    case [dead] if False: pass\n    case _: pass", "try: work(); dead = 1\nexcept: pass"]:
        python_inventory(dead + code + "\n_ = dead")
    for body in [
        "[(dead := i) for i in (1,)]\ndead()", "with cm as dead: pass\ndead()", "dead = 1; dead", "dead, x = pair; dead",
        "dead: int = 1; dead", "del dead; dead", "def dead(): return 1\ndead()", "class dead: pass\ndead()", "import dead\ndead",
        "from math import prod as dead\ndead", "(dead := 1); dead", "with cm as dead: dead", "for dead in [1]: pass\ndead",
        "while True:\n    dead = 1\n    break\ndead", "def inner(x): return dead()\ninner(dead := 1)", "for dead in xs: dead",
        "while flag:\n    dead = 1\n    print(dead)", "if flag: dead = 1\nelse: dead = 2\ndead",
        "try: dead = 1\nexcept: dead = 2\ndead", "try: work()\nfinally: dead = 1\ndead",
        "try: work()\nexcept Exception as dead: print(dead)", "match x:\n    case 0: dead = 1\n    case _: dead = 2\ndead",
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
        dead + "[(dead := i) for i in xs]\ndead()", "def a(): return b()\ndef b(): return 1\na()",
        "def a(): return b()\ndef b(): return a()\na()",
        "def outer():\n    def a(): return b()\n    def b(): return 1\n    a()\nouter()",
        "class C:\n    def f(): return g()\ndef g(): pass\nC.f()", "class C:\n    def f(): pass\n    f()\n    f = 1",
        "class C:\n    def f(self): pass\nif flag: C.f = 1\n_ = C.f", "class C:\n    def f(self): pass\nC.f += 1",
        "class C1:\n    def f(self): pass\nclass C2:\n    def f(self): pass\nD = C1 if flag else C2\nD.f = 1\n_ = C1.f; _ = C2.f",
        dead + "class C:\n    dead = dead()", dead + "for x in xs:\n    if x: break\nelse: dead = 1\ndead()",
        dead + "def inner(x): return dead()\ninner(dead())", dead + "x = dead(); dead = 2; print(x, dead)", dead + "dead = dead()",
        dead + "def inner(): return dead()\ninner()\nfrom math import prod as dead",
        dead + "def inner(): return dead()\ninner()\ndef dead(): pass\ninner()", dead + "if flag: dead = 2\ndead()",
        dead + "while flag: dead = 2\ndead()", dead + "try: dead = work()\nexcept: pass\ndead()",
        dead + "for dead in xs: pass\ndead()", dead + "match x:\n    case 0: dead = 1\ndead()", dead + "with dead() as dead: pass",
        dead + "if flag:\n    def dead(): pass\ndead()", dead + "(dead := dead())",
        "import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())",
        "def helper(): return 1\nasync def f(): return helper()\nf()",
        "def helper(): return 1\nasync def f(x=helper): return x\nf()", "def helper(): return 1\ng = lambda x=helper: x\ng()",
        "def deco(fn): return fn\n@deco\ndef f(): return 0\nf()", dead + "def f(*, dead=dead()): return dead\nf()",
        dead + "async def f(*, dead=dead()): return dead\nf()", dead + "def f(dead=dead()): return dead\nf()",
        dead + "def f(*dead: dead): return dead\nf()", dead + "def f(**dead: dead): return dead\nf()",
        dead + "def f():\n    def g(): return dead()\n    return g()\nf()", dead + "def f(dead: dead): return dead\nf(0)",
        dead + "def f() -> dead: return 0\nf()", dead + "f = lambda dead=dead(): dead\nf()", dead + "[dead for dead in (dead(),)]",
        dead + "def f():\n    global dead\n    return dead()\nf()",
        "def f():\n    def g(): return 1\n    def h():\n        nonlocal g\n        return g()\n    return h()\nf()",
        dead + "type A[T: dead] = list[T]", dead + "type A[T = dead] = list[T]", dead + "type A = dead",
    ]:
        python_inventory(source)

def controls(files, data, raw):
    cases = []
    python_controls(cases)
    for name in raw:
        cases.append((verify_digests, {**raw, name: raw[name] + b" "}, "SHA-256 " + name))
    for name in data:
        cases.append((provenance, {**data, name: data[name] + b" "}, "Stage 1 hash"))
    a, b, pre = "Track104A.lean", "Track104B.lean", "namespace "+PRE+"\n"
    imports = "public import RhoFloor.Frontier.Track104"
    fixture = {AUDIT: files[AUDIT], MASTER: imports+"A\n"+imports+"B\n"+pre+
               "theorem "+CAP+" : (type_of% @ok) ∧ (type_of% @ok2) := ⟨@ok, @ok2⟩\nend "+PRE,
               a: pre+"theorem ok : True := trivial\n", b: pre+"theorem ok2 : True := trivial\n"}
    inventory(fixture)
    def lean_case(files):
        check_defs(*parse(files))
    def mutation(extra, why="unused declarations ['dead']"):
        cases.append((lean_case, {a: fixture[a]+extra}, why))
    for word in FORBIDDEN:
        mutation("-- "+word.upper(), "banned")
    mutation(" "+URI, "URL")
    mutation("\n"*1500, "LOC")
    for literal in r"""'c' '"' '\'' '\\' '\x22' '\u0022' '\U00000022'""".split():
        check(clean(literal) == " "*len(literal), "char")
        mutation("example : Char := "+literal+"\nprivate opaque dead : Nat := 3")
    for kind in ("def","opaque","private opaque","private def","@[inline] public\nnoncomputable def","private abbrev"):
        mutation(kind+" «dead» : Nat := dead")
    decl = "private def dead := 0\n"
    for binder in ("let", "have"):
        for kind in ("def", "opaque"):
            header = f"private {kind} dead : Nat := 42\nprivate theorem checkIt :\n    "
            mutation(header + f"(if let some dead := some 1 then {binder} a := dead; a else 0) = 1 := rfl")
            mutation(header + f"(if let some dead := some 1 then {binder} a := 1; dead else 0) = 1 := rfl")
        live = ("private def dead : Nat := 1\nprivate theorem checkIt (b : Bool) :\n    "
                f"(if b then {binder} dead := 1; dead else dead) = 1 := by\n  cases b <;> rfl")
        lean_case({a: pre + live + "\nend " + PRE})
    method = "structure Box where\n  field : Nat\ndef Box.dead (x : Box) := x.field\n"
    terms = ["if let .some dead := some 1 then if p then 0 else dead else 0",
             "if let .some dead := some 1 then if p then if q then dead else 0 else 0 else 0",
             "if let .some dead := some 1\nthen\n dead\nelse 0",
             "if p then if let .some dead := some 1 then dead else 0 else 0"]
    for spaces in ("", "    ", "        "):
        for binder, sep in (("∃!", ","), ("∃", ","), ("∀", ","), ("fun", " =>"), ("fun", " ↦")):
            for op in ("=", "+", "∧", "∨", "≤", "→", "||", "&&", "≠"):
                terms.append(f"{binder}\n{spaces}dead{sep}\n{spaces}0 {op}\n{spaces}dead")
    for term in terms:
        mutation(decl+"private theorem checkIt :=\n    "+term)
        shadow = term.replace("dead", "v", 1).replace("dead", "v.dead")
        mutation(method+"private theorem checkIt (v : Box) :=\n    "+shadow, "unused declarations ['Box.dead']")
    for op in ("+", "=", "∧", "→", "||"):
        mutation(decl+"private theorem localTerm := if let some dead := q then (let t := dead; t) "+op+" dead else 0")
    for live in ("(fun dead => dead) dead", "let dead := dead; dead", "if let .some dead := q then dead else dead",
                 "by\n  have h := by\n    intro dead\n    exact dead\n  exact dead"):
        inventory({**fixture, a: fixture[a]+decl+"private theorem ok3 := "+live})
    inventory({**fixture, a: fixture[a]+method+"private theorem ok3 (v : Box) := ((fun v => v.dead) p,v.dead)"})
    for marker in AUDIT_MARKERS:
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT].replace(marker,"missing")},"audit missing"))
    for injected in ("#eval 7", "private theorem hidden : True := trivial"):
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT].replace("run_cmd do",injected+"\nrun_cmd do")},"audit final command"))
    for suffix in ("private def tail := 1", "private opaque tail : Nat := 1", "#eval 1"):
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT]+"\n"+suffix},"audit final command"))
    for old, new in (("@ok,","@ok2,"), ("@ok)", "@ok2)"), ("@ok,","(by exact @ok),")):
        cases.append((inventory,{**fixture,MASTER:fixture[MASTER].replace(old,new)},"public proof coverage"))
    for i, (test, arg, expected) in enumerate(cases):
        try:
            test(arg)
        except ValueError as err:
            check(str(err).startswith(expected), f"control {i}: {expected} vs {err}")
        else:
            raise AssertionError(f"control {i} survived: {str(arg if test == python_inventory else arg[a])[:350]}")
    return len(cases)

def contractions():
    for table in product((-1, 0, 1), repeat=8):
        for i, take in product(range(8), range(2)):
            result = 1
            for b in (0, 1):
                z = take * int(i % 2 == b)
                result *= sum(int(w == z)*(table[i//2*2+b] if w else 1) for w in (0, 1))
            check(result == (table[i] if take else 1), "controlled ternary trace")
    for size in range(1, 17):
        check(2**size * 7**(8*(size+1)) < 8**(8*(size+1)), "advice union")
    # Affine zero sets on two bits, with an unrestricted filter to exercise multiplicity.
    masks = (15, 1, 2, 4, 8)
    for scalar in (int, complex, lambda x: int(x) % 2):
        lift = []
        for subset in range(16):
            counts = [scalar((subset & f).bit_count()) for f in masks]
            lift.append(scalar(1-prod(1-c for c in counts)))
        for table in range(65536):
            rows = [(table >> j) & 15 for j in (0, 4, 8, 12)]
            missed = sum((lift[row] == 0) << i for i, row in enumerate(rows))
            check(1-lift[missed] == int(all(rows)), "alternation")
    print("PASS 6561 signed tables, 65536 alternating predicates in Z, F2 and C")

def local_obstruction():
    image = {(a^b, b^c, a*d, c*e) for a,b,c,d,e in product(range(2), repeat=5)}
    for js in combinations(range(4), 3):
        check(len({tuple(x[i] for i in js) for x in image}) == 8, "coordinate triple")
    check({(a^b,c,d) for a,b,c,d in image} == set(product(range(2),repeat=3))-{(1,1,1)}, "missing atom")
    for r in (32, 64, 256, 2048):
        D, H, rho = 5*r//16, 168*r, r//32
        check(D-1-2*rho == r//4-1 and 512*2*rho + 257*(r-2*rho) < 2*H, "spare interpolation")
        for e in range(1, rho+1):
            check(e+(65536*rho-e)//65536 <= 2*rho-1, "extra changes")
    print("PASS coordinate triples and rank-three obstruction, two corruption budgets")

def field(q, modulus):
    def multiply(x, y):
        value = 0
        while y:
            if y & 1: value ^= x
            x <<= 1
            if x >= q: x ^= modulus
            y >>= 1
        return value
    check(all(len({multiply(a,b) for b in range(q)}) == q for a in range(1,q)), "field")
    def evaluate(coeff, x):
        out = 0
        for c in reversed(coeff): out = multiply(out,x) ^ c
        return out
    def interpolate(rows, size):
        poly, basis = [0]*size, [1]
        for x,y in rows:
            value = evaluate(basis,x)
            scale = next(t for t in range(q) if multiply(value,t) == y ^ evaluate(poly,x))
            for j,v in enumerate(basis): poly[j] ^= multiply(scale,v)
            basis = [a ^ multiply(b,x) for a,b in zip([0]+basis,basis+[0])]
        return poly
    return evaluate, interpolate

def compiled():
    # Four monic selector blocks, four masks per block, twelve payload coefficients.
    sel, _ = field(4,7)
    pay, interpolate = field(16,19)
    gates = []
    def gate(x, y, mul=False, flip=0):
        gates.append((x,y,mul,flip))
        return 51+len(gates)
    def linear(rows, offset, count, bits, evaluate, degree):
        words = []
        for x in range(rows):
            vectors = [evaluate([0]*(i//bits)+[1 << (i%bits)],x) for i in range(count)]
            bias = evaluate([0]*degree+[1],x) if degree else 0
            word = []
            for b in range(bits):
                i, *rest = [offset+j for j,v in enumerate(vectors) if (v >> b)&1]
                z = gate(i,i,True,(bias >> b)&1)
                for j in rest: z = gate(z,j)
                word.append(z)
            words.append(word)
        return words
    cs = linear(4,0,4,2,sel,2)
    vs = linear(16,4,48,4,pay,0)
    outputs, first_product = [], 52+len(gates)
    for x in range(16):
        for w in vs[x]:
            z = gate(w,w,True)
            for b,c in enumerate(cs[x//4]):
                if (x >> b)&1: z = gate(z,gate(c,w,True))
            outputs.append(z)
    def trace(seed, errors, muted=False):
        wires = [(v >> j)&1 for i,v in enumerate(seed) for j in range(2 if i < 2 else 4)]
        for (a,b,m,f),e in zip(gates,errors,strict=True):
            val = wires[a]&wires[b] if m else wires[a]^wires[b]
            wires.append((0 if muted and m and len(wires) >= first_product else val) ^ e ^ f)
        return wires
    def read(wires, indices):
        return sum(wires[i] << j for j,i in enumerate(indices))
    # The precomputed linear forms start with a repeated-input product (a copy).
    # Mute only the payload product layer when computing the post-product offset.
    for u,v in product(range(4),repeat=2):
        c = [sel([u,v,1],i) for i in range(4)]
        check(8+2*c.count(0) <= 12, "zero syndrome distance")
    for trial, (shift, required) in enumerate(product(product(range(4), repeat=4),range(4))):
        errors = [(trial*113+j*7).bit_count()&1 for j in range(len(gates))]
        zero = [0]*14
        wires = trace(zero,errors)
        for i,word in enumerate(cs):
            diff = read(wires,word) ^ sel([0,0,1],i) ^ shift[i]
            for j,w in enumerate(word): errors[w-52] ^= (diff >> j)&1
        wires = trace(zero,errors)
        tau = read(trace(zero,errors,True),outputs)
        offsets = [read(wires,word) for word in vs]
        masks = []
        for slope in range(4):
            const = sel([0,slope,1],required) ^ shift[required]
            c = [sel([const,slope,1],i) ^ shift[i] for i in range(4)]
            active = [x for x in range(16) if ((x%4)&c[x//4]).bit_count()%2 == 0]
            masks.append((len(active),active,const,slope,c))
        check(sum(row[0] for row in masks) == 46, "marginals")
        size,active,u,v,c = min(masks)
        check(size <= 12 and c[required] == 0, "selector")
        goal = [((trial+j)%15+1 if j//4 == required else 0) for j in range(16)]
        poly = interpolate([(x,goal[x]^offsets[x]) for x in active],12)
        a = trace([u,v]+poly,errors)
        check([read(a,word) for word in cs] == c, "shared wires")
        check(read(a,outputs)^tau == sum(y << (4*i) for i,y in enumerate(goal)), "translation")
        check(all(a[52+j] ^ f ^ (a[x]&a[y] if m else a[x]^a[y]) == errors[j]
                  for j,(x,y,m,f) in enumerate(gates)), "check replay")
    print(f"PASS GF(4)/GF(16) 1024 shifted fibers, {len(gates)} checks, 12 saved bits")

def main():
    check(os.sched_getaffinity(0) == {1} and sys.dont_write_bytecode and "error" in sys.warnoptions, "CPU 1, -W error -B")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track104*.lean"), *HERE.glob("*.lean"), *HERE.glob("*.md")]}
    verify_digests(raw)
    files = {n: src.decode() for n,src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500 and URI not in text, "hygiene "+path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (23, 172, 87), "inventory counts")
    print(f"PASS CPU 1, {len(data)} frozen inputs, {len(raw)} sealed files")
    print(f"PASS {n} direct components, {d} non-entry definitions and Python function reachability")
    print(f"PASS {controls(files, data, raw)} negative controls and live counterparts")
    contractions()
    local_obstruction()
    compiled()

if __name__ == "__main__":
    main()
