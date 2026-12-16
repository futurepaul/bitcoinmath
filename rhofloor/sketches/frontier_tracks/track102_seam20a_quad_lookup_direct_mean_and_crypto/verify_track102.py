#!/usr/bin/env python3
"""Independent Track 102 checks. Scanner and mutation suite adapted from Tracks 92, 96, 97 and 101.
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
from itertools import combinations, product
from random import Random
from pathlib import Path
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_20a_asymmetric_pcp_and_nonaffine_3n"
HASHES = {
    "SEAM_REPORT.md": "50023735bdf56fb3e88d2ebe8769288ae0d30e1e1c50368caa745900997612ae",
    "probe_seam20a.py": "55775462df4e1875b2f6ff44583c71baee1b46cac3df4efa947c5a73036ffc63",
}
DIGESTS = {
    "Track102.lean": "8d563638e09bf4c30419c94fa792093afdfdf37a39021c4ec6cfda389643075d",
    "Track102Adaptive.lean": "6a9701bf743a2915a1acdc292389ea2f9e4a3d59c52db25c5ea5269339ac9dc5",
    "Track102Assembly.lean": "a93645f4f750bba53290c9037fbe00000c82fa7456a2894109fa63bf7e98c188",
    "Track102Bank.lean": "8baa3fa3a9b6e58e39dc431951142efc29bed7001a226e389a5abc9299411e59",
    "Track102Bridge.lean": "f2beae5ea89aeaf5195ba7e8ed87b519b4ac0fd2579efe70a807e777a47dd1e0",
    "Track102Capacity.lean": "b146ec9dbbcbff1999b72a29af7a431f7770042dd992edd436893baecd11c765",
    "Track102Charts.lean": "88ceb881e9d4d6331c312650f8c6104e595664d1b2ebac54cc1e19d4a2d479df",
    "Track102Circuit.lean": "b3d123c38c0f60aa2f3629c73ffbaaf8d9da4b2ba09963c8372212b3de80007c",
    "Track102Contract.lean": "2b9e36e3f4884c6c02a16ede02af965f5def6e5cb75db6dc71ac51642610f3c1",
    "Track102Crypto.lean": "deedd9fa4b5cbe535d94f1e6e044d8eab6676b949be2ee81766b30e0036a906e",
    "Track102Degree.lean": "eed83b481c5959905ba6d011ce46e378b3caac46d06dc3af7808c069e9738a51",
    "Track102Errors.lean": "95999dde491e37bbba221425e918c7f7c089c28199a1be1c9463ee4e55b744bf",
    "Track102Examples.lean": "6615497442f8815eeefa8dd5d3dc422b50d1af92abc84a06ea4be3dbd65f6309",
    "Track102Extractor.lean": "a41836d85da4fbefe7e5d2a7e08442640516b4c2e4c35a1a79c0b058aa33684f",
    "Track102Five.lean": "395574e65db65c096d4763c51bbad1c80b663a1d0d63a24ac18b9039db333348",
    "Track102Fourier.lean": "c0cf43e4a0f9a41737cb877298c7447fa38bb0b1c3ded9be6168853430a2ca84",
    "Track102Growth.lean": "1ecb716e32bbbaad5e00d767158ae34532ecc4042f04c020c51d7c994cdfda2e",
    "Track102Means.lean": "bc65ca517fed240d9fc8f385c2bf93e56f2b7f898df7d0136c591295a6effd9a",
    "Track102Power.lean": "cd0ef9b9e763a56ac9c9c60312a07ea72b73474adadecbd3137720f20057f9c2",
    "Track102Price.lean": "d4f47eff85ba4babbeea697f70469030caa574ffde9811e71ff9329b6ab42bc5",
    "Track102Products.lean": "99ea3fe5159f361d265ad61aed29e492e35f4f7ddd764a27b02361e3c966a6a3",
    "Track102Readout.lean": "a5a3d9bb8eaa5680fdc95d70c8567143fa1bd9125da882902909237afc0b3784",
    "Track102Sampling.lean": "354407d13d6574ac09241fd6ebc8ab0404847c9bbdfe3ee65789357dcade4947",
    "Track102Shortcuts.lean": "88a8c5b1ceb878012df704b268757d7cfe6ab64bb1988fba5a97b4cf1690cac7",
    "Track102Walsh.lean": "954a2051fa9816a8f1a1801027e590de4de89f20dd80d27fbdd18a75ed3c2c56",
    "Track102Wedge.lean": "bb274a22f460b952403119aed21fc420267ba6cc8d5b44ade77b4e4d7113f61b",
    "Track102Xor.lean": "6118a8466105369b3dab0082b1824d198b66360017f2db3955acba907e50a6d9",
    "Audit.lean": "20e47f29f0a4ac88c39ac54c5fae2bddae2b6e8e54cbf4f1475bd64672e9d77c",
    "BRIEF.md": "867bfafb0e1d72afc97f9e71e9d731122ca9125c995e5a0e23ed1e45fe9e7bd8",
    "PROOF_DRAFT.md": "495c70635a974a4c71b89086f6e86b59c412de56fe310ba265c4178e5e621ef8",
    "TRACK102_LEAN_STATUS.md": "ea14d0a5c7526065b87667d1e3c33252c1ec81c9955a1bc8806d2985b2fe9a0a",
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
MASTER, AUDIT = "Track102.lean", "Audit.lean"
PRE, CAP = "RhoFloor.Track102", "track102_master_capstone"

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
            if not depth:
                return i
            depth -= 1
        elif not depth:
            if head:
                if c in (":", ":=", "←", "|", "where"):
                    return i
                continue
            if (term or arm) and c in ("if", "then", "else"):
                if not nested and c != "if":
                    return i
                nested += (c == "if") - (c == "else")
            # A whole success arm runs up to its matching else regardless of layout.
            # Local declarations inside it still respect their own indentation.
            if nested or (arm and not strict_less):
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track102\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track102."):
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
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 432", "roots.size == 432", "unless seen.contains n",
                   "afterMain.pos == pos", "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track102\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track102\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and "Parser.parseCommand input" in audit and "input.atEnd state.pos" in audit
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
    # Propagate each transfer through intervening finally blocks.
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
            if isinstance(x, ast.Slice):
                parts = [None if e is None else constant(e) for e in (x.lower, x.upper, x.step)]
                return absent if absent in parts else slice(*parts)
            if isinstance(x, ast.Subscript):
                seq, index = constant(x.value), constant(x.slice)
                return absent if absent in (seq, index) else seq[index]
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
                items = []
                for e in ast.iter_child_nodes(x):
                    if isinstance(e, ast.Starred):
                        seq = constant(e.value)
                        if seq is absent:
                            return absent
                        items.extend(seq)
                    elif isinstance(e, ast.expr):
                        items.append(constant(e))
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
        except (ArithmeticError, ValueError, TypeError, LookupError, OverflowError):
            pass
        return absent

    def literal_items(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(not isinstance(e, ast.Starred) for e in expr.elts)

    @lru_cache(None)
    def truth(expr):
        value = constant(expr)
        if value is not absent:
            return bool(value)
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            return None if (t := truth(expr.operand)) is None else not t
        if isinstance(expr, ast.BoolOp):
            stop = isinstance(expr.op, ast.Or)
            ts = [truth(item) for item in expr.values]
            return stop if stop in ts else None if None in ts else not stop
        if isinstance(expr, ast.IfExp):
            if (t := truth(expr.test)) is not None:
                return truth(expr.body if t else expr.orelse)
            a, b = truth(expr.body), truth(expr.orelse)
            return a if a == b else None
        return True if literal_items(expr) else None

    def shape(expr, values):
        # Use resolved values even for subscripts. Unknown alternatives stay possible.
        tests = set()
        for v in values:
            if isinstance(v, (*functions, ast.Lambda, ast.ClassDef)) or isinstance(v, tuple) and v[0] == "bound":
                tests.add(True)
            elif isinstance(v, range):
                tests.add(bool(v))
            elif isinstance(v, tuple) and v[0] == "seq":
                tests.add(bool(v[1]))
            else:
                return truth(expr)
        return tests.pop() if len(tests) == 1 else truth(expr)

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

    orders, descriptors = {}, {}

    def linearize(cls, bases):
        # C3: take the first head that occurs in no remaining tail.
        chains = [list(orders.get(b, (b,))) for b in bases] + [list(bases)]
        result = [cls]
        while any(chains):
            head = next((p[0] for p in chains if p and all(p[0] not in q[1:] for q in chains)), None)
            check(head is not None, "inconsistent MRO")
            result.append(head)
            for p in chains:
                if p and p[0] == head:
                    p.pop(0)
        return tuple(result)

    def attribute(owner, name, state):
        parent = isinstance(owner, tuple) and owner[0] == "super"
        receiver = owner[2] if parent else owner
        instance = isinstance(receiver, tuple) and receiver[0] == "inst"
        cls = receiver[1] if instance else receiver
        if not isinstance(cls, ast.ClassDef):
            return unknown
        order = orders.get(cls, (cls,))
        if parent:
            order = order[order.index(owner[1])+1:] if owner[1] in order else ()
        values = next((state[base, name] for base in order if (base, name) in state), unknown)
        methods = set()
        for fn in values:
            desc = descriptors.get(fn)
            if desc == "classmethod":
                methods.add(("bound", fn, cls))
            elif instance and isinstance(fn, functions) and not desc and (not fn.decorator_list or fn in transparent):
                methods.add(("bound", fn, receiver))
            else:
                methods.add(fn)
        methods = frozenset(methods)
        if parent or not instance:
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
            if isinstance(v, range) and isinstance(i, slice) and i.step != 0:
                result.add(v[i])
            elif isinstance(v, tuple) and v[0] == "seq" and isinstance(i, slice):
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

        def store(target, values=unknown, dest=state):
            if isinstance(target, ast.Name):
                dest[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, (ast.Tuple, ast.List)):
                offset = 0
                for i, child in enumerate(target.elts):
                    if isinstance(child, ast.Starred):
                        offset = len(target.elts)
                        store(child.value, element(values, slice(i, i+1-offset or None)), dest)
                    else:
                        store(child, element(values, i-offset), dest)
            elif isinstance(target, ast.Attribute):
                owners = step(target.value, dest)
                for obj in owners:
                    if isinstance(obj, ast.ClassDef) or isinstance(obj, tuple) and obj[0] == "inst":
                        key = obj, target.attr
                        dest[key] = values if len(owners) == 1 else dest.get(key, unknown) | values
            else:
                step(target, dest)

        def bind_items(target, values, path):
            # Unpack each possible element before joining the loop states.
            items = set()
            for v in values:
                if isinstance(v, tuple) and v[0] == "seq":
                    items.update(v[1])
                elif not isinstance(v, range) or v:
                    items.add(unknown)
            if len(items) <= 1:
                store(target, next(iter(items), unknown), path)
                return
            branches = []
            for item in items:
                branch = path.copy()
                store(target, item, branch)
                branches.append(branch)
            path.update(join(*branches))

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
            # Expand starred subexpressions in order, including computed sequences.
            paths = [()]
            for item in node.elts:
                if isinstance(item, ast.Starred):
                    values = step(item.value, state, alias)
                    tails = [t for v in values for t in ([v[1]] if isinstance(v, tuple) and v[0] == "seq" else [(), (unknown,)])]
                else:
                    tails = [(step(item, state, alias),)]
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
        elif isinstance(node, ast.Subscript):
            seq = step(node.value, state, True)
            step(node.slice, state)
            return read(element(seq, constant(node.slice)))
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
            if (isinstance(node.func, ast.Name) and node.func.id == "range" and resolve(stack, "range") is None
                    and not node.keywords and 1 <= len(node.args) <= 3):
                bounds = [constant(x) for x in node.args]
                if all(isinstance(x, int) for x in bounds) and (len(bounds) < 3 or bounds[2]):
                    return frozenset([range(*bounds)])  # retain exact shape without materializing integers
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
                bases = [v for b in node.bases for v in header[b] if isinstance(v, ast.ClassDef)]
                orders[node] = linearize(node, bases)
                block(node.body, state)
            decorated = frozenset([node])
            for dec in reversed(node.decorator_list):
                if isinstance(dec, ast.Name) and dec.id in ("classmethod", "staticmethod"):
                    descriptors[node] = dec.id
                    transparent.add(node)
                elif any(isinstance(v, tuple) and v[0] == "inst" for v in header[dec]):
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
            test, paths, values = shape(node.test, step(node.test, state)), [], set()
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
                if (test := shape(item, value)) in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    # Only the stopping alternatives can be the result of an intermediate operand.
                    values.update(v for v in value if item is node.values[-1] or shape(item, [v]) in (None, stop))
                if test is stop:
                    break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Iterate to a fixed point. A break bypasses else, a continue feeds
            # the next iteration, and a possibly empty iterable permits zero trips.
            loop = isinstance(node, ast.While)
            expr = node.test if loop else node.iter
            values = step(expr, state)
            items = shape(expr, values)
            if items is False:
                return unknown if block(node.orelse, state) else None
            nonempty = not loop and items is True
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop:
                    bind_items(node.target, values, path)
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
                values = step(gen.iter, path)
                items = shape(gen.iter, values)
                if items is False:
                    return merge(path, *skips)
                if isinstance(node, ast.GeneratorExp) or items is not True:
                    skips.append(path.copy())
                bind_items(gen.target, values, path)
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

def controls(files, data, raw):
    dead = "def dead(): return 0\n"
    cls = "class C:\n    def dead(self): pass\n"
    cases = []
    for name in raw:
        cases.append((verify_digests, {**raw, name: raw[name] + b" "}, "SHA-256 " + name))
    for name in data:
        cases.append((provenance, {**data, name: data[name] + b" "}, "Stage 1 hash"))
    def reject(text):
        cases.append((python_inventory, text, "unused Python function ['dead']"))
    for test in ["not (False or True)", "flag and False", "0 if x else []", "not (1 if x else 2)",
                 "[1,0][-1]", "not [0,1][1:]", "(1,2)[1:1]", "not (True or unknown)", "1 > 2", "2-2",
                 "not (False or flag or True)", "not ((0,) + ())", "not (*[1],)", "not [1,2][::-1]"]:
        reject(dead + f"if {test}: dead()")
        python_inventory(dead + f"if {test}: pass\nelse: dead()")
    for code in ("(False and True) or (False and dead())", "False if ([0,1][-1]) else dead()",
                 "True or dead()", "False and dead()", "while False: dead()", "dead() if False else 1",
                 "for x in [1][1:]: dead()", "[dead() for _ in ()]", "[dead() for _ in (1,) if False]"):
        reject(dead + code)
    for args in ("1-1", "2, 2", "-1, +2, -1", "(3*4)//2 % 3"):
        reject(dead + f"for item in range({args}): dead()")
        python_inventory(dead + f"for dead in range({args}): pass\n_ = dead")
    for args in ("1", "0, 1", "+3, -2, -1", "1+2*3//2%2"):
        reject(dead + f"for dead in range({args}): pass\n_ = dead")
        python_inventory(dead + f"for item in range({args}): dead()")
    python_inventory(dead + "def range(n): return [1]\nfor item in range(0): dead()")
    reject(dead + "def range(n): return []\nfor item in range(1): dead()")
    for jump in ("continue", "break", "raise ValueError", "return"):
        reject(dead + f"def run():\n    while True:\n        try: {jump}\n        finally: pass\n        dead()\nrun()")
    for code in ("match x:\n    case _ as dead if False: pass", "match x:\n    case dead if False: pass",
                 "[i for i in (1,) if True if (dead := i)]", "[i for i in [1] if i if (dead := i)]",
                 "try: dead = 1+1; raise ValueError\nexcept ValueError: pass",
                 "try:\n    dead = (1,)[-1]\n    raise ValueError\nexcept: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "if flag: dead=2\nelse: dead=1",
                 "del dead", "dead, *_ = [1]", "from math import sin as dead", "def f(dead): return dead\nf(2); dead=1"):
        reject(dead + code + "\n_ = dead")
    for code in ("if flag: dead=1", "try: dead = f()\nexcept: pass", "for i in xs: dead=1", "for i in [*xs]: dead=1",
                 "[i for i in () if (dead := i)]", "[i for i in (1,) if False if (dead := i)]",
                 "match 1:\n    case [dead] if False: pass"):
        python_inventory(dead + code + "\n_ = dead")
    for seq in ("(C,)+()", "()+(C,)", "(C,)*1", "2*(C,)", "[] or [C]", "(C,) or ()", "(1,) and (C,)",
                "((C,) if flag else ()) or (C,)", "(((C,) if flag else ()) and ()) or (C,)",
                "(*(C,),)", "[*([]+[C])]", "(0,C)[-1:]", "(C,0)[:-1]", "(0,C)[::-1][:1]", "((C,) or ()) + ()"):
        reject(dead + f"for dead in {seq.replace('C','1')}: pass\n_ = dead")
        for assignment in (f"D, *_ = {seq}", f"D = ({seq})[-1]", f"S = {seq}\nD, *_ = S or ()"):
            reject(cls + assignment + "\nD.dead = 1\n_ = C.dead")
            python_inventory(cls + assignment + "\nD().dead()")
            for kw in ("global", "nonlocal"):
                code = dead + f"def reset():\n    {kw} dead\n    dead = 1\nC = reset\n" + assignment + "\nD()\n_ = dead"
                reject(code if kw == "global" else "def outer():\n" + indent(code, "    ") + "\nouter()")
    for call in ("fn = [reset][-1] or (lambda: 0)\nfn()", "for fn, in [(reset,)]: fn()",
                 "for [_, (*fs, _)] in [(0, (reset, 1))]: fs[0]()"):
        for kw in ("global", "nonlocal"):
            code = dead + f"def reset():\n    {kw} dead\n    dead = 1\n{call}\n_ = dead"
            reject(code if kw == "global" else "def outer():\n" + indent(code, "    ") + "\nouter()")
    reject(dead + "class C: pass\n(C,)[0] or dead()")
    python_inventory(cls + "for C_, in [(C,)]: C_().dead()")
    python_inventory(cls + "D = (C,)[0] or None\nD().dead()")
    for call in ("super()", "super(D, self)"):
        python_inventory(cls + f"class D(C):\n    def f(self): {call}.dead()\nD().f()")
        reject(cls + "class B(C):\n    def dead(self): pass\n" +
               f"class D(B):\n    def f(self): {call}.dead()\nD().f()")
    diamond = "class A:\n    def dead(self): pass\nclass B(A): pass\nclass C(A):\n    def dead(self): pass\n"
    reject(diamond + "class D(B,C): pass\nD().dead()")
    python_inventory(diamond + "class D(B,C): pass\nD().dead()\nA().dead()")
    for dec, sig, recv in (("classmethod","cls","cls"), ("staticmethod","","C")):
        code = cls + f"    @{dec}\n    def f({sig}): {recv}.dead\n"
        python_inventory(code + "C.f()")
        reject(code + "C.dead=0\nC().f()")
    decorator = "class Wrap:\n    def __call__(self,f): return f\n"
    reject(decorator + "@Wrap()\n" + dead)
    python_inventory(decorator + "@Wrap()\n" + dead + "dead()")
    method = decorator + cls + "    @Wrap()\n    def f(self): self.dead()\n"
    python_inventory(method+"C().f()")
    reject(method+"C.dead=0\nC().f()")
    for snippet in ("def run(x): x.dead()\nrun(C())", "def run(x=C()): x.dead()\nrun()",
                    "def g(x): return x\ng(C()).dead()", "obj=C(); fn=obj.dead; fn()"):
        python_inventory(cls + snippet)
        reject(cls + snippet.replace("C()", "other"))
    a, b = "Track102A.lean", "Track102B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track102"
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
    for live in ("(fun dead => dead) dead", "let dead := dead; dead", "if let .some dead := q then dead else dead",
                 "by\n  have h := by\n    intro dead\n    exact dead\n  exact dead"):
        inventory({**fixture, a: fixture[a]+decl+"private theorem ok3 := "+live})
    inventory({**fixture, a: fixture[a]+method+"private theorem ok3 (v : Box) := ((fun v => v.dead) p,v.dead)"})
    for marker in AUDIT_MARKERS:
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT].replace(marker,"missing")},"audit missing"))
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

def span(rows):
    values = [0]
    for row in rows:
        values.extend([x ^ row for x in values])
    return values

def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return list(pivots.values())

def columns(n):
    return [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]

def quadratic_basis(n):
    v = columns(n)
    return v + [a & b for a, b in combinations(v, 2)]

def shift(mask, n, v):
    return sum(((mask >> (x ^ v)) & 1) << x for x in range(1 << n))

def five_bits():
    a, b, c, d, t = columns(5)
    f = t ^ (d & (a & b ^ c))
    full = (1 << 32)-1
    polys = set(span([full]+quadratic_basis(5)))
    check(f not in polys and len(polys) == 65536, "degree")
    affine = {tuple(x*i ^ y*j ^ k for x,y in product(range(2), repeat=2)) for i,j,k in product(range(2), repeat=3)}
    for tab in product(range(2), repeat=4):
        if tab not in affine:
            check(1 in (tab.count(0),tab.count(1)), "singleton output class")
    for color in (f, full ^ f):
        vanished = {p for p in polys if not p & color}
        check(len(vanished) == 2 and all(not p & d for p in vanished), "one plus d")
        # In the singleton case, subtract both singleton coordinates.
        # Their common zero set must be exactly the chosen colour.
        check(all((full ^ (p | q)) != color for p,q in product(vanished, repeat=2)), "two-index refutation")
    check(all(shift(f, 5, i) != f for i in range(1,32)), "live inputs")
    check({((t >> i)&1, (d >> i)&1, ((a & b ^ c) >> i)&1) for i in range(32)}
          == set(product(range(2),repeat=3)), "three index image")
    print("PASS five live inputs, two products, 65536 quadratics, both colour ideals")

def collision_flats():
    words = sorted(span(quadratic_basis(4)))[1:]
    masks = {w: [65535 ^ w ^ shift(w,4,v) for v in range(1,16)] for w in words}
    for w, row in masks.items():
        for v, mask in enumerate(row,1):
            check(shift(mask,4,v) == mask, "invariance")
    totals, checked = Counter(), set()
    for a, b in combinations(words,2):
        if (a ^ b) <= b:
            continue
        cells = [x & y for x,y in zip(masks[a],masks[b])]
        totals[max(z.bit_count() for z in cells)] += 1
        checked.update(cells)
    for z in checked - {0}:
        points = [x for x in range(16) if z >> x & 1]
        check(len(points) >= 4 and len(points) == 1 << len(basis(x ^ points[0] for x in points)), "affine kernel")
    check(totals == {4:14336, 8:150640, 16:9275}, "collision dimensions")
    print("PASS all 174251 rank-two four-bit spans, sizes 4/8/16 in 14336/150640/9275 cases")

def adaptive():
    rng = Random(102039)
    count = 0
    for q, r in product((1,2), (2,3)):
        n = (q+1)*r
        v = 1 << (n-1)
        rows = quadratic_basis(n-1)
        for _ in range(48):
            masks = []
            for _ in range(q):
                z = 0
                for row in rows:
                    if rng.getrandbits(1):
                        z ^= row
                masks.append(z)
            labels = [sum(((z >> x)&1) << i for i,z in enumerate(masks)) for x in range(v)] * 2
            a = rng.randrange(v)
            U = [0]
            for j in range(r-1):
                polar = [x for x in range(v) if all(labels[a ^ u ^ x] == labels[a ^ x] for u in U)]
                C = []
                fixed = set(U)
                for x in polar:
                    if x not in fixed:
                        C.append(x)
                        fixed |= {u ^ x for u in fixed}
                check(fixed == set(polar) and len(C) >= 2*q+1, "polar complement")
                roots = [x for x in span(C) if labels[a ^ x] == labels[a]]
                check(0 in roots and len(roots) >= 2 and len(roots)%2 == 0, "even prefix weight")
                U += [x ^ roots[1] for x in U]
                check(len(U) == 2**(j+1), "growth")
            flat = U + [x ^ v for x in U]
            check(len(basis(flat)) == r and all(labels[a ^ x] == labels[a] for x in flat), "restored shift")
            count += 1
    print(f"PASS {count} adaptive cells at the exact threshold")

def spectra():
    for m in range(1,6):
        half = 1 << m
        points = range(half*half)
        zero = [x for x in points if not (x & (x >> m) & (half-1)).bit_count()%2]
        for a in points:
            value = sum((-1)**((a & x).bit_count()%2) for x in zero)
            check(abs(2*value - (len(points) if a == 0 else 0)) == half, "bent sign")
            if a:
                check(abs(value)*(half+1) == len(zero), "conditioned bias")
    total = 0
    for u,v,w in product(range(8), repeat=3):
        signs = {(-1)**sum(x ^ z == 7 for z in span((u,v,w))) for x in range(8)}
        check(signs == {1 - 2*(len(basis((u,v,w))) == 3)}, "third difference")
        total += signs.pop()
    check(total*32 == 11*512, "U3")
    for m in range(1,8):
        for a in range(1 << m):
            z = sum(1j**x.bit_count() * (-1)**(x & a).bit_count() for x in range(1 << m))
            check((z*z.conjugate()).real == 1 << m, "modular spectrum")
    print("PASS seven modular spectra, five bent spectra, conditioned biases and 512 cubic direction triples")

def products_and_chart():
    a = columns(6)
    pairs = [(0,1),(0,3),(2,4),(1,5),(0,5),(3,4),(1,2),(3,0)]
    outputs = []
    for l,r in pairs:
        x,y,z = [a[i] for i in range(6) if i not in (l,r)][:3]
        outputs.append(x ^ y ^ z ^ (a[l] & a[r]))
    check(len(basis([*a,2**64-1,*outputs])) == 14, "P5 rank")
    def chart(x):
        return x ^ (32 if x & 3 == 3 else 0) ^ (16 if x & 6 == 6 else 0)
    signs = [(-1)**(x & 10 == 10) for x in range(64)]
    rows = range(64)
    check(all(chart(chart(z)) == z for z in rows), "shear inverse")
    for v in rows:
        tau = [chart(chart(z)^v) for z in rows]
        check(all(chart(tau[z]) == chart(z)^v for z in rows), "translation")
        for mask in (1,3,7,15,31):
            for rhs in range(mask+1):
                direct = sum(signs[chart(y)] * signs[chart(y^v)] for y in rows if y & mask == rhs)
                pulled = sum(signs[z]*signs[tau[z]] for z in rows if chart(z) & mask == rhs)
                check(direct == pulled and sum(chart(z)&mask == rhs for z in rows)*(mask+1) == 64, "chart mean")
    print("PASS seven independent P5 pairs and 3968 conditioned shear means")

def main():
    check(os.sched_getaffinity(0) == {3} and sys.dont_write_bytecode and "error" in sys.warnoptions, "CPU 3, -W error -B")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track102*.lean"), *HERE.glob("*.lean"), *HERE.glob("*.md")]}
    verify_digests(raw)
    files = {n: src.decode() for n,src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500 and URI not in text, "hygiene "+path.name)
    python_inventory(Path(__file__).read_text())
    n,d = inventory(files)
    check((len(files), n, d) == (28,191,59), "inventory")
    print(f"PASS CPU 3, {len(data)} frozen inputs, {len(raw)} sealed files")
    print(f"PASS {n} direct components, {d} non-entry definitions and Python function reachability")
    print(f"PASS {controls(files, data, raw)} negative controls and live counterparts")
    five_bits()
    collision_flats()
    adaptive()
    spectra()
    products_and_chart()

if __name__ == "__main__":
    main()
