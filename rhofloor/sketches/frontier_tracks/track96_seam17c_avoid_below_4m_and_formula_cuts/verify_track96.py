#!/usr/bin/env python3
"""Track 96. Scope scanners adapted from Track 92, with additional binder tests.
No Lean, optimizer, imported probe, or subprocess is involved.
"""
import ast
import dis
from collections import Counter, namedtuple
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import os
from pathlib import Path
from textwrap import indent
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_17c_avoid_chasm"
HASHES = {
    "SEAM_REPORT.md": "40215c7cd89bc4f4f705da974f98b8a0f116b5a9630546626e92ad6b09bdbd00",
    "probe_seam17c.py": "af5cb85eb222eae04b50ba21364699eff58b91718a4154b02d6960af18d0ae26",
}
DIGESTS = {
    "Track96.lean": "d8b997c8e0d21153818603dab1bf6f113a6f2af0c8970c2ded220a6e007362a8",
    "Track96Adversary.lean": "81fc35e42af38af34653d8d5125cc2fb66c03b62395a824a777ad24e0c5c392d",
    "Track96Blocks.lean": "c6893e799885150ae716dac3125f868fb872c983984b416904fdf8fb53cc5002",
    "Track96Centroid.lean": "421d8de03271075ff036ca056ca081f10da87dec4c3bd6db53b4c74e08b72699",
    "Track96Chart.lean": "72adfe3615c9e2fd90207dcb924e079e886ce5567d51d324a592228bdf95aa25",
    "Track96Constants.lean": "0b98286cfad4911fb4f1b67021f76dedee04cd371a386303677cc286a215ac70",
    "Track96Elimination.lean": "8ee5be972f747664478d964e46f78048b3cf34b16e91855928d3157e40f3a403",
    "Track96Error.lean": "a9b31c0d420d48dedb9b4f23cac8a21b4483bf0d314b981523f163bb126b3f00",
    "Track96Fibers.lean": "e2e98338f48655403192c43fc204b5dff7856c6c0af0313418099bea523fa9c0",
    "Track96Floor.lean": "2f98aae93c6abad0752b142d5fa2a88fee7ca8618b38db4aa95075598efd361d",
    "Track96Fourier.lean": "a4a4f0f7eb8abdfa22d1abea4b12e216b88b2be0fc533ec44018087d6ac0ca78",
    "Track96Law.lean": "3549c53474b37229f094dc2e30cb47aa93383b24b0c2d56017ec178f0666aec9",
    "Track96Local.lean": "28b20bec2f376d1a4430773db5011978053ab87d6bd41d142a172a25021fcdf6",
    "Track96Matching.lean": "d903406ecb1cfb1cc193b55c70e94f427783b1df8fdf9bdcd79c49a8b2b2e58d",
    "Track96Minimum.lean": "dca2f848df3034e9f40cd3af759deda26f2f45292e4821ed160aef7325736119",
    "Track96Moments.lean": "8d1c392e9fe6c87f01d82ebe9cfdc52356ba371af633b812398d8ca8b8bfa6d3",
    "Track96Packing.lean": "32ceac9b160ba0c64cc89b24521006a9a8f9a4cb442b3e4fc2ff12ce730190eb",
    "Track96Pads.lean": "5fe3a328194fef28aa47316c784bb6769a4e9d95ea0c484f5213baf478e90747",
    "Track96Pass.lean": "9bd7fae2fa048ab584feadb7578e368efd5b4599124a8607852bc6c90d3aa6e0",
    "Track96Pivots.lean": "681ff3593631a0c225802d982e53f3841bd66f07fd501239328d87447bb9d214",
    "Track96Prices.lean": "d1d3f7c620431a6dda6abc80b52ff92d0503619fee4935069e421277c6c8f561",
    "Track96Rectangle.lean": "10d368ee8ba90380773d5decf1c897d9fe8a6c443d63a7ff1481cfc79c877569",
    "Track96Restriction.lean": "a58af0b56c04ac5e402a0258313bf76018a2c8e3c67899265bdddc94dcdbc879",
    "Track96Schur.lean": "ad90299f35a895c6811fe0cdc7eb6c0ad272b332bbd90b6b06a4240b45357a0b",
    "Track96Signed.lean": "d8402d29d3ebd0cfe88b0140d83c3490e6ce958db6dd9377a9d362e418bd7f5a",
    "Track96Squares.lean": "cd2cd5648749d07b8311fd515c8854ee8067d783bc4ee36e8aaa10c49ceeeccc",
    "Track96Transport.lean": "e8c606ed98893514e43ba0071e355dc17a54d3a02ed61513c9f35d7fa1e82b6c",
    "Track96Tree.lean": "b8c821ec98ab740f2890be5455bf2144f0fd778b6f223dd79d13b7db15b4209a",
    "Track96TreeRank.lean": "5a04cd6d0c3a4eefb8fbc841c984668442d71569c5d4f3656b7ed6783709de84",
    "Track96Triangular.lean": "cbcce0f61052a0f628890deed2130c0e2441894b86835c4cd38624779382b717",
    "Track96Triples.lean": "89c8110d6002600c6faa8e7289438e7f63b033913c3dab7958610cb8106435bf",
    "Audit.lean": "317c83af013df4cf032b6421cf16adb9dc754ec346f90015ce2714ae7af2d90a",
    "BRIEF.md": "e39c4e0faa12dc1d606e38efe70241e12e89606b82fa09283f63be2951e627ce",
    "PROOF_DRAFT.md": "c63acc719d112abf029af5d7ae8d84c07dad7b6105c3a80908a7434b2cf2e064",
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
MASTER = "Track96.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track96"
CAP = "track96_master_capstone"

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
                    # A required operand or branch may align with its header.
                    if following == indent and (re.match(r"(?:↦|=>|then\b|else\b)", text[j:])
                            or re.search(r"(?:[↦,λ]|=>|:=|\b(?:fun|then|else|let))\s*$", text[:i])):
                        continue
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
    # Scan complete headers, allowing line breaks inside groups and indented
    # continuations. A sibling tactic or arm must not become part of a pattern.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        arrow = subblock_end(body, m.start(), stops=(*arrows, "|", ":="), start=m.end())
        if body.startswith(arrows, arrow):
            end = subblock_end(body, m.start(), stops=("|",) if m[0] == "|" else (), start=arrow + (1 if body[arrow] == "↦" else 2))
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track96\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track96."):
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
                   "liftTermElabM do signatures true", "signatures false", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants", ".opaqueInfo",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 608", "roots.size == 608", "unless seen.contains n",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track96\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track96\s*$", cap),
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
    # States map slots to possible values. A transfer carries its own state
    # through intervening finally blocks until its loop or call consumes it.
    reached, active, cache, transfers = set(), set(), {}, []
    unknown, absent = frozenset([None]), object()

    def join(*paths):
        return {key: frozenset().union(*(p.get(key, frozenset([absent]) if isinstance(key[0], tuple) else unknown) for p in paths))
                for key in set().union(*paths)}

    def take(start):
        result = transfers[start:]
        del transfers[start:]
        return result

    @lru_cache(None)
    def truth(expr):
        # Inspect constant folding without executing any user expression.
        if isinstance(expr, ast.Constant):
            return bool(expr.value)
        if isinstance(expr, (ast.UnaryOp, ast.BinOp, ast.BoolOp, ast.IfExp)):
            try:
                ops = list(dis.get_instructions(compile(ast.Expression(expr), "", "eval")))
            except SyntaxError:
                return None
            if len(ops) == 2 and ops[1].opname == "RETURN_CONST":
                return bool(ops[1].argval)
            if len(ops) == 3 and ops[1].opname in ("LOAD_CONST", "LOAD_SMALL_INT") and ops[2].opname == "RETURN_VALUE":
                return bool(ops[1].argval)
        return None

    def block(items, state, errors=None):
        for item in items:
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or truth(item.value) is not None)
                pure |= isinstance(item, ast.Assign) and truth(item.value) is not None and all(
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
        instance = isinstance(owner, tuple) and owner[0] == "inst"
        cls = owner[1] if instance else owner
        if not isinstance(cls, ast.ClassDef):
            return unknown
        values = state.get((cls, name))
        if values is None:
            values = frozenset().union(*(attribute(b, name, state) for b in state.get((cls, None), ()))) or unknown
        if not instance:
            return values
        methods = frozenset(("bound", fn, owner) if isinstance(fn, functions) and not fn.decorator_list else fn
                            for fn in values)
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
            reached.update(v[1] if isinstance(v, tuple) and v[0] == "bound" else v for v in values)
            if not alias:
                invoke([v for v in values if isinstance(v, (*functions, ast.Lambda))
                        or isinstance(v, tuple) and v[0] == "bound"], state.copy())
            return values

        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Load):
                key = slot(node.id)
                if isinstance(key[0], ast.ClassDef) and key not in state:
                    key = tree, node.id  # class bodies can fall back to globals before a store
                return read(state.get(key, unknown))
            store(node)
        elif isinstance(node, (ast.Tuple, ast.List)):
            if isinstance(node.ctx, ast.Load):
                items = tuple(step(x, state, alias) for x in node.elts)
                return pack("seq", node, items)
            store(node)
        elif isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and type(node.slice.value) in (int, str):
            return read(element(step(node.value, state, True), node.slice.value))
        elif isinstance(node, ast.Attribute):
            if isinstance(node.ctx, ast.Load):
                owners = step(node.value, state)
                return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
            store(node)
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
                if kw.arg is None:
                    for v in step(kw.value, state):
                        if isinstance(v, tuple) and v[0] == "dict":
                            named.update(v[1])
                else:
                    named[kw.arg] = step(kw.value, state)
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
            if isinstance(node, ast.ClassDef):
                state[node, None] = frozenset().union(*(header[b] for b in node.bases))
                block(node.body, state)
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
                if truth(item) in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    values.update(value)
                if truth(item) is stop:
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
    for name, site, padding in [("message", "def check(", ""), ("product", "from itertools import " "combinations, permutations, product", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{padding}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    def reject(source):
        cases.append((python_inventory, (source,), "unused Python function ['dead']"))

    cls = "class C:\n    def dead(self): pass\n"
    for expr in ["if False: dead()", "while False: dead()", "if True: pass\nelse: dead()",
                 "False and dead()", "True or dead()", "flag and False and dead()", "flag or True or dead()",
                 "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + expr)
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    for assignment in unpack:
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
        "def f(): return [(dead := i) for i in (1,)], dead\nf()",
        "def f():\n    match 1:\n        case dead: return dead\nf()",
        "def f():\n    match []:\n        case [*dead]: return dead\nf()",
        "def f():\n    match {}:\n        case {**dead}: return dead\nf()",
        "def f(): return (lambda dead: dead)(1)\nf()",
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
    a, b = "Track96A.lean", "Track96B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track96"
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
    for term in ["∃! dead : Nat,\n    dead = 0", "∃! (dead : Nat),\n    dead = 0",
                 "fun dead ↦\n    dead", "fun\n    dead ↦ dead", "fun dead\n    ↦ dead",
                 "if let .some dead := some 1 then dead else 0", "if let .some dead := some 1\n    then dead\n    else 0",
                 "if let .some dead := some 1\n    then\n    dead\n    else 0"]:
        tests.append((a, decl + "private theorem fake :=\n    " + term, "unused declarations ['dead']"))
        shadow = term.replace("dead", "v", 1).replace("dead", "v.dead")
        snippet = method + "private theorem fake (v : Box) :=\n    " + shadow
        tests.append((a, snippet, "unused declarations ['Box.dead']"))
        if "else 0" in term:
            inventory({**fixture, a: fixture[a] + snippet.replace("else 0", "else v.dead")})
    for body in [
        "(v : Other) := v.dead", "(v : Other) := by\n  exact v.dead\n  let v : Box := h",
        "(v : Box) := by\n  let v : Other := t\n  exact v.dead", "(v : Box) := by\n  let v := t\n  exact v.dead",
        "(v : Other) := ((fun (v : Box) => v.field) h, v.dead)",
        "(v : Other) := by\n  have h (v : Box) := v.field\n  exact v.dead",
        "(v : Other) := by\n  have h := by\n    let v : Box := z\n    exact v.field\n  exact v.dead",
        "(v : Other) := (v.dead, (fun (v : Box) => v.field) h)", "(v : Box) := (fun (v : Other) => v.dead) h",
        "(v : Box) := (fun v => v.dead) h", "(v : Box) := (fun (v : Other) ↦ v.dead) h",
        "(s : Box) (v : Other) := v.dead",
        "(v : Box) := if let some v := other then v.dead else 0",
        "(v : Box) := if let ⟨v, y⟩ := other then v.dead else y",
        "(v : Box) := if let some\n    v := other then v.dead else 0",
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
    for extra, term, name in [(decl, "(fun dead ↦ dead : True → True)", "dead"),
                              ("structure Box where\n  field : Nat\nprivate def v : Nat := 23\n", "fun (v : Box) ↦ v.field", "v")]:
        why = f"unused declarations ['{name}']"
        changed = fixture[AUDIT].replace("def main", extra + "def main").replace("  Lean.init", f"  let _ := {term}\n  Lean.init")
        cases.append((inventory, ({**fixture, AUDIT: changed},), why))
        cases.append((inventory, ({**fixture, a: fixture[a] + extra + "private theorem probe := " + term},), why))
    inventory({**fixture, AUDIT: fixture[AUDIT] + "/- nested /- comment -/ -/\n-- done"})
    inline = re.sub(r"private def cap := [^\n]*\n", "", fixture[AUDIT])
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track96.track96_master_capstone", inline)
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
        if name == "Track96Prices.lean":
            changed = raw[name].replace(b"region_one (q", b"region_one (_impossible : False) (q")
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

def pricing():
    p, t0, rate, fee, eps = F(55, 100), F(174, 1000), F(9513, 1000), F(25691, 10000), F(1, 100000)
    lo, hi, cut = F(17, 100), F(24, 100), F(735, 1000)
    intervals = [(804, 0, lo, 1, 1), (804, 0, None, cut, 1),
                 (680, lo, hi, 1, 1-cut), (545, hi, None, 1, 1-cut)]
    margins = []
    for code, lower, upper, x, y in intervals:
        t = F(code, 1000)
        b = p*((1+t0)*t-2*t0)/(t*(1-t))
        r = 2*(p+b)/(2-t)
        losses = {1+p*(w+t0)**2+b*(w+t)**2-2*r*s*(w+t) for w, s in [(-2, -1), (0, 1), (2, 1)]}
        check(len(losses) == 1 and b > 0 and r > 0, "equal loss")
        d = -fee-losses.pop()
        check(rate*lower+d > 0, "price intercept")
        for A, B, C in [(rate*x, x*(d-r*r/b), 1), (rate*b*y, rate*p+y*(d*b-r*r), d*p)]:
            check(A > 0, "positive curvature")
            q = max(lower, -B/(2*A))
            if upper is not None:
                q = min(q, upper)
            margins.append(((A*q+B)*q+C)*10**6//1)
    check(margins == [58165, 108334, 10485, 87, 16348, 296837, 24, 4478], "price minima")
    pure = (rate+eps)/(fee-eps)
    check(pure == F(951301, 256909) and pure+1 == F(1208210, 256909) and pure < 4, "threshold")
    # Equality in the last scalar comparison occurs at sqrt(p) = 3/4.
    q = F(3, 4)
    check(9*(1+8*q*q/3)/(1+2*q)**2 == F(18, 5), "scalar comparison")
    print(f"PASS rational minima x 10^6 floored {margins}, thresholds {pure} and {pure+1}")

def matching_checks():
    n = 31
    points = range(1, n+1)
    triples = {tuple(sorted((i, j, i ^ j))) for i, j in combinations(points, 2)}
    basis = [(x & -x, x ^ (x & -x), x) for x in points if x.bit_count() > 1]
    check(len(basis) == n-5 and set(basis) <= triples, "independent checks")
    check(all(x < z and y < z for x, y, z in basis), "strict pivots")
    check(len(triples) == n*(n-1)//6, "Steiner count")
    check(len({p for t in triples for p in combinations(t, 2)}) == 3*len(triples), "unique pair")
    m = n*n+2*n
    check((m, n*n+n*len(basis)) == (1023, 1767), "dimensions")
    check(all(n*len(basis) <= i*m-n*n <= n*len(triples) for i in (2, 3, 4)), "density")
    masks = [sum(1 << (i-1) for i in t) for t in basis if t[-1] <= 7]
    check(masks == [7, 25, 42, 97], "pivot ordering")
    table = [sum(((word & mask).bit_count() % 2) << i for i, mask in enumerate(masks))
             for word in range(128)]
    image = {sum(table[a & (b >> j)] << (4*j) for j in range(5))
             for a in range(128) for b in range(2048)}
    first = next(i for i in range(1 << 20) if i not in image)
    check((len(image), first) == (94092, 4), "projection count or first hole")
    print(f"PASS 31 matchings, 1767 independent outputs, densities 2046/3069/4092, rectangle {len(image)}, first hole {first}")

def local_checks():
    # Wire names are the sets of sources. Check all seven shifts including
    # interactions between distinct matchings. Scale correlations by 12.
    n = 7
    sources = [(i,) for i in range(2*n)]
    pins = [(i, n+j) for i in range(n) for j in range(n)]
    wires = sources + pins
    def mean(w):
        return 0 if len(w) == 2 else -4 if w[0] < n else -6
    def correlation(p, w):
        if p == w:
            return 12
        return (8 if p[0] in w else 6 if p[1] in w else 0) if len(w) == 1 else (
            6 if p[0] in w else 4 if p[1] in w else 0)
    prescriptions = {}
    for shift in range(n):
        leaves = [(i, n+(i+shift) % n) for i in range(n)]
        for i, j in permutations(range(1, n+1), 2):
            a, b, c = (leaves[t-1] for t in (i, j, i ^ j))
            for z in wires:
                v = correlation(c, z)
                key = tuple(sorted((a, b, z)))
                signature = (tuple(sorted((a, b, c))), v) if v else None
                check(prescriptions.setdefault(key, signature) == signature, "conflicting moments")
                if len(z) == 1 and (z[0] in a or z[0] in b):
                    check(v == 0, "product equation")
                if len(z) == 2 and z not in (a, b, c):
                    check(correlation(a, z)+correlation(b, z)+v <= 10, "outside correlations")
                for x, y, w in product([-1, 1], repeat=3):
                    partial = 12 + w*mean(z) + x*w*correlation(a, z) + y*w*correlation(b, z)
                    check(partial >= abs(x*y*w*v), "negative marginal")
    print(f"PASS seven-shift overlap and both-sign Fourier tests on {len(prescriptions)} unordered triples")

def dimensional_checks():
    n, d = 4096, 1024
    t = n * sum(min(i, d) for i in range(1, n+1))
    check(t == d*n*n-n*d*(d-1)//2, "triangular charge")
    base, c, p = 2*n*d+128*n, n*64*63, 2*t-n*n
    counts = base+c+p, t+n*n, t-n*n+c, base+t, base+p+n*63
    check(counts == (30077616128, 15051259904, 15034220544, 15043395584, 30061359104), "16D accounting")
    for t in range(1, 41):
        units = [1 << i for i in range(t)]
        masks = units + [(1 << j)-1 for j in range(2, t+1)]
        check(0 not in masks and len(set(masks)) == 2*t-1, "edge cuts")
        check(all((1 << i) ^ ((1 << i)-1) == (1 << (i+1))-1 for i in range(1, t)), "prefix row")
        r = max(0, (t-3)//2)
        check(sum(4-(i > 0)-(i < r) for i in range(r+1)) == 4+2*r, "pad slots")
        check(t <= 4+2*r and (not r or 4+2*(r-1) < t), "pad floor")
    print(f"PASS path and tree masks through 40 free leaves, 16D counts {counts}")

def transform(rows, inverse):
    n = len(rows)
    basis = [1 << i for i in range(n)]
    result, rank = [], 0
    for value in rows:
        for y in [value] if inverse else range(1 << n):
            x = 0
            for j, v in enumerate(basis):
                if (y >> j) & 1:
                    x ^= v
            if inverse or x == value:
                break
        else:
            raise ValueError("singular frame")
        result.append(x if inverse else y)
        tail = y >> rank
        if tail:
            first = rank + (tail & -tail).bit_length()-1
            basis[first] = basis[rank]
            basis[rank] = x
            rank += 1
    return tuple(result), rank

def permutation_checks():
    count = 0
    for rows in product(range(16), repeat=4):
        encoded, rank = transform(rows, False)
        check(transform(encoded, True) == (rows, rank), "round trip")
        if rank <= 1:
            count += 1
            check(sum(w >= 2 for w in encoded) <= 1, "suffix budget")
    check(count == 226, "small rank count")
    n, d = 16, 4
    clean = tuple((1 << (i+d)) if i < d else 0 for i in range(n))
    noisy = clean[:d] + (1 << (2*d),) + clean[d+1:]
    check(transform(clean, False) == (clean, d), "clean basis")
    check(transform(noisy, False) == (noisy, d+1), "fresh suffix")
    check(2**(n*d+n+d*(n-d)) <= 2**(2*n*d) < 2**(n*d)*(2**(n-d)-1)**n, "rank chart range")
    print("PASS 65536 chart round trips, 226 rank-at-most-one matrices, side-16 one-bit escape")


def main():
    check(os.sched_getaffinity(0) == {3}, "run pinned to CPU 3")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track96*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md"]}
    verify_digests(raw)
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500, "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (32, 170, 136), "component count")
    pricing()
    matching_checks()
    local_checks()
    dimensional_checks()
    permutation_checks()
    print(f"PASS CPU 3, hashes 2/2 frozen + {len(raw)} pinned, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data, raw)} category-checked negative controls")

if __name__ == "__main__":
    main()
