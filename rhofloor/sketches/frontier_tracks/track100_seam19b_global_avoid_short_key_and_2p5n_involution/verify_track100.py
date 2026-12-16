#!/usr/bin/env python3
"""Track 100. Extended scope scanners from Tracks 96 and 99.
No Lean, optimizer, imported probe, or subprocess is involved.
"""
import ast
import dis
import math
from collections import Counter, namedtuple
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path
from textwrap import indent
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_19b_global_dag_avoid_and_joint_charts"
HASHES = {
    "SEAM_REPORT.md": "ba79bdd70dd36e2a1f573c7ae2c3366b54b26f32840fdcd3a6099eba983c468c",
    "probe_seam19b.py": "731a9fd1f2968f728efef7be71617818db3e6fd03a0ffeb39cb0a257e79eb2a3",
}
DIGESTS = {
    "Track100.lean": "b95e5631ee86900d7d336ef3de0428a31e5322e3824da9c9a298b3d18e21cfa2",
    "Track100Avoid.lean": "773784ff0d0ae69c2ebba2e46af31a6f0b109b992a651d8fcadd3a5da2b40074",
    "Track100Charts.lean": "9bcd1ae68a9d88395b39123f502172b0e0f6853ec578531fa5a79fa7bceec009",
    "Track100Correction.lean": "5d2a7b6f850d37dc6ad9baf7ca093b8b8401a55524323a8b56a0bfa0b5c8e424",
    "Track100Cyclotomic.lean": "60d321da883904c4adb71c05bad4a2a3dadfaa23cc9d6e52f1b2622cf0cdfc3f",
    "Track100Decoder.lean": "b99871081b48a57e4cd70065e13e609350276d46e0dcbbc8c0e495801476525d",
    "Track100Directional.lean": "692fb1e92f88463a6e110c33502c6382dca2ceb75a13e4611e7a778f8b6a0919",
    "Track100Existence.lean": "65abd0315bb587256233aafbb6a1e25d0ae5783895f0860f304c061a07026546",
    "Track100Field.lean": "21f57bc3aad7b9aa2dd28a69419fde945bb5b7c8df5bbe643fdf788239d1df66",
    "Track100Finite.lean": "efdee177a071c162a525ccc87f2d3e676b71feb7d75f5b49387c27dec49a2a02",
    "Track100Flags.lean": "b3f1f0b0ea54cec22d03b3c07bb8b291f3aa96946f2e1cb750832ce7087cd0ea",
    "Track100Frontier.lean": "128f3c0793cb6bf38841f064f263c613c75ebf81d772a48c918bafde4443e687",
    "Track100Gram.lean": "319eaf01bfdc565383fdf79592add0c94372866776d9513959fac30729e2f44a",
    "Track100Grid.lean": "c9e7cbbaa6a21976f8c41ce31a0bc2fac8952e2c7dfe6b7c66631f368b368086",
    "Track100Guard.lean": "6605560fd0788df337a57e0f4ebe41acc0c33370b1a19593d1c7ecd33de5cc3f",
    "Track100Isolation.lean": "ad1bcc8ca98d5bc8620f6326285fb40b2b21edcf65674258d30b2e71a83f7ce6",
    "Track100Masks.lean": "c986694c3c0d8c7f8d776f6d7bb99da95e51e05bd4698697b7de30b30e744fac",
    "Track100Moore.lean": "f889f59b417c179960c11aded2c91a1f3e6801e845ec706bde82e85fc6d80f68",
    "Track100Padding.lean": "84ead1660c67d1bd812e900155e07c014e1ec6fb174ea8c1e3fc83dc00821f3d",
    "Track100Polynomial.lean": "d8382b16f5a57d6c4e4fe5132d12387ead2724ef6076bdd22f0a2a8598015102",
    "Track100Restricted.lean": "1ad127d98ed655f50a670669738eeeab3d14466e59606cb76b809914e35b0ae1",
    "Track100Selector.lean": "46506219a69ace67f8093afc877e4a945feefb14691e782f869394d6f507abc3",
    "Track100ShortKey.lean": "5e0c8305b75c28d5a0f2788196676d13ed472652d1fefe62eb11ee6fa54b8492",
    "Track100Switch.lean": "13a14d7c8e5d17458f0b63fa7cdedbea34f5376f29d8b6cad4ee5dd0dae07804",
    "Track100Tails.lean": "5593f7abfaf6a74a2c11925177bb1a0cd6ae44d0f3f0b6c19806161c097c79ef",
    "Track100Tower.lean": "02648ab3406975f080376fa386b2592a86e610b4624717a9e0608eedcf546cab",
    "Track100Transfer.lean": "d82696ff55bb1be3d7642416c0a3144edae4d356011ecf0636742cafc4e398b1",
    "Track100TwoPoint.lean": "964c8ef1d68a00fd49a13da6f166bf7740fe2d12d35dc18c7bb885722c646cc3",
    "Track100Uniform.lean": "a6ca0b7e95426082a44e76815b8748be552989da05977c4d55a83d587b0c2aba",
    "Track100Witnesses.lean": "c88686be7c8b472fce5173a409d15386407be64b1eccca0d17fe6c426e6e95eb",
    "Audit.lean": "5a7e456e05b314034b43e728a9cf9c5d55172e7d9d525bc4489007269f6fc9d1",
    "BRIEF.md": "bbc805fa663849d137f5a0c8dd72da6b52eab52b5d89fb62c6d35069f4144b22",
    "PROOF_DRAFT.md": "6155853abccefe5efe8f8740d3492b837476f29a1ca1ff9ea0e6e926d01aac91",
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
MASTER = "Track100.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track100"
CAP = "track100_master_capstone"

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
        elif depth == 0 and not t.startswith("«"): return m.start()
    return len(text)

def subblock_end(text, pos, strict_less=False, stops=(), start=None):
    """Bound a tactic or expression by its brackets, separators and indentation."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = nested = lets = 0
    for i in range(pos if start is None else start, len(text)):
        c = text[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            if not depth: return i
            depth -= 1
        elif not depth:
            if stops in (("else",), ("then",)) and (i == 0 or not text[i-1].isalnum()):
                if re.compile(r"if\b").match(text, i):
                    nested += 1
                if nested and re.compile(r"else\b").match(text, i):
                    nested -= 1
                    continue
            # A semicolon completing an inner let belongs to the enclosing term.
            if i > pos and re.compile(r"\blet\b").match(text, i) and not re.search(r"\bif\s+$", text[:i]):
                lets += 1
            if not nested and text.startswith(stops, i): return i
            if not lets and text[pos] in "∀∃" and text.startswith(":=", i) and not re.search(r"\bif let [^;]*$", text[pos:i]):
                return i
            if not strict_less and (c == ";" or text.startswith(" in ", i)):
                if not lets: return i
                lets -= 1
                continue
            if c == "\n":
                j = i + 1
                while j < len(text) and text[j] in " \t":
                    j += 1
                if j < len(text) and text[j] != "\n":
                    following = j-i-1
                    # A required operand or branch may align with its header.
                    if (nested or following <= indent) and (re.match(r"(?:↦|=>|then\b|else\b)", text[j:])
                            or re.search(r"(?:[∀∃∑∏]!?|[↦,λ;=+*/^:<>≤≥≠∧∨→↔∈−-]|=>|\b(?:fun|then|else|let))\s*$", text[:i])):
                        continue
                    if following < indent or (following == indent and not strict_less): return i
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
        end = subblock_end(body, m.start(), True, stops=("else",))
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
        if start > pos: break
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track100\w*)\b", text))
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
    visible = {file: set() for file in imports}
    for file, seen in visible.items():
        todo = list(imports[file])
        while todo:
            name = todo.pop() + ".lean"
            check(name in imports and name != file, "import DAG")
            if name in seen: continue
            seen.add(name)
            todo.extend(imports[name])
    return entries, fields, visible

Binding = namedtuple("Binding", "index name kind signature")

def references(ns, kind, part, prior, available, fields):
    body = re.split(r"(?m)^[ \t]*(?:variable|omit|section|end|namespace|run_cmd)\b", part)[0]
    events, sites = binders(body, prior)
    parts = ns.split(".") if ns else []
    prefixes = [".".join(parts[:i]) + "." for i in range(len(parts), 0, -1)] + [""]
    def resolve(name):
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track100."):
            if name.startswith(prefix): return available.get(name[len(prefix):])
        for prefix in prefixes:
            if prefix + name in available: return available[prefix + name]
        return None
    for m in re.finditer(r"(?<![.\w'₀-₉])(?!\d)" + NAME, body):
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
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 408", "roots.size == 408", "unless seen.contains n",
                   "afterMain.pos == pos", "ofPosition decl.range.pos", "input ctx afterMain", "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track100\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track100\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and "Parser.parseCommand input" in audit and "input.atEnd state.pos" in audit
          and re.search(r"checks\.toIO \{ fileName := ! +, fileMap := default \} \{ env := env \}\s*run_cmd do", audit)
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
            if isinstance(node, ast.TypeAlias):
                bound.add(node.name.id)
            elif not isinstance(node, ast.Lambda):
                bound.add(node.name)
                for item in node.decorator_list: walk(item)
            # PEP 695 names cover bounds, defaults, annotations and body, excluding decorators.
            outer = stack
            if params := getattr(node, "type_params", ()):
                outer += (scope(("type", node), (p.name for p in params)),)
                for param in params:
                    walk(getattr(param, "bound", None), outer)
                    walk(param.default_value, outer)
            if isinstance(node, ast.TypeAlias):
                walk(node.value, outer)
                return
            inner = outer + (scope(node),)
            if isinstance(node, ast.ClassDef):
                for item in (*node.bases, *node.keywords): walk(item, outer)
            else:
                args = node.args
                for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs, args.vararg, args.kwarg):
                    if arg is not None:
                        local[node].add(arg.arg)
                        walk(arg.annotation, outer)
                for item in (*args.defaults, *args.kw_defaults): walk(item, outer)
                walk(getattr(node, "returns", None), outer)
            for stmt in [node.body] if isinstance(node, ast.Lambda) else node.body: walk(stmt, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk(gen.iter, inner if i else stack)
                walk(gen.target, inner)
                for cond in gen.ifs: walk(cond, inner)
            for item in [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]:
                walk(item, inner)
            return
        if isinstance(node, ast.NamedExpr):
            dest = next(s for s in reversed(stack) if not isinstance(s, comps))
            stacks[node.target] = stack[:stack.index(dest)+1]
            local[dest].add(node.target.id)
            walk(node.value)
            return
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load): bound.add(node.id)
        elif isinstance(node, ast.Global): glob[current].update(node.names)
        elif isinstance(node, ast.Nonlocal): nonlocal_names[current].update(node.names)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            bound.update(a.asname or a.name.split(".")[0] for a in node.names)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
            bound.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest:
            bound.add(node.rest)
        for child in ast.iter_child_nodes(node): walk(child)
    def resolve(stack, name):
        for s in reversed(stack):
            if isinstance(s, ast.ClassDef) and s is not stack[-1] and not isinstance(stack[-1], tuple): continue
            if name in glob[s]: return tree
            if name in local[s] and name not in nonlocal_names[s]: return s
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
    def constant(expr):
        # Only accept constants emitted by the compiler. Never evaluate source.
        if isinstance(expr, ast.Constant): return expr.value
        if isinstance(expr, ast.Slice):
            parts = [constant(x) if x else None for x in (expr.lower, expr.upper, expr.step)]
            if all(x is None or isinstance(x, int) for x in parts) and parts[2] != 0: return slice(*parts)
        if isinstance(expr, (ast.UnaryOp, ast.BinOp, ast.Subscript, ast.Tuple)):
            try:
                ops = list(dis.get_instructions(compile(ast.Expression(expr), "", "eval")))[1:]
            except (SyntaxError, ValueError):
                return absent
            if len(ops) == 1 and ops[0].opname == "RETURN_CONST": return ops[0].argval
            if len(ops) == 2 and ops[0].opname in ("LOAD_CONST", "LOAD_SMALL_INT") and ops[1].opname == "RETURN_VALUE":
                return ops[0].argval
        return absent
    def truth(expr, values=()):
        if (c := constant(expr)) is not absent: return bool(c)
        if values and all(isinstance(v, tuple) and v[0] in ("seq", "flag", "dict") for v in values):
            bits = {bool(v[1]) for v in values}
            if len(bits) == 1: return bits.pop()
        if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
            return False if not expr.elts else True if any(not isinstance(e, ast.Starred) for e in expr.elts) else None
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            x = truth(expr.operand)
            return None if x is None else not x
        if isinstance(expr, ast.BoolOp):
            stop, bits = isinstance(expr.op, ast.Or), [truth(x) for x in expr.values]
            return stop if stop in bits else None if None in bits else not stop
        if isinstance(expr, ast.IfExp):
            cond, a, b = truth(expr.test), truth(expr.body), truth(expr.orelse)
            return a if cond or a == b else b if cond is False else None
    def guard(item):
        if isinstance(item, ast.If):
            test = item.test
            while isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not): test = test.operand
            if isinstance(test, ast.Name): return test.id
    def block(items, state, errors=None):
        items = list(items)
        for i, item in enumerate(items):
            # Keep both valuations through the last repeated guard. A store
            # replaces the flag in its lexical slot just like any other value.
            if name := guard(item):
                key = resolve(stacks[item], name), name
                end = next((j+1 for j in range(len(items)-1,i,-1) if guard(items[j]) == name), None)
                flags = state.get(key, unknown)
                if end and (flags == unknown or flags == {("flag", True), ("flag", False)}):
                    paths = [state | {key: frozenset([("flag", b)])} for b in (True, False)]
                    live = [p for p in paths if block(items[i:end], p, errors)]
                    state.clear()
                    state.update(join(*live))
                    return bool(live) and block(items[end:], state, errors)
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or truth(item.value) is not None)
                pure |= isinstance(item, ast.Assign) and truth(item.value) is not None and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure:
                    errors.append(state.copy())
            if step(item, state) is None: return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True
    def linearize(bases, state):
        # C3 merges ordered parent linearizations with the direct base list.
        bases = tuple(b for b in bases if isinstance(b, ast.ClassDef))
        for parents in product(*(state[b, None] for b in bases)):
            pending = [p for p in (*parents, bases) if p]
            order = []
            while pending:
                head = next((p[0] for p in pending if all(p[0] not in q[1:] for q in pending)), None)
                if head is None: break
                order.append(head)
                pending = [tuple(v for v in p if v != head) for p in pending if p != (head,)]
            else:
                yield tuple(order)
    def attribute(owner, name, state):
        start = None
        if isinstance(owner, tuple) and owner[0] == "super": _, start, owner = owner
        instance = isinstance(owner, tuple) and owner[0] == "inst"
        cls = owner[1] if instance else owner
        if not isinstance(cls, ast.ClassDef): return unknown
        shadow = state.get((owner, name), {absent}) if instance and not start else {absent}
        result = set(shadow) - {absent}
        if absent in shadow:
            for order in state.get((cls, None), ()):
                if not order or start and start not in order: continue
                suffix = order[order.index(start)+1:] if start else order
                values = next((state[c, name] for c in suffix if (c, name) in state), unknown)
                for fn in values:
                    decos = {d.id for d in getattr(fn, "decorator_list", ()) if isinstance(d, ast.Name)}
                    receiver = cls if "classmethod" in decos else owner if instance and "staticmethod" not in decos else None
                    result.add(("bound", fn, receiver) if receiver and isinstance(fn, functions) else fn)
        return frozenset(result) or unknown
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
        if node is None: return unknown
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
                        if isinstance(target.ctx, ast.Del) and len(owners) == 1: state.pop(key, None)
                        else: state[key] = values if len(owners) == 1 else state.get(key, unknown) | values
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
        if isinstance(node, ast.Constant) and isinstance(node.value, bool): return frozenset([("flag", node.value)])
        if isinstance(node, (ast.Name, ast.Tuple, ast.List, ast.Attribute)) and not isinstance(node.ctx, ast.Load):
            store(node)
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state: key = tree, node.id
            return read(state.get(key, unknown))
        elif isinstance(node, (ast.Tuple, ast.List)):
            items = [step(x.value if isinstance(x, ast.Starred) else x, state, alias) for x in node.elts]
            choices = [vs if isinstance(x, ast.Starred) else [("seq", (vs,))] for x, vs in zip(node.elts, items)]
            return frozenset().union(*(pack("seq", node, sum((v[1] for v in row), ()))
                if all(isinstance(v, tuple) and v[0] == "seq" for v in row) else unknown for row in product(*choices)))
        elif isinstance(node, ast.Subscript):
            seq = step(node.value, state, True)
            step(node.slice, state)
            return read(element(seq, constant(node.slice)))
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            bit = truth(node.operand, step(node.operand, state))
            return unknown if bit is None else frozenset([("flag", not bit)])
        elif isinstance(node, ast.Attribute):
            return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in step(node.value, state))))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "super" and len(node.args) in (0, 2):
                if node.args:
                    starts, receivers = (step(x, state) for x in node.args)
                else:
                    starts = [next((s for s in reversed(stack) if isinstance(s, ast.ClassDef)), None)]
                    fn = stack[-1]
                    params = fn.args.posonlyargs + fn.args.args if isinstance(fn, functions) else []
                    receivers = state.get((fn, params[0].arg), ()) if params else ()
                return frozenset(("super", c, obj) for c, obj in product(starts, receivers) if c) or unknown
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
                if isinstance(node, ast.Lambda): return read(frozenset([node]))
            if isinstance(node, ast.ClassDef):
                state[node, None] = frozenset((node, *order) for bases in product(*(header[b] for b in node.bases))
                                              for order in linearize(bases, state))
                block(node.body, state)
            values = frozenset([node])
            for deco in reversed(node.decorator_list):
                if any(isinstance(v, tuple) and v[0] == "inst" for v in header[deco]):
                    values = invoke(header[deco], state, deco, (values,))
            state[slot(node.name)] = values
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, alias=True)
                for target in targets: store(target, values)
                if isinstance(node, ast.NamedExpr): return read(values)
            if isinstance(node, ast.AnnAssign): step(node.annotation, state)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name): reached.update(state.get(slot(node.target.id), unknown))
            elif isinstance(node.target, ast.Attribute):
                for obj in step(node.target.value, state): read(attribute(obj, node.target.attr, state))
            step(node.value, state)
            store(node.target)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names: state[slot(item.asname or item.name.split(".")[0])] = unknown
        elif isinstance(node, (ast.If, ast.IfExp)):
            test, paths, values = truth(node.test, step(node.test, state)), [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if test is not None and flag != test: continue
                path = state.copy()
                if isinstance(node, ast.IfExp):
                    values.update(step(arm, path, alias))
                elif not block(arm, path): continue
                paths.append(path)
            merged = merge(*paths)
            return frozenset(values) or merged
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            left, right = step(node.left, state, alias), step(node.right, state, alias)
            out = set()
            for a, b in product(left, right):
                if isinstance(node.op, ast.Add) and all(isinstance(v, tuple) and v[0] == "seq" for v in (a,b)):
                    out.update(pack("seq", node, a[1]+b[1]))
                elif isinstance(node.op, ast.Mult):
                    seq, count = (b, constant(node.left)) if isinstance(b, tuple) else (a, constant(node.right))
                    if isinstance(seq, tuple) and seq[0] == "seq" and isinstance(count, int) and count <= 128:
                        out.update(pack("seq", node, seq[1]*max(count, 0)))
                    else:
                        out.update(unknown)
                else:
                    out.update(unknown)
            return frozenset(out) or unknown
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias)
                bit = truth(item, value)
                if bit in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    values.update(value)
                if bit is stop: break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Iterate to a fixed point. A break bypasses else, a continue feeds
            # the next iteration, and a possibly empty iterable permits zero trips.
            loop = isinstance(node, ast.While)
            test = node.test if loop else node.iter
            iterable = step(test, state)
            runs = truth(test, iterable)
            if runs is False: return unknown if block(node.orelse, state) else None
            nonempty = not loop and runs is True
            once = nonempty and all(isinstance(v, tuple) and v[0] == "seq" and len(v[1]) == 1 for v in iterable)
            exits = []
            while True:
                path, back = state.copy(), []
                if once and isinstance(node.target, ast.Name): path[slot(node.target.id)] = element(iterable, 0)
                elif not loop: step(node.target, path)
                start = len(transfers)
                if block(node.body, path): back.append(path)
                for kind, branch in take(start):
                    if kind in (ast.Break, ast.Continue):
                        (exits if kind is ast.Break else back).append(branch)
                    else:
                        transfers.append((kind, branch))
                if once or not back: break
                path = join(*back)
                if loop: step(node.test, path)
                combined = join(state, path)
                if combined == state: break
                merge(combined)
            if nonempty: merge(*back)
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
            subject, paths = constant(node.subject), []
            def matches(pat):
                if pat is None: return True
                if isinstance(pat, ast.MatchAs): return matches(pat.pattern)
                if isinstance(pat, ast.MatchOr):
                    bits = [matches(p) for p in pat.patterns]
                    return True if True in bits else None if None in bits else False
                if subject is absent: return None
                if isinstance(pat, ast.MatchSingleton): return subject is pat.value
                if isinstance(pat, ast.MatchValue) and (value := constant(pat.value)) is not absent: return subject == value
            for case in node.cases:
                hit = matches(case.pattern)
                if hit is False: continue
                path = state.copy()
                step(case.pattern, path)
                guard_ok = truth(case.guard, step(case.guard, path)) if case.guard else True
                if case.guard: merge(path if hit else join(state, path))
                if guard_ok is not False and block(case.body, path): paths.append(path)
                if hit and guard_ok: break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            # Collect each possible skip *after* the iterable or filter runs.
            path, skips = state.copy(), []
            for gen in node.generators:
                runs = truth(gen.iter, step(gen.iter, path))
                if runs is False: return merge(*skips, path)
                if isinstance(node, ast.GeneratorExp) or runs is None: skips.append(path.copy())
                step(gen.target, path)
                for cond in gen.ifs:
                    step(cond, path)
                    test = truth(cond)
                    if (isinstance(cond, ast.Name) and isinstance(gen.target, ast.Name) and cond.id == gen.target.id
                            and isinstance(gen.iter, (ast.List, ast.Tuple, ast.Set)) and len(gen.iter.elts) == 1):
                        test = truth(gen.iter.elts[0])
                    if test is not True: skips.append(path.copy())
                    if test is False: return merge(*skips)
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
    for expr in ["if (False,)[0]: dead()", "if [False][-1]: dead()", "match 0:\n case 1: dead()",
                 "for _ in (): dead()", "for _ in (0,)*0: dead()", "if True and False: dead()", "if not (False or True): dead()", "while not True: dead()",
                 "if (True if False else False): dead()", "(False or False) and dead()", "(True and True) or dead()",
                 "if False: dead()", "while False: dead()", "if True: pass\nelse: dead()",
                 "False and dead()", "True or dead()", "flag and False and dead()", "flag or True or dead()",
                 "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + expr)
    for body in ("match 0:\n case 0: dead = 1", "if flag: dead = 1\nif not flag: dead = 2"):
        reject(dead + body + "\n_ = dead")
    reject(dead + "flag = True if other else False\nif not flag: dead = 1\nif flag: dead = 2\n_ = dead")
    python_inventory(dead + "if flag: dead = 1\nflag = work()\nif not flag: dead = 2\n_ = dead")
    python_inventory(dead + "for _ in (): break\nelse: dead()")
    for seq in ("(0,)*1", "(1,)+()", "(*(1,),)", "[1][:-1] + [0]"):
        loop = f"for _ in {seq}: "
        reject(dead + loop + "break\nelse: dead()")
        reject(dead + loop + "dead = 1\n_ = dead")
        reject(dead + "def run():\n " + loop + "return\n else: dead()\n dead()\nrun()")
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, = (C,)", "_, D = 0, C", "D, C = C, 1", "[D] = [C]", "(E, (D,)) = (0, (C,))", "D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    unpack += ["D = (C,)[-1]", "D = (0,C)[1:][0]"]
    for seq in ["(C,)+() or ()", "(C,)*1 or ()", "(*(C,),)", "(C,)[:1]", "(C,)[::-1]", "(C,) + ()", "(C,) * 1", "(C,) or ()", "() or (C,)", "1 * [C]", "[] + [C]"]:
        unpack += [f"D, = {seq}", f"(*_, (D, *tail), _) = (1, {seq}, 2)", f"*_, D, _ = ({seq}) + (0,)" if "[" not in seq else f"[D] = {seq}"]
    python_inventory("class C:\n    def live(self): pass\n(True and C()).live()")
    python_inventory("class B:\n    def live(self): pass\nclass C(B):\n    def live(self): super().live()\nC().live()")
    python_inventory("class Dec:\n    def __call__(self, f): return f\n@Dec()\ndef f(): pass\nf()")
    decorator = "class C:\n def __call__(self, fn): return fn\n"
    for deco, arg, call, obj in [("C()", "self", "self.g()", "D()"), ("classmethod", "cls", "cls.g()", "D"),
                                 ("classmethod", "cls", "cls().g()", "D()")]:
        head = (decorator if deco == "C()" else "") + f"class D:\n @{deco}\n def f({arg}): {call}\n"
        head += " def g(self=None): pass\n"
        python_inventory(head + obj + ".f()")
        reject(head + " def dead(self): pass\n" + obj + ".f()")
    for obj in ("D", "D()"):
        shadow = "class A:\n def f(self=None): pass\nclass B:\n def f(self=None): pass\nclass D(A,B): pass\n"
        cases.append((python_inventory, (shadow + obj + ".f()",), "unused Python function ['f']"))
    python_inventory("class A:\n def f(self): super().g()\nclass B:\n def g(self): pass\nclass D(A,B): pass\nD().f()")
    python_inventory("class A:\n def f(self): self.g()\nclass D(A):\n def f(self): super().f()\n def g(self): pass\nD().f()")
    diamond = "class X:\n def g(self): pass\nclass A(X):\n def f(self): super().g()\nclass B(X):\n def g(self): super().g()"
    python_inventory(diamond + "\nclass D(A,B): pass\nD().f()")
    python_inventory(cls.replace("dead", "live") + "for D in (*(C,),): D().live()")
    for assignment in unpack:
        python_inventory(cls.replace("dead", "live") + assignment + "\nD().live()")
        reject(cls + "saved = C\n" + assignment + "\nD.dead = 1; _ = saved.dead")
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
    for rhs in ["C, D = 1, C", "D = (C,)[0]"]:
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
    a, b = "Track100A.lean", "Track100B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track100"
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
    for kind, pad in product(("def", "opaque"), (" ", "    ")):
        prefix = f"private {kind} dead : Nat := 0\nprivate theorem fake :=\n    "
        for term in ["∃!\n@dead : Nat, dead = 0", "∃! dead : Nat, 0 =\n@dead",
                     "(fun (dead : Nat) ↦ 0 +\n@dead)", "(if let .some dead := some 1 then 1 +\n@dead else 0)",
                     "∃! dead : Nat, let x := 0; dead = x", "(fun (dead : Nat) ↦ let x := 0; dead + x)",
                     "if let .some dead := some 1 then let x := 0; dead + x else 0"]:
            if pad == " ": term = term.replace("; ", ";\n@")
            term = term.replace("@", pad)
            tests.append((a, prefix + term, "unused declarations ['dead']"))
            if "let x" in term:
                tests.append((a, prefix.replace("dead", "x") + term, "unused declarations ['x']"))
        for live in ["(fun dead ↦ let x := 0; dead + x) dead", "if let some dead := a then let x := 0; dead else dead"]:
            inventory({**fixture, a: fixture[a] + prefix + live})
    for term in ["∃! dead : Nat,\n dead = 0", "∃! (dead : Nat),\n dead = 0",
                 "if let .some dead := some 1\n then (if False then 0 else dead)\n else 0",
                 "if let .some dead := some 1 then if False then 0 else dead else 0",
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
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track100.track100_master_capstone", inline)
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
    for hidden in ["private opaque orphan : Nat := 23", "private theorem extra : True := trivial", "#guard true"]:
        gap = fixture[AUDIT].replace("run_cmd do", hidden + "\nrun_cmd do")
        cases.append((inventory, ({**fixture, AUDIT: gap},), "audit final command"))
    orphan = fixture[AUDIT].replace("def main", "private opaque orphan : Nat := 23\ndef main")
    cases.append((inventory, ({**fixture, AUDIT: orphan},), "unused declarations ['orphan']"))
    python_controls(cases)
    for name in raw:
        changed = raw[name] + b" "
        if name == "Track100Tower.lean":
            changed = raw[name].replace(b"empirical_bias (Q", b"empirical_bias (_impossible : False) (Q")
        if name == "Track100Gram.lean":
            swapped = raw[name].replace("k : ℝ".encode(), "k : ℕ".encode())
            cases.append((verify_digests, ({**raw, name: swapped},), "SHA-256 " + name))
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

def finite_replay():
    def prime(p):
        return p > 1 and all(p % i for i in range(2, math.isqrt(p)+1))
    n = 33358410
    r = 3*(n-1).bit_length()
    m = n-r-2
    R = max(i for i in range(2, math.isqrt(m)+1) if (2*i)**5 <= m*m and prime(i))
    p = (m+R-1)//R
    while not prime(p):
        p += 1
    t = 1+math.isqrt(2*R-1)
    H, B = t+(R+t-2)//t, (p+t-1)//t+4*R
    k = H*p+(R-H)*B+1
    check((r,m,R,p,t,H,B,k) == (75,33358333,509,65537,32,48,4085,5028962), "parameters")
    q,s = divmod(R-1,t)
    e = [i+q+(i+s>=t) for i in range(t)]
    check(len(set(e)) == t and max(e) < H < R and sum(e) == R-1+math.comb(t,2), "grid")
    v = math.prod(y-x for x,y in combinations(e,2))
    coeff = math.factorial(R-1)*v*pow(math.prod(map(math.factorial,e)), -1, R) % R
    check(coeff == 104 and B-4*R+3 >= (p+t-1)//t+1 and k<m and m==R*p, "coefficient")
    scalar = m-k+(m+1)//2
    T = n-1+scalar
    check((scalar,T,3*T-7*n,T-7*n//3) == (45008538,78366947,1591971,530657), "clean margin")
    print(f"PASS primes {R} {p}, coefficient {coeff} mod {R}, scalar {scalar}, T {T}, 3T-7N {3*T-7*n}")
    check(sum(len(set(x))==4 for x in product(range(16), repeat=4)) == 43680, "distinct lists")
    good = sum(u!=v and min(u,v)>=2 for u,v in product(range(8), repeat=2))
    check(good*8*6*4**2 == 23040, "conditional path count")
    for N in (2**10, 2**16, 2**20, 10**9):
        for budget in (N,N*N,N**3):
            A = budget*(2*N+budget+2) + 3*N*N+4*N+3
            d = (32*A-1).bit_length()
            H, stop = 64*(d+1), (16*A+N-1)//N
            check((stop-1)*N < 16*A <= stop*N and 32*A <= 2**d < 64*A, "cutoff")
            check(H*(H+1)<=A and H*(N//2)>=5*N*(d+1) and stop*(N//2+1)>=8*A, "branch bill")
    check(46**25*2**28 < 100**25 < 70**25*2**13, "log margins")
    print("PASS 43680 tables, 23040 zero-mask paths, 12 shortened budgets, degree-12 margins")

def joint_replay():
    # Rank repair by direct image and kernel enumeration. No pivot data from Stage 1.
    def mul(a, b, mod=283):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a, b = a*2, b//2
            if a >= 1 << (mod.bit_length()-1):
                a ^= mod
        return r
    groups = []
    for l,(a,b) in enumerate([(3,7),(1,2),(15,5),(11,23)]):
        raw = [mul(x, a ^ mul(b,x)) for x in range(256)]
        ker = raw.index(0,1)
        bit = next(1<<j for j in range(8) if 1<<j not in raw)
        fixed = [y ^ (bit if x & (ker & -ker) else 0) for x,y in enumerate(raw)]
        check(len(set(fixed)) == 256, "repair")
        group = []
        for x,y in enumerate(fixed):
            if y.bit_count() <= 3:
                u,v = x%16,x//16
                f = (u & v).bit_count()%2 + 2*((u & mul(2,v,19)).bit_count()%2)
                group.append(x+256*(l^f))
        groups.append(group)
    counts = []
    for group in (groups[0],groups[3]):
        flags = [sum(((z & j).bit_count()%2)<<i for i,z in enumerate(group)) for j in range(1024)]
        hist = Counter()
        for x,y in combinations(range(1,1024),2):
            if y < x^y:
                a,b,c = (flags[j].bit_count() for j in (x,y,x^y))
                ab = (a+b-c)//2
                hist.update((ab,a-ab,b-ab,len(group)-a-b+ab))
        counts.append((hist.total(),min(hist)))
    check(counts == [(697004,5),(697004,6)], "joint flat count")
    pivots = {}
    for group in groups:
        for x in group:
            row = sum(1<<i for i in range(1024) if i.bit_count() <= 7 and x & i == i)
            while row and row.bit_length() in pivots:
                row ^= pivots[row.bit_length()]
            check(row, "interpolation dependence")
            pivots[row.bit_length()] = row
    check(len(pivots) == 372, "interpolation rank")
    print(f"PASS N=10 joint groups (flats, minimum hits) {counts}, rank {len(pivots)}")

def main():
    check(os.sched_getaffinity(0) == {1}, "run pinned to CPU 1")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track100*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md"]}
    verify_digests(raw)
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500, "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n) == (31, 154), "component count")
    finite_replay()
    joint_replay()
    print(f"PASS CPU 1, hashes 2/2 frozen + {len(raw)} pinned, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data, raw)} category-checked negative controls")

if __name__ == "__main__":
    main()
