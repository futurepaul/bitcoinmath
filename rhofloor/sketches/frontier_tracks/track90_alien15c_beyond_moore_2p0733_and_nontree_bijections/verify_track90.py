#!/usr/bin/env python3
"""Independent rational replays and a conservative source audit. No prover subprocess."""
import ast
from collections import Counter, namedtuple
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from itertools import combinations, product
from math import ceil, prod, comb, lcm, log2
from functools import cache, reduce
from operator import xor
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/alien_hunter_15c"
# Pinned to git 05966cdc8cdddff860831477f94c445ef7652a7e.
HASHES = {
    "ALIEN_HUNT_15C.md": "88634bf9021dddf5c08809c698d5b98057b69e29f89794928e12d4b6cd292002",
    "BEYOND_MOORE_NONTREE_PROOFS_15C.md": "aaf97ed218ab0cac5696ebde43cd69c69b202bc60c18136c585265d1cb03f570",
    "probe_alien15c.py": "55edd11fad5f51fddcc47f42b97b4c190d743e69f3c067dfa9896b0f375ecc07",
}
PUBLISHED = {
    "Track90.lean": "5125299a7ad9b49102b38b12a0b47535d6ae082e87ab51e26d08466b47e67610",
    "Track90Bridge.lean": "e521d6a697c5430c89e05c189936575481c24860636b33a183c3ee1ef5012ca7",
    "Track90Capacity.lean": "d296b293302c28b481c23f57a563392a1b08ce83f72de36f44370030dced4176",
    "Track90Ceilings.lean": "a698069abc55031be0a50781bfb91e566f45ae1f18362f4f69a980398f5e2a81",
    "Track90Charges.lean": "18d8a6c5c1d035f8faf63c1cfeff3874839396b10c15b2c81d2c0ee3a9b8d229",
    "Track90Code.lean": "7eb84020dc2e0ef97b42db50b784a31f3510c3e000e4d99566a086de57b242dc",
    "Track90Cosets.lean": "fba800d19847d244fbf729fd6f917dbc10ffbcc0356c6405b8257aea4399dc3a",
    "Track90Cube.lean": "79682018284cf056e8e8feb2de380e24fb9cc81a7a993ea0c0c927e33312a9cf",
    "Track90Directions.lean": "c8b3f34fee9c7f23c92d97fe4580eabaccffaff3a0a224668b6c540921b5caf9",
    "Track90Filtration.lean": "35f24edabbe502aaf673ed03848e95b4d9d5112236311de8383a6138645749dc",
    "Track90Forward.lean": "f17a6531ab2fb1a35e9393beb36c01ab6b2dfde7377f976fece893306a99c639",
    "Track90Four.lean": "b97141e9ecc6ed1c60527311c7688149c82f4a05d9cb5c9b12232e1ed19d73c2",
    "Track90Graph.lean": "1ae8833bf2a737e7593eeda8de6515fead3f50a23f16a6c70e338733e8fe506c",
    "Track90Inverse.lean": "872648ea303af71e07bd707eae15d50e8ca0da6dcb83fe24f375e2134f7ebf80",
    "Track90Layout.lean": "87046081e1c612ea848a6c995cedc4dc620023ea4b74c5326cbe83e102e89804",
    "Track90Limit.lean": "6d02f243a239fe031fc4f64bfa6559efe30c566ec13dddd0a9e3a4ef66c05f98",
    "Track90Log.lean": "bf7bce6a1fcd189bd3bf917dc7c12e6f572b85c3b363462f1cf2f3a20bc38d2e",
    "Track90Moore.lean": "cc33fad0bc81c54147f50692d405feaf75a3f39dec90c6b709da858d70fdd8f6",
    "Track90Packing.lean": "ccdc086163ab7e77eca6ea2ef63c2afe5cee70c5cb67d8bda708ea2a3f640f79",
    "Track90Parity.lean": "355d16a1ad6b898203064da9da0a33a1abc4b9290ddb9f74dd85173ce5e22967",
    "Track90Quotient.lean": "2b1f97cb7fa509be18f905415eafc192be86aacf7c04eb05c31854ce42013fc3",
    "Track90Rank.lean": "b3bf32523e2e31f9a917c84ba02971a32f7349127ecec544d8da40d46c9aeeab",
    "Track90Rates.lean": "e1dbffd1b22bbdcea59a3d521402971b4ec624fff196d9e45c786de45bf880e4",
    "Track90Ring.lean": "943afca0abe88e7b7eabb66a9452394ad8309e2165ab72dddd075153aa39c914",
    "Track90Rows.lean": "b8b73fb4a9de6ab482290d8ff45bf5e868a21297eebd1f40e88bac9e623ebb5a",
    "Track90Selector.lean": "e5f21e011cf32ee583f2d1a2c3e553dd49fa27d3af079f2d5fffd055bd820c68",
    "Track90Shear.lean": "09849c6c5b04a6d1c25f3277b1169b952610939d6e96d2406bb5f3845ad3799b",
    "Track90Small.lean": "5623561748fa697da7316e6e82f91d02af45f97eda125a6b6fb64d593f6ee419",
    "Track90Tables.lean": "246d32341dd8fd3913c1f46a7eb6af88c14a4661a06777903890c8d189adcfab",
    "Track90Window.lean": "23488f43dc72af3d1da3521fe7961f347f3bc69d8fb62a98136f9e72c1b8d1b4",
    "Audit.lean": "a9223cc7ae9887b5e6839e18995712c9deb4230b8d64d76d98dd0a0014a789c1",
    "BRIEF.md": "a453753d3d5d00f7fd4081e946882f63f3cbb2ae2bd6a4699db7b86239e1f911",
    "PROOF_DRAFT.md": "60ac269287c35f8b8905fd3eebafe3812c99d1d1f254918a3b83270861d7a9a6",
}
STATUS_PREFIX = "2f791aadbf8dc832a43a09c787337d939db2da14aa1ad29521b44993d6ec3d29"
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
MASTER = "Track90.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track90"
CAP = "track90_master_capstone"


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
        if re.search(r"\bif\s+$", body[:m.start()]):
            then = subblock_end(body, m.start(), True, stops=("then",), start=hi)
            if body.startswith("then", then):
                end = subblock_end(body, m.start(), stops=("else",), start=then+4)
                pattern(lo, hi, end, then+4)
            continue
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
        arrow = subblock_end(body, m.start(), stops=("=>", "↦", "|", ":="), start=m.end())
        if body.startswith(("=>", "↦"), arrow):
            end = subblock_end(body, m.start(), stops=("|",) if m[0] == "|" else (), start=arrow + (1 if body[arrow] == "↦" else 2))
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
        r"(?:∃!|[∀∃∑∏])\s*(" + GROUP + r")\s*(?:,|:|∈|≤|≥|<|>)",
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+RhoFloor\.Frontier\.(Track90\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track90."):
            if name.startswith(prefix):
                return available.get(name[len(prefix):])
        for prefix in prefixes:
            if prefix + name in available:
                return available[prefix + name]
        return None

    for m in re.finditer(r"(?<![.\w'₀-₉])" + NAME, body):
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


def inventory(files):
    entries, fields, visible = parse(files)
    names, umbrella = [], []
    for file, _, name, hidden, kind, _, _ in entries:
        if kind in ("theorem", "lemma") and not hidden:
            (umbrella if file == MASTER else names).append(name)
    check(umbrella == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track90\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track90\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in ["declRangeExt.find?", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected", "getTailPos?", "Parser.Term.doSeq.fn",
                   "counts.contains (m,total-num,num,total,pub,priv,pub+gen,hiddenInfo)",
                   "distinctNames.size == 749", "roots.size == 750", "expected.size == 125",
                   "ci.type == canonical.type", "ci.value? true == canonical.value? true"]:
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
    # Values are sets of possible declarations, instances and bound methods.
    # None keeps unknown alternatives alive when only some paths bind a name.
    empty, unknown = frozenset(), frozenset([None])
    reached, active, summaries = set(), set(), {}
    generators = {stack[-1] for n, stack in stacks.items() if isinstance(n, (ast.Yield, ast.YieldFrom))}
    jumps = {kind: [] for kind in (ast.Break, ast.Continue, ast.Return)}

    def join(*paths):
        keys = set().union(*paths)
        return {k: empty.union(*(p.get(k) or unknown for p in paths)) for k in keys}

    def methods(owner, name, state):
        if isinstance(owner, ast.ClassDef):
            return state.get((owner, name), unknown)
        if isinstance(owner, tuple) and owner[0] == "inst":
            if (owner, name) in state:
                return state[owner, name]
            return frozenset(("bound", f, owner) if isinstance(f, functions) and not f.decorator_list else f
                             for f in methods(owner[1], name, state))
        return unknown

    def invoke(values, state, execute=True):
        # Summarize lexical cells after every normal exit. Unknown alternatives
        # (including recursive calls in progress) preserve the incoming state.
        paths = []
        for value in values:
            path, receiver = state.copy(), None
            paths.append(path)
            if isinstance(value, tuple):
                _, value, receiver = value
            if not isinstance(value, (*functions, ast.Lambda)):
                continue
            reached.add(value)
            context = {k: v for k, v in state.items() if k[0] in stacks[value] or isinstance(k[0], (ast.ClassDef, tuple))}
            args = value.args.posonlyargs + value.args.args
            if receiver is not None and args:
                context[value, args[0].arg] = frozenset([receiver])
            key = value, frozenset(context.items())
            if value in active:
                continue
            if key not in summaries:
                active.add(value)
                saved, exits = jumps[ast.Return], []
                jumps[ast.Return] = exits
                if block([value.body] if isinstance(value, ast.Lambda) else value.body, context):
                    exits.append(context)
                jumps[ast.Return] = saved
                active.remove(value)
                summaries[key] = {k: v for k, v in join(*exits).items() if k[0] in stacks[value]
                                  or isinstance(k[0], (ast.ClassDef, tuple))}
            if execute and isinstance(value, ast.FunctionDef) and not value.decorator_list and value not in generators:
                path.update(summaries[key])
        if execute and paths:
            state.update(join(*paths))

    def pure(item):
        # A handler cannot observe a binding from before a pure prefix.
        if isinstance(item, (ast.Pass, ast.Break, ast.Continue)):
            return True
        if isinstance(item, ast.Return):
            return item.value is None or isinstance(item.value, ast.Constant)
        return (isinstance(item, ast.Assign) and isinstance(item.value, ast.Constant)
                and all(isinstance(t, ast.Name) for t in item.targets))

    def block(items, state, prefixes=None):
        for item in items:
            if prefixes is not None and not pure(item):
                prefixes.append(state.copy())
            result = step(item, state)
            if type(item) in jumps:
                jumps[type(item)].append(state.copy())
            if result is None or isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                return False
        return True

    def nonempty(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(
            not isinstance(x, ast.Starred) for x in expr.elts)

    def step(node, state, alias=False):
        if node is None:
            return empty
        stack = stacks[node]

        def slot(name):
            return resolve(stack, name), name

        def unpack(expr):
            if isinstance(expr, (ast.Tuple, ast.List)):
                return [unpack(e) for e in expr.elts]
            return step(expr, state, alias=True)

        def store(target, values=empty):
            if isinstance(target, (ast.Tuple, ast.List)):
                parts = values if isinstance(values, list) and len(values) == len(target.elts) else [empty]*len(target.elts)
                for part, value in zip(target.elts, parts):
                    store(part, value)
                return
            if isinstance(values, list):
                values = empty
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, ast.Attribute):
                owners = step(target.value, state)
                for obj in owners:
                    if obj is not None:
                        key = obj, target.attr
                        state[key] = values if len(owners) == 1 else methods(obj, target.attr, state) | values
            else:
                step(target, state)

        def merge(*paths):
            result = join(*paths)
            state.clear()
            state.update(result)
            return empty if paths else None

        def read(values):
            reached.update(v[1] if isinstance(v, tuple) and v[0] == "bound" else v for v in values)
            if not alias:
                invoke((v for v in values if not isinstance(v, tuple) or v[0] == "bound"), state, False)
            return values

        if isinstance(node, ast.Subscript) and isinstance(node.value, (ast.Tuple, ast.List)):
            items = unpack(node.value)
            step(node.slice, state)
            if isinstance(node.slice, ast.Constant) and isinstance(i := node.slice.value, int) and -len(items) <= i < len(items):
                return read(items[i]) if not isinstance(items[i], list) else empty
            return empty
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
                return read(empty.union(*(methods(obj, node.attr, state) for obj in owners)))
            store(node)
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            block([*node.args, *node.keywords], state)
            results, paths = set(), []
            for obj in callee:
                path = state.copy()
                paths.append(path)
                if isinstance(obj, ast.ClassDef):
                    inst = ("inst", obj, node)
                    results.add(inst)
                    invoke([("bound", fn, obj) for fn in methods(obj, "__new__", path)], path)
                    invoke(methods(inst, "__init__", path), path)
                else:
                    results.add(None)
                    invoke(methods(obj, "__call__", path) if isinstance(obj, tuple) and obj[0] == "inst" else [obj], path)
            if paths:
                merge(*paths)
            return frozenset(results)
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
                values = unpack(node.value) if isinstance(node, ast.Assign) else step(node.value, state, alias=True)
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
        elif isinstance(node, ast.IfExp):
            step(node.test, state)
            left = state.copy()
            a, b = step(node.body, left, alias), step(node.orelse, state, alias)
            merge(left, state)
            return (a or unknown) | (b or unknown)
        elif isinstance(node, ast.If):
            step(node.test, state)
            paths = []
            for arm in (node.body, node.orelse):
                path = state.copy()
                if block(arm, path):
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
            guaranteed = not loop and nonempty(node.iter)
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop:
                    step(node.target, path)
                saved = jumps.copy()
                jumps.update({ast.Break: exits, ast.Continue: back})
                if block(node.body, path):
                    back.append(path)
                jumps.update(saved)
                if not back:
                    break
                path = join(*back)
                if loop:
                    step(node.test, path)
                combined = join(state, path)
                if combined == state:
                    break
                merge(combined)
            if guaranteed:
                merge(*back)
            infinite = loop and isinstance(node.test, ast.Constant) and node.test.value
            if not infinite and (back or not guaranteed) and block(node.orelse, state):
                exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            # Delay abrupt transfers until the final suite completes normally.
            saved = jumps.copy()
            jumps.update({kind: [] for kind in saved})
            prefixes, normal, paths = [], state.copy(), []
            if block(node.body, normal, prefixes) and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers:
                if not prefixes:
                    break
                path = join(*prefixes)
                step(handler.type, path)
                if handler.name:
                    path[slot(handler.name)] = empty
                if block(handler.body, path):
                    if handler.name:
                        path[slot(handler.name)] = empty
                    paths.append(path)
            pending = jumps.copy()
            jumps.update(saved)
            for kind, transfers in pending.items():
                for path in transfers:
                    if block(node.finalbody, path):
                        jumps[kind].append(path)
            if prefixes and node.finalbody:
                block(node.finalbody, join(*prefixes))
            return merge(*(path for path in paths if block(node.finalbody, path)))
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths = []
            for case in node.cases:
                path = state.copy()
                step(case.pattern, path)
                step(case.guard, path)
                certain = isinstance(case.pattern, ast.MatchAs) and not case.pattern.pattern
                if case.guard:
                    if certain:
                        merge(path)
                    else:
                        merge(state, path)
                if not (isinstance(case.guard, ast.Constant) and not case.guard.value) and block(case.body, path):
                    paths.append(path)
                if not case.guard and certain:
                    break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            step(node.generators[0].iter, state)
            path, paths = state.copy(), []
            for i, gen in enumerate(node.generators):
                if i:
                    step(gen.iter, path)
                if not nonempty(gen.iter) or isinstance(node, ast.GeneratorExp):
                    paths.append(path.copy())
                step(gen.target, path)
                for cond in gen.ifs:
                    step(cond, path)
                    paths.append(path.copy())
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            merge(path, *paths)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                state[slot(node.name)] = empty
            if isinstance(node, ast.MatchMapping) and node.rest:
                state[slot(node.rest)] = empty
            if not block(ast.iter_child_nodes(node), state):
                return None
        return empty

    block(tree.body, {})
    unused = [fn.name for fn in declarations if fn not in reached]
    check(not unused, f"unused Python function {unused}")


def python_controls(cases):
    source = Path(__file__).read_text()
    for name, site, indent in [("message", "def check(", ""), ("prod", "from math import " "ceil, prod", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{indent}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    for alias in ["reset()", "r = reset; r()"]:
        for body in ["dead = 1", "if flag: dead = 1; return\n    dead = 2",
                     "try: return\n    finally: dead = 1"]:
            reset = "def reset():\n    global dead\n    " + body + "\n" + alias + "\n_ = dead"
            nested = "def outer():\n    " + (dead + reset.replace("global", "nonlocal")).replace("\n", "\n    ")
            for src in [dead + reset, nested + "\nouter()"]:
                cases.append((python_inventory, (src,), "unused Python function ['dead']"))
    cls = "class C:\n    def dead(self): pass\n"
    for target in ["D, = (C,)", "[D] = [C]", "(E, (D,)) = (1, (C,))", "D = (C,)[0]",
                   "old = C; C, D = 1, C; C = old"]:
        cases.append((python_inventory, (cls + target + "\nD.dead = 1\n_ = C.dead",), "unused Python function ['dead']"))
    for body in ["C.dead = 1; C().dead()", "obj = C(); C.dead = 1; obj.dead()", "obj = C(); obj.dead = 1; obj.dead()"]:
        cases.append((python_inventory, (cls + body,), "unused Python function ['dead']"))
    for body in [
        "[(dead := 1) for _ in (0,)]\n_ = dead", "[i for i in (1,) if (dead := i)]\n_ = dead",
        "match 1:\n    case _ if (dead := 0): pass\n    case _: pass\n_ = dead",
        "match 1:\n    case dead if False: pass\n    case _: pass\n_ = dead",
        "try:\n    dead = 1\n    raise ValueError\nexcept ValueError:\n    _ = dead",
        "while True:\n    try: break\n    finally: dead = 1\n_ = dead",
        "for i in (1,):\n    try: continue\n    finally: dead = 1\n_ = dead",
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
        "class C:\n    def f(self): pass\nD, = (C,)\nD.f()",
        "class C:\n    def live(self): pass\nC().live()",
        "class C:\n    def live(self): pass\nobj = C(); obj.live()",
        "class C:\n    def live(self): pass\nobj = C(); obj.live = 1; C.live",
        "class C:\n    def __new__(cls): return object.__new__(cls)\n    def __init__(self): self.f()\n"
        "    def f(self): pass\n    def __call__(self): self.g()\n    def g(self): pass\nC()()",
        "def outer():\n    def dead(): pass\n    def reset():\n        nonlocal dead\n"
        "        if flag: return\n        dead = 1\n    r = reset; r(); dead\nouter()",
        dead + "@deco\ndef reset():\n    global dead\n    dead = 1\nreset(); dead",
        dead + "def reset():\n    global dead\n    if flag: return\n    dead = 1\nreset(); dead",
        dead + "def reset():\n    global dead\n    dead = 1\n    yield\nreset(); dead",
        dead + "def reset():\n    global dead\n    dead = 1\nr = reset if flag else other\nr(); dead",
        dead + "def reset():\n    global dead\n    dead = 1\nif flag: r = reset\nr(); dead",
        dead + "[(dead := 1) for _ in ()]\n_ = dead", dead + "[(dead := 1) for _ in xs]\n_ = dead",
        dead + "match 1:\n    case [dead] if False: pass\n    case _: pass\n_ = dead",
        dead + "try:\n    work()\n    dead = 1\n    raise ValueError\nexcept ValueError:\n    _ = dead",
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
    a, b = "Track90A.lean", "Track90B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track90"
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
        tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl",
                      "public proof coverage"))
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
    for k in ["def", "lemma", "theorem", "abbrev", "opaque", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        "(h : True ∧ True) : True := by\n  rcases h with ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => exact dead",
        "(n : Nat) : True := by\n  cases n\n  case zero => trivial\n  case\n    succ dead => have : dead = dead := rfl; trivial",
        ": ∃!\n    (dead : Nat), dead = 0 := ⟨0, rfl, fun _ h => h⟩",
        ": True → True := fun\n    dead ↦ dead",
        ": True → True := by\n  intro\n    dead\n  exact dead",
        ": True → True → True := by\n  intro a\n    dead\n  exact dead",
        ": ∃!\n    dead : Nat, dead = 0 := ⟨0, rfl, fun _ h => h⟩",
        ": True → True := fun dead ↦ dead",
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
        "(v : Box) := (fun (v : Other) ↦ v.dead) h",
        "(x : Box) (v : Option Other) := if let some x := v then x.dead else trivial",
        "(x : Box) (v : Option Other) := match v with | some x => x.dead | none => trivial",
        "(x : Box) := let ⟨x, _⟩ := h; x.dead",
        "(x : Box) := have ⟨x, _⟩ := h; x.dead",
        "(v : Box) := (fun v => v.dead) h",
        "(s : Box) (v : Other) := v.dead",
    ]:
        tests.append((a, method + "private theorem fake " + body, "unused declarations ['Box.dead']"))
    for body in [":= (fun (v : Box) ↦ v.dead) h", "(x : Box) := if let some x := v then 0 else x.dead",
                 "(v : Box) := v.dead", ":= (fun (v : Box) => v.dead) h",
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
    orphan = fixture[AUDIT].replace("run_cmd do", "private opaque orphan : Nat := 23\nrun_cmd do")
    cases.append((inventory, ({**fixture, AUDIT: orphan},), "unused declarations ['orphan']"))
    audit = fixture[AUDIT].replace("def main", decl + "def main")
    for header in ["rcases h with ⟨\n      dead, _⟩", "cases h\n    case intro\n      dead _ =>"]:
        probe = "  let _ : True ∧ True → True := by\n    intro h\n    " + header
        probe += (" " if header.endswith("=>") else "\n    ") + "exact dead\n"
        changed = audit.replace("  Lean.initSearchPath", probe + "  Lean.initSearchPath")
        cases.append((inventory, ({**fixture, AUDIT: changed},), "unused declarations ['dead']"))
    inventory({**fixture, AUDIT: fixture[AUDIT] + "/- nested /- comment -/ -/\n-- done"})
    inline = re.sub(r"private def cap := [^\n]*\n", "", fixture[AUDIT])
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track90.track90_master_capstone", inline)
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
                   "distinctNames.insert n", "env.checked.get.constants",
                   "counts.contains (m,total-num,num,total,pub,priv,pub+gen,hiddenInfo)",
                   "distinctNames.size == 749", "roots.size == 750", "expected.size == 125",
                   "ci.type == canonical.type", "ci.value? true == canonical.value? true"]:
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


def log_lt(limit, terms):
    denominator = lcm(limit.denominator, *(a.denominator for a, _ in terms))
    value = prod(b ** int(denominator * a) for a, b in terms)
    check(value < F(2) ** int(denominator * limit), "integer log certificate")


def entropy_terms(p, multiplier=1):
    return [(multiplier * z, 1/z) for z in [p, 1-p]]


def rates():
    # Independent polynomial recurrence, coefficients up to weight k+1.
    k = 204
    a = [1] + [0]*(k+1)
    for w in [1]*(k+1) + [2]*(k-1):
        for i in range(k+1, w-1, -1):
            a[i] += a[i-w]
    rows = sum(a)-1
    check(rows == sum(comb(k+1, i)*comb(k-1, j) for i in range(k+2)
                      for j in range((k+1-i)//2+1))-1, "Moore list")
    check(comb(512, 112) < 512*rows <= comb(512, 113), "row budget")
    check(F(1024+k-113-2, 512) == F(1113, 512) > F("2.160964"), "row price")
    check(F(41, 400)-F(73, 2500) == F("0.0733"), "gain")
    log_lt(F(".997"), entropy_terms(F(".46")))
    pilot = F(".165")
    log_lt(F(".669"), entropy_terms(pilot))
    for p in [pilot, 2*pilot]:
        log_lt(2*p-1, entropy_terms((F(".416")-p)/(1-p), p-1))
    for x, y, f, z, t, gain in [
        (".056", ".016", "4.5", "0", "0", ".04"),
        (".061", ".0167", "4.01", ".026", "0", ".0443"),
        (".088", ".0265", "0", ".028", "0", ".0615"),
        (".1025", ".0292", "0", ".0283", ".0693", ".0733"),
    ]:
        x, y, f, z, t = map(F, (x, y, f, z, t))
        check(x-y == F(gain), "packing rate")
        b = F(".6573") if t else F(1)
        log_lt(F(0), [(x, (1+b)*(1+b*b)/b)] + entropy_terms(y, -1))
        free = 2*(x+y)
        m = 1-free-((f+1)*x if f else F(".0001"))
        log_lt(m-2*y, entropy_terms(x)+entropy_terms(y))
        log_lt(m-2*x, entropy_terms(x))
        if not z:
            log_lt(m-4*x, entropy_terms(x))
        elif f:
            log_lt(m-2*x, [(m, 1+4*z), (1-m, 1+z), (-x, z)])
        else:
            price = (1+t/z)*(1+t*t/z)/t if t else 4/z
            log_lt(m, [(1, 1+4*z), (-free, 1+2*z), (x, price)])
            check(x < F(".995")*pilot*(1-free-x), "core decoding")
    lo, hi = 0.5, 1.
    for _ in range(55):
        b = (lo+hi)/2
        if b*b*(1+2*b) < 1:
            lo = b
        else:
            hi = b
    c = log2((1+b)*(1+b*b)/b)
    check(1.85228597 < c < 1.85228602 and .1904163 < log2(1+2**-c)/c < .1904165,
          "limiting exponent")
    print(f"PASS rows(204) {rows}, 1113/512, exponent {c:.9f}, four packing gains through 733/10000")


def field(x, y, polynomial):
    raw = reduce(xor, (x << i for i in range(y.bit_length()) if y >> i & 1), 0)
    while raw.bit_length() >= polynomial.bit_length():
        raw ^= polynomial << (raw.bit_length()-polynomial.bit_length())
    return raw


def rank(values):
    pivots = {}
    for x in values:
        while x:
            bit = x & -x
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return len(pivots)


def detector():
    @cache
    def moore(columns):
        if not columns:
            return 1
        # Delete one element of the first row, then square the smaller determinant.
        total = 0
        for i, v in enumerate(columns):
            m = moore(columns[:i]+columns[i+1:])
            total ^= field(v, field(m, m, 283), 283)
        return total
    kept = [r for r in combinations(range(8), 5) if sum(1+(i >= 5) for i in r) <= 5]
    check(kept == [tuple(range(5))], "degree five row")
    columns = [moore(v) for v in combinations([1 << i for i in range(8)], 5)]
    check(all(columns) and len(columns) == 56 and rank(columns) == 8, "Moore kernel")
    print("PASS Moore rank 8/56, nullity 48, all 56 columns active")


def rings():
    for s in range(2, 9):
        for twist in range(1+(s >= 3)):
            seen, differences = set(), []
            for x in range(1 << s):
                cell = []
                for u in range(1 << (s-1)):
                    a = u ^ (twist & x & (x >> 2))
                    control = a + (((s+1+a.bit_count()) % 2) << (s-1))
                    y = x ^ (control & ((x >> 1) + ((x & 1) << (s-1))))
                    cell.append((y << (s-1)) | a)
                seen.update(cell)
                differences.extend(v ^ cell[0] for v in cell)
                check(rank(v ^ cell[0] for v in cell) == s-1, "graph cell")
            check(rank(differences) == 2*s-1 and len(seen) == 1 << (2*s-1), "ring normal")
    print("PASS rings s=2..8 and shears s=3..8, bijective with zero common nonzero normals")


def closure(basis):
    values = {0}
    for v in basis:
        values |= {x ^ v for x in values}
    return values


def cubing():
    forward = [field(i, field(i, i, 37), 37) for i in range(32)]
    check(sorted(forward) == list(range(32)), "cube bijection")
    inverse = [forward.index(i) for i in range(32)]
    lin = [sum(((m & x).bit_count() % 2) << x for x in range(32)) for m in range(32)]

    def normalize(v):
        return v ^ lin[sum(((v >> (1 << i)) & 1) << i for i in range(5))]

    def coordinates(values):
        return [normalize(sum(((v >> i) & 1) << x for x, v in enumerate(values))) for i in range(5)]

    def products(w):
        return {normalize(x & y) for x, y in combinations(w, 2)}

    def saturate(space):
        reached = {0}
        while True:
            wires = [x ^ y for x in reached for y in lin]
            new = (space & products(wires))-reached
            if not new:
                return len(reached)
            for v in new:
                reached |= {x ^ v for x in reached}

    Fwd = coordinates(forward)
    U = closure(Fwd)
    blades = products(lin)-{0}
    reps = {min(x ^ g for x in U) for g in blades}
    check((len(U), len(blades), len(reps)) == (32, 155, 31) and 0 not in reps, "cosets")
    check(all(saturate(closure(Fwd+[v])) == 32 for v in reps), "six-gate obstruction")
    check(saturate(closure(Fwd+[3947520, 5921280])) == 128, "seven gates")
    Inv = coordinates(inverse)
    h = Inv[0]
    check(len(closure(Inv)) == 32, "inverse output rank")
    orbit = {normalize(sum((inverse[field(i, a, 37)] & 1) << i for i in range(32))) for a in range(1, 32)}
    check(orbit == closure(Inv)-{0}, "inverse scaling")
    for g in blades:
        wires = lin + [x ^ g for x in lin]
        # A second direction can be reduced by the first. Expand the final
        # product after removing its square, leaving at most one copy of b.
        second = {min(x, x ^ g) for x in products(wires)}
        check(not any(min(h ^ b, h ^ b ^ g) in second for b in second), "parallel third gate")
        for x in wires:
            targets = {h ^ normalize(x & y) ^ t for y in wires for t in (0, g)}
            check(all((x & b) not in targets and (b ^ (x & b)) not in targets for b in second),
                  "serial third gate")
    a, b = 178260640, 3723379848
    check({a, b, h ^ b ^ ((a ^ b) & lin[22])} <= blades, "four-gate witness")
    print("PASS cube5 155 products, 31 six-spaces excluded, seven achieved, 31 scalar inverse costs 4, vector >=8")


def publication():
    library = sorted(FRONT.glob("Track90*.lean"))
    paths = library + [HERE/name for name in (AUDIT, "BRIEF.md", "PROOF_DRAFT.md")]
    check({p.name for p in paths} == PUBLISHED.keys(), "publication inventory")
    for path in paths:
        check(sha256(path.read_bytes()).hexdigest() == PUBLISHED[path.name], "SHA-256 changed " + path.name)
    brief, draft = (p.read_text() for p in paths[-2:])
    queries, output = brief.split("```text\n")
    components = draft.split("```text\n")[1].removesuffix("```\n")
    names = re.findall(r"^#check @(\S+)$", queries, re.M)
    printed = re.findall(r"^@?(RhoFloor\.Track90\.\w+) :", components, re.M)
    check(names == printed + [PRE + "." + CAP] and len(set(printed)) == len(printed) == 125, "signature list")
    check(output.startswith(components + names[-1] + " : ") and "cubePerm = 7 ∧" in components, "published statements")
    status = HERE/"TRACK90_LEAN_STATUS.md"
    prefix, captured = status.read_bytes().split(b"### Independent `verify_track90.py`\n\n```text\n")
    check(sha256(prefix).hexdigest() == STATUS_PREFIX, "status build and audit records")
    check(b"unused Python functions 0\n" in captured and b"unused 0\n" in captured, "recorded unused counts")
    for path in [*paths, status, Path(__file__)]:
        check(f"| {path.name} | {len(path.read_bytes().splitlines())} |".encode() in prefix, "recorded LOC " + path.name)
    return captured


def main():
    check(os.sched_getaffinity(0) == {3}, "run pinned to CPU 3")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    files = {p.name: p.read_text() for p in [*FRONT.glob("Track90*.lean"), HERE/AUDIT]}
    for path in HERE.iterdir():
        if path.suffix in {".lean", ".py", ".md"}:
            check(len(path.read_text().splitlines()) < 1500, "LOC " + path.name)
            check(URI not in path.read_text().lower(), "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (31, 125, 107), "inventory totals")
    print(f"PASS CPU 3, base commit hashes 3/3, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print("PASS SHA-256 for 30 library sources, Audit and both publications, matching signatures and status records")
    print("NOTE original digest list matches 2/3, probe pinned to git 05966cdc8cdddff860831477f94c445ef7652a7e")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data)} category-checked negative controls")
    rates()
    detector()
    rings()
    cubing()


if __name__ == "__main__":
    recorded = publication()
    with redirect_stdout(StringIO()) as live:
        main()
    check(recorded == live.getvalue().encode() + b"```\n", "recorded verifier stdout")
    print(live.getvalue(), end="")
