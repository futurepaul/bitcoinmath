#!/usr/bin/env python3
"""Track 93. The scope, source and reachability checks extend the Track 92 verifier.
No Lean, optimizer, imported probe, or subprocess is involved.
"""
import ast
from collections import Counter, namedtuple
from fractions import Fraction as F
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
STAGE = ROOT / "sketches/blueprints/leap_16e_blind_permutation"
HASHES = {
    "LEAP_REPORT.md": "6aabcdedb42880219178f4c1e865bddaf3bc6147914d156e5c29559780115ff4",
    "probe_leap16e.py": "d76db2a843be4c166b9587f208f661aeaeb52394e2ad378d8d7d057631a32fa3",
}
DIGESTS = {
    "Track93.lean": "5c1004f069d38dbec44d698255593f62ae930b7926566c3da93c32f961c55681",
    "Track93Assembly.lean": "e74faad59d74f81d24ab2c7a2e2a567c412fc67b4cb8107f39e9ed5a1b228b65",
    "Track93Calibration.lean": "52d7c949e961f630b28bec4207643c758da3fcad859e012c5c2b26fde3056f25",
    "Track93Collision.lean": "4dac5d55ed4ab3e76891e0ca0f9159d7611251095a229782b31bc65683b5b23d",
    "Track93Construction.lean": "00b7bcd9260dea22c8c13c7e62f452c7d0184a14fc1388deb5c1f278d1dfd923",
    "Track93Cycles.lean": "7fd2d83cd761ef5f64d9b96410479819757e73c1701f67dc74e8c0a56f61605a",
    "Track93DetectEight.lean": "8718eccdb66c325143cbec9c19a3ea042319e2796e7879f9886ccdc3494e616e",
    "Track93Draws.lean": "09061df61d4d985ff5d18095a472f9ea8824f2584e8b4d62ffcd785505f45892",
    "Track93Eight.lean": "4103f8a9f29aa1b98ae0f9b27b967160ccda23c6bb6a5a1e648cc90e0f1e324c",
    "Track93Energy.lean": "45cae7f99769d9c6de82ea6c43978eb4883a1fd25666b26c1b70239f2f3ff8dc",
    "Track93Entropy.lean": "e4b46c61f8b023c990c04e559a40d63603fce5382980664af73bba040b31b5b3",
    "Track93Events.lean": "c6aa89926f4d93a2b1832bd3b1574c538d0a68357305132a6c8036bbecdfe658",
    "Track93Failure.lean": "a44cc27dc7667b6e5fd7ca2de2f7dd3e084c0a235a30baf108b41e8ddcc07059",
    "Track93Fixed.lean": "393f0212b959bbc78544d4aaadf86dd4f62aeebb9a0f6b21c32b2115bdd4725a",
    "Track93Geometry.lean": "215cae8f9d30828dc01dc0848bbb9946253970bd6e7b6e9e0a916d5d94554569",
    "Track93Greedy.lean": "849b54c1ea820460c2bbba081b75ff3bd4855883643504d1ee924f71a092a961",
    "Track93Isolation.lean": "c05d1c7350883e039f4cc753be8f37cd87e73bc25a34ed11a874e915480575ad",
    "Track93Log.lean": "c1c75f22edc5d12df3afc86bcbf5d03c9ed950d68f915fbb30fa6535b3ab8407",
    "Track93Matching.lean": "2d87cb4bc569419262e21493ec9e47eab7e03c8311e72b022581d471e7988fa5",
    "Track93Matrix.lean": "d677001dcef793dbe29dee32ed78d33d4f74273a7f74c4eff1342c3ec21b6dad",
    "Track93Means.lean": "7ad1fc9708a87480a62769177adabece2c87d2f60038a0317603f4bf34cc4422",
    "Track93Pairs.lean": "dae800a460e0974481ef13093b22b2f6e7d7a35c5c0b6c86403304687dfdfbd1",
    "Track93Projection.lean": "ce011e86a78b15262685e6e6b6fd3e8c02f6835e03a642679adefb47c2fab400",
    "Track93Ramsey.lean": "44b713b682f65a0fce2adc252fe75fb59f54c8f9c384d31a64df7c57444d98c7",
    "Track93Rank.lean": "f70ef3dc241d7030c0254253abd58e3ec38378653d756660d96e53e0a6262787",
    "Track93Rates.lean": "7412cd7a876e1ebe581053a4190546ab0209f76fa65e5245a0a32b7a42e146ca",
    "Track93Readings.lean": "88ee7c08b71dc6012a8433c173c0b15b128daa2e6b1f064735e40a19f7050975",
    "Track93Retained.lean": "7b685f2cf33242c172d1b29be9b944bea4671bc0e1e9b52971458cc83122cf00",
    "Track93Risk.lean": "8b0af43b2425bd5ea0566d4c988ee20f6e8ed9b34d6693f7ed3f2de549259fd0",
    "Track93Rows.lean": "0689373f9bb36a79916cf35c3a4d30ee0a82e7dd62144d1577983f107c321dc9",
    "Track93Savings.lean": "ebd7537d9165e106fdfb59ad1d5386d199843ff0b4e88d5a73c590b2273c833d",
    "Track93Selection.lean": "a0f6c8fd37a16be9379def3fc32313d831b8b83a6e99112de2d3247bb45b964b",
    "Track93Simplex.lean": "d730e5d2bf7e5d052d3476fe00a61e8293e605e565e4920b482cc3e9686ed692",
    "Track93Slope.lean": "047a3076546f927d207d550b8c84ae96db85e5df8c392a0f77f40e36413f3934",
    "Track93Syndrome.lean": "1ece9a65052c84f13a68f6d596779964ad45d65a632af7cba3ccf8a60c73cdd5",
    "Track93Table.lean": "d220873ed151deb46448296a0329ab259ba79692a73593b367976b77a72e3543",
    "Track93Tail.lean": "f19fae3f672f3f05651baed8d57f5e91ab1821cf9f15a3595600a79adeefcb81",
    "Track93Tiles.lean": "066e72b70d686ac060a16f466f46ba6bd0a9dccd3a7e464209fbc8ad869a215b",
    "Track93Uniform.lean": "6de1d1aa46c9cc89c78e860822a951b9414bd43842ca59856b30e175bc9571a8",
    "Audit.lean": "76055c914c18064cdd74e676834188cf55feb1745682f5b037ef67e4324a3c7f",
    "BRIEF.md": "e06426849f4fd535b2006cd3b5e3289b18bffb2a2bcf11c59c955334281b9ab1",
    "PROOF_DRAFT.md": "8613d032d44d978fb282c6f6dd8bbc8c98a5c0a5c434e18dcbd4ff8716a3e51a",
    "TRACK93_LEAN_STATUS.md": "960010beaa0289072e6b3cbb5b3db2c2ccc3869ddbf96a488fffc8138a834b82",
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
    string = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
    while pos < len(text):
        pair, c = text[pos:pos+2], text[pos]
        literal = False
        if pair == "/-" or (depth and pair == "-/"):
            depth += 1 if pair == "/-" else -1
            end = pos + 2
        elif depth:
            end = pos + 1
        elif pair == "--":
            end = text.find("\n", pos)
            end = len(text) if end < 0 else end
        elif c == "«" or pair == "''":  # escaped identifier or set image notation
            pos = pos + 2 if pair == "''" else text.find("»", pos + 1) + 1
            check(pos, "unclosed identifier")
            continue
        elif c == '"' or c == "'" and (not pos or not (text[pos-1].isalnum() or text[pos-1] in "_'!?»")):
            literal = (string if c == '"' else CHAR).match(text, pos)
            check(literal, "malformed literal")
            end = literal.end()
        else:
            pos += 1
            continue
        out[pos:end] = re.sub(r"[^\n]", " ", text[pos:end])
        if mark_literals and literal:
            out[pos] = "!"
        pos = end
    check(not depth, "comment nesting")
    return "".join(out)

GROUP = IDENT + r"(?:\s+" + IDENT + r")*"
TYPED = re.compile(r"[(\{⦃]\s*(" + GROUP + r")\s*:\s*(?![=])(" + NAME + r")")
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\b")
MASTER, AUDIT = "Track93.lean", "Audit.lean"
PRE, CAP = "RhoFloor.Track93", "track93_master_capstone"

@lru_cache(maxsize=384)
def strip_attrs(text):
    # Keep offsets and newlines. An escaped identifier can itself contain brackets.
    out = list(text)
    depth = 0
    for m in re.finditer(r"«[^»]+»|@\[|\[|\]|.", text):
        t = m[0]
        if depth or t == "@[":
            out[m.start():m.end()] = " " * len(t)
            depth += (t in ("@[", "[")) - (t == "]")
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
        depth += (t in OPEN) - (t in CLOSE)
        if not depth and t not in CLOSE and not t.startswith("«"):
            return m.start()
    return len(text)

def subblock_end(text, pos, strict_less=False, stops=(), start=None):
    """Bound a tactic or expression by its brackets, separators and indentation."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = 0
    for i in range(pos if start is None else start, len(text)):
        c = text[i]
        if not depth:
            if c in CLOSE or text.startswith(stops, i) or (not strict_less and text.startswith((";", " in "), i)):
                return i
            if c == "\n" and (m := re.compile(r"[ \t]*(?=[^ \t\n])").match(text, i+1)):
                if len(m[0]) < indent + (not strict_less):
                    return i
        depth += (c in OPEN) - (c in CLOSE)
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
        if m[1] == "let" and re.search(r"\bif\s*$", body[:m.start()]):
            then = re.compile(r"\bthen\b").search(body, hi, end)
            if then:
                otherwise = re.compile(r"\belse\b").search(body, then.end(), end)
                pattern(lo, hi, otherwise.start() if otherwise else end, then.end())
                continue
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
    return next((ty for start, end, name, ty in reversed(events) if name == var and start <= pos < end), False)

def parse(files):
    entries, imports, fields = [], {}, {}
    for file, raw in sorted(files.items()):
        check(len(raw.splitlines()) < 1500, "LOC " + file)
        check(URI not in raw.lower(), "URL " + file)
        check(not any(s in raw.lower() for s in FORBIDDEN), "banned " + file)
        text = flatten(strip_attrs(clean(raw)))
        text = re.sub(r"(?m)^attribute \[local instance\] ", "", text)
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track93\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track93."):
            if name.startswith(prefix):
                return available.get(name[len(prefix):])
        return next((available[p + name] for p in prefixes if p + name in available), None)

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

AUDIT_MARKERS = ["let signature := fmt.pretty 120", "signature == entry", "signatures true", "signatures false",
                   "hash (entry, reprStr (n, ci.levelParams, ci.type)) == digest", "some (.opaqueInfo _)",
                   "usedDefinitions env pool", "declRangeExt.find?",
                   "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "Parser.whitespace.run", "input.atEnd endState.pos",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    names, umbrella = [], []
    for file, _, name, hidden, kind, _, _ in entries:
        if kind in ("theorem", "lemma") and not hidden:
            (umbrella if file == MASTER else names).append(name)
    check(umbrella == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track93\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track93\s*$", cap),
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

    def integer_expr(expr):
        return all(isinstance(n, (ast.BinOp, ast.Add, ast.Sub, ast.Mult)) or
                   isinstance(n, ast.Constant) and type(n.value) is int for n in ast.walk(expr))

    def block(items, state, errors=None):
        for item in items:
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and isinstance(item.value, (ast.Constant, type(None)))
                pure |= isinstance(item, ast.Assign) and (isinstance(item.value, ast.Constant) or integer_expr(item.value)) and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure:
                    errors.append(state.copy())
            if step(item, state) is None:
                return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True

    def attribute(owner, name, state, seen=()):
        instance = isinstance(owner, tuple) and owner[0] == "inst"
        cls = owner[1] if instance else owner
        if not isinstance(cls, ast.ClassDef):
            return unknown
        values = state.get((cls, name))
        if values is None and cls not in seen:
            for base in cls.bases:
                owners = state.get((cls, base), ())
                values = frozenset().union(*(attribute(b, name, state, (*seen, cls)) for b in owners))
                if values - unknown:
                    break
        values = values or unknown
        if not instance:
            return values
        methods = frozenset(("bound", fn, owner) if isinstance(fn, functions) and not fn.decorator_list else fn
                            for fn in values)
        shadow = state.get((owner, name), frozenset([absent]))
        return (shadow - {absent}) | methods if absent in shadow else shadow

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
                positional = fn.args.posonlyargs + fn.args.args
                actual = (frozenset([value[2]]), *args) if isinstance(value, tuple) else args
                supplied = {p.arg: arg for p, arg in zip(positional, actual)} | dict(keywords)
                for p in positional + fn.args.kwonlyargs:
                    context[fn, p.arg] = supplied.get(p.arg, state.get((("default", fn), p.arg), unknown))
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
                    merged = join(*exits)
                    cache[key] = merged.get((fn, None), unknown), {k: v for k, v in merged.items() if k[0] is not fn}
                if isinstance(fn, ast.FunctionDef) and not fn.decorator_list and fn not in generators:
                    path.update(cache[key][1])
                results.update(cache[key][0])
        state.update(join(*paths))
        return frozenset(results) or unknown

    def truth(expr):
        return bool(expr.value) if isinstance(expr, ast.Constant) else None

    def literal_items(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(not isinstance(e, ast.Starred) for e in expr.elts)

    def element(values, i):
        return frozenset().union(*(v[1][i] if isinstance(v, tuple) and v[0] == "seq"
                                  and -len(v[1]) <= i < len(v[1]) else unknown for v in values))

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
                # Prefix indices count from the left, suffix indices from the right.
                offset = 0
                for i, child in enumerate(target.elts):
                    if isinstance(child, ast.Starred):
                        offset = len(target.elts)
                        stop = i + 1 - offset or None
                        store(child.value, frozenset(("seq", v[1][i:stop], v[2]) if isinstance(v, tuple)
                                                     and v[0] == "seq" else None for v in values))
                    else:
                        store(child, element(values, i - offset))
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
                # Widen self-nesting sequences so loop iteration converges.
                sites = frozenset().union(*(v[2] for group in items for v in group if isinstance(v, tuple) and v[0] == "seq"))
                return unknown if node in sites else frozenset([("seq", items, sites | {node})])
            store(node)
        elif isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and type(node.slice.value) is int:
            return read(element(step(node.value, state, True), node.slice.value))
        elif isinstance(node, ast.Attribute):
            if isinstance(node.ctx, ast.Load):
                owners = step(node.value, state)
                return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
            store(node)
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            args = tuple(step(arg, state) for arg in node.args)
            keywords = {kw.arg: step(kw.value, state) for kw in node.keywords}
            return invoke(callee, state, node, args, keywords)
        elif isinstance(node, ast.Return):
            state[stack[-1], None] = step(node.value, state)
        elif isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            # Evaluate defaults and bases once, in the defining scope.
            header = {item: step(item, state) for item in headers[node]}
            if isinstance(node, (*functions, ast.Lambda)):
                a = node.args
                params, defaults = a.posonlyargs + a.args + a.kwonlyargs, a.defaults + a.kw_defaults
                for p, default in zip(reversed(params), reversed(defaults)):
                    if default is not None:
                        state[("default", node), p.arg] = header[default]
            if isinstance(node, ast.TypeAlias):
                state[slot(node.name.id)] = unknown
                return unknown
            if isinstance(node, ast.Lambda):
                return read(frozenset([node]))
            if isinstance(node, ast.ClassDef):
                state.update({(node, b): header[b] for b in node.bases})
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
            paths, values = [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if truth(node.test) in (None, flag):
                    path = state.copy()
                    if isinstance(node, ast.IfExp):
                        values.update(step(arm, path, alias))
                    elif not block(arm, path):
                        continue
                    paths.append(path)
            normal = merge(*paths)
            return frozenset(values) or normal
        elif isinstance(node, ast.BoolOp):
            exits, values = [], set()
            stop = isinstance(node.op, ast.Or)
            for item in node.values:
                result = step(item, state, alias)
                if truth(item) in (None, stop) or item is node.values[-1]:
                    exits.append(state.copy())
                    values.update(result)
                if truth(item) is stop:
                    break
            merge(*exits)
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
                guard = truth(case.guard) if case.guard else True
                if case.guard:
                    merge(path if pattern is None else join(state, path))
                if guard is not False and block(case.body, path):
                    paths.append(path)
                if guard is True and pattern is None:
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
                    if truth(cond) is False:
                        return merge(path, *skips)
                    if truth(cond) is None:
                        skips.append(path.copy())
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            return merge(path, *skips)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                state[slot(node.name)] = unknown
            if isinstance(node, ast.MatchMapping) and node.rest:
                state[slot(node.rest)] = unknown
            if not block(ast.iter_child_nodes(node), state):
                return None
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
    for code in ["C.dead = 1", "D = C; D.dead = 1", "del C.dead", "C.dead, x = 1, 2", "def live(): return 1\nC.dead = live"]:
        reject(cls + code + "\n_ = C.dead")
    for rhs in ["*_, D = (C,)", "D, *_ = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *_)) = (1, (C,))",
                "D, = (C,)", "C, D = 1, C", "(E, (D,)) = (1, (C,))", "[D] = [C]", "D = (C,)[0]"]:
        reject(cls + "saved = C\n" + rhs + "\nD.dead = 1\n_ = saved.dead")
    for code in ["C.dead = 1; C().dead()", "obj = C(); C.dead = 1; obj.dead()", "obj = C(); obj.dead = 1; obj.dead()"]:
        reject(cls + code)
    python_inventory("class C:\n    def f(): pass\nD, = (C,); D.f()")
    for code in ["D, = (C,); D.f(None)", "C().f()", "obj = C(); obj.f()", "obj = C(); obj.f = 1; C.f(obj)", "obj = C(); obj.f = 1; _ = C.f",
                 "obj = C(); obj.f = 1; C().f()", "g = C().f; g()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
    python_inventory("class C:\n    def __new__(cls): pass\n    def __init__(self): self.helper()\n    def helper(self): pass\n    def __call__(self): pass\nC()()")
    for use in ["def f(x=C()): x.dead()\nf()", "async def f(x=C()): x.dead()\nf()", "def f(x): x.dead()\nf(C())",
                "def f(x): x.dead()\nf(x=C())", "def g(x): return x\ng(C()).dead()", "class D(C): pass\nD().dead()"]:
        python_inventory(cls + use)
        reject(cls + use.replace(".dead()", ".other()"))
    for scope_name in ("global", "nonlocal"):
        def reset(body, call="reset()"):
            src = dead + f"def reset():\n    {scope_name} dead\n" + indent(body, "    ") + "\n" + call + "\n_ = dead"
            return src if scope_name == "global" else "def outer():\n" + indent(src, "    ") + "\nouter()"
        for call in ("reset()", "r = reset; r()", "r, = (reset,); r()", "*_, r = (reset,); r()",
                     "r, *_ = (reset,); r()", "_, *mid, r = (1, 2, reset); r()", "(*_, (r, *_)) = (1, (reset,)); r()"):
            for body in ("dead = 1", "if flag: dead = 1; return\ndead = 2", "try: return\nfinally: dead = 1"):
                reject(reset(body, call))
        for body in ("if flag: return\ndead = 1", "dead = 1; yield", "try: return\nfinally: pass", "try: work(); dead = 1\nfinally: return"):
            python_inventory(reset(body))
        python_inventory(reset("dead = 1", "r = reset\nif flag: r = other\nr()"))
    for code in ["if False: dead()", "if 0: dead()", "if True: pass\nelse: dead()", "while False: dead()",
                 "False and dead()", "True or dead()", "1 if True else dead()", "dead() if False else 1"]:
        reject(dead + code)
    for jump in ("return", "raise ValueError", "break", "continue"):
        def jumping(body):
            if jump in ("break", "continue"):
                body = "for i in (1,):\n" + indent(body, "    ")
            return dead + "def f():\n" + indent(body, "    ") + "\nf()"
        for body in (jump + "; dead()", "try: " + jump + "; dead()\nfinally: pass", "try: " + jump + "\nfinally: pass\ndead()"):
            reject(jumping(body))
        python_inventory(jumping("try: " + jump + "\nfinally: dead()"))
    for code in ["match 1:\n    case _ as dead if False: pass", "[(dead := i) for i in (0,) if True if True]",
                 "try: dead = 1; raise ValueError\nexcept: pass", "[i for i in (1,) if (dead := i)]", "match 1:\n    case dead if False: pass\n    case _: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "for i in (1,):\n    try: continue\n    finally: dead = 1",
                 "try:\n    dead = 1 + 2\n    raise ValueError\nexcept: pass"]:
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
        "class C:\n    def f(self): pass\nD = C\nD.f(None)",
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
    a, b = "Track93A.lean", "Track93B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track93"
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
    for k in ["opaque", "def", "lemma", "theorem", "abbrev", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev", "private opaque"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        ": (if let .some dead := some 1 then dead else 0) = 1 := rfl", ": ∃!\n    dead : Nat, dead = 0 := by simp",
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
    for body in [
        "(v : Other) := v.dead", "(v : Other) := by\n  exact v.dead\n  let v : Box := h",
        "(v : Box) := by\n  let v : Other := t\n  exact v.dead", "(v : Box) := by\n  let v := t\n  exact v.dead",
        "(v : Other) := ((fun (v : Box) => v.field) h, v.dead)",
        "(v : Other) := by\n  have h (v : Box) := v.field\n  exact v.dead",
        "(v : Other) := by\n  have h := by\n    let v : Box := z\n    exact v.field\n  exact v.dead",
        "(v : Other) := (v.dead, (fun (v : Box) => v.field) h)", "(v : Box) := (fun (v : Other) => v.dead) h",
        "(v : Box) := (fun v => v.dead) h", "(v : Box) := (fun (v : Other) ↦ v.dead) h",
        "(s : Box) (v : Other) := v.dead", "(v : Box) := if let .some v := some other then v.dead else 0",
    ]:
        tests.append((a, method + "private theorem fake " + body, "unused declarations ['Box.dead']"))
    for body in ["(v : Box) := if let .some v := some v.dead then v else v.dead", "(v : Box) := v.dead", ":= (fun (v : Box) => v.dead) h",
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
    cases.append((inventory, ({**fixture, AUDIT: audit.replace(decl, "private opaque dead : Nat := 23\n")},),
                  "unused declarations ['dead']"))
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
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track93.track93_master_capstone", inline)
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
    python_controls(cases)
    for key, marker in (("BRIEF.md", b"Kernel signatures"), ("PROOF_DRAFT.md", b"Audit transcript")):
        for before, after, kind in ((marker, b"other", "record fence"),
                                   (b"Signature SHA-256", b"Sig", "record digest"),
                                   (b"Transcript SHA-256", b"Data", "record digest"),
                                   (b"```text" + bytes([10]), b"```text" + bytes([10]) + b"!", "record digest")):
            mutated = raw[key].replace(before, after, 1)
            cases.append((check_records, ({**raw, key: mutated},), kind))
    for name in ("Track93Eight.lean", AUDIT, "BRIEF.md", "PROOF_DRAFT.md", "TRACK93_LEAN_STATUS.md"):
        cases.append((verify_digests, ({**raw, name: raw[name] + b" "},), "SHA-256 " + name))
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

def ln_interval(x):
    # Independent unscaled logarithm enclosure on [1, 8], with 80 odd terms.
    z = (x-1)/(x+1)
    check(0 <= z < 1, "log argument")
    a = 2*sum(z**i/i for i in range(1, 160, 2))
    return a, a+2*z**161/(161*(1-z*z))

def entropy(x):
    lo, hi = ln_interval(F(2))
    a, b = ln_interval(1/x)
    c, d = ln_interval(1/(1-x))
    return (x*a+(1-x)*c)/hi, (x*b+(1-x)*d)/lo

def fixed_block(p, tau, s, b, gamma, a, rho, m, loss):
    # Log2 of the counts is bounded symbolically. No exponential-size integer is built.
    g = 10**15
    l, t, cap = g*g, g, 1000**2
    bits = l.bit_length()  # log2(L+1) <= bits
    d = (2*l*l-1).bit_length()
    w = int(s*g)
    pairs = (g-1)*w
    u = l-g*w-pairs
    check(0 < w < g-w and w == s*g and int(b*u) == b*u and 0 < 2*b < F(1, 2), "integral groups")
    check(0 < t < l and p*l+t < tau*l < l-t and g*w < a*l and a*l+d < rho*l, "fixed projection margins")
    check((g*w+2*u*b*(1-b))*m < a*l*(m-1), "fixed weight margin including diagonal")
    check((t+gamma*l*loss)*1000 < (1-tau)*l*999, "fixed cost margin")
    centers = l*entropy(s)[0]-g*g.bit_length()
    samples = pairs+u*entropy(b)[0]-bits
    check(tau*l+t+bits < centers-1 and p*l < samples-1, "fixed volume and half-sample rate")
    # Upper bound log2 of the direction set (baseline) or anchored sample choices (upgrade).
    choices = pairs+u*entropy(2*b if loss == F(1, 2) else b)[1]+bits
    # A rank-e span contains 2^e elements. Pad the list of <= cap directions with a sentinel.
    check(cap <= 2*l*l and choices < gamma*l, "rank threshold")
    overhead = (cap+1)*cap + cap*bits + cap.bit_length()
    check(choices-gamma*l+overhead < -10, "summed rank risk")
    check(l*l+l+2*l*l*d-t*l*l < -10, "flat risk")
    check(bits-t < -10 and 9 < 2**10, "total selection risk")

def rates():
    for row, m, loss, rate in [
        (".602 .60201 .1469 .1643 .793 .34085 .3409", 100000, F(1, 2), F(22611, 10000)),
        (".6332 .6332003 .159537 .187219 .634 .366769 .36677", 1000000, F(576, 1000), F(226643, 100000))]:
        p, tau, s, b, gamma, a, rho = map(F, row.split())
        u = 1-2*s
        charge = 2*b if loss == F(1, 2) else b
        check(p < tau < min(entropy(s)[0], s+u*entropy(b)[0]), "center or sample margin")
        check(s+u*entropy(charge)[1] < gamma, "rank union bound")
        check(tau+(1-tau)/1000 < 1-loss*gamma, "cost clique")
        check(s+2*u*b*(1-b) < s+2*u*b*(1-b)*m/(m-1) < a < rho < 1-p, "weight clique")
        fixed_block(p, tau, s, b, gamma, a, rho, m, loss)
        check(rate == 2+p-rho, "slope")
        for n in range(100000):
            check(2*n+int(p*n)-int(rho*n)-2 >= rate*n-3, "floor residue")
    cut = F(216, 1000)
    check(F(1, 2)+F(7, 20)*cut < F(576, 1000), "small maximum")
    for x in (cut, F(1, 2)):
        check(2*(1-x)**2 < (3-4*x)*F(576, 1000), "convex quadratic endpoint")
    print("PASS rational entropy intervals, both fixed L=10^30 budgets, 200000 floor residues and both collision cutoffs")

def rank(rows):
    # Row reduction with least significant pivots.
    basis = {}
    for v in rows:
        while v:
            b = v & -v
            if b not in basis:
                basis[b] = v
                break
            v ^= basis[b]
    return len(basis)

def matching(n, cycles):
    # Build with adjacent swaps of current images and check the resulting successor.
    p = list(range(1 << n))
    sign = 0
    for c in cycles:
        for i, j in zip(c, c[1:]):
            p[i], p[j] = p[j], p[i]
            sign ^= 1
    check(sign == 0 and sorted(p) == list(range(1 << n)), "parity or bijection")
    check(all(p[i] == j for c in cycles for i, j in zip(c, c[1:]+c[:1])), "cycle successor")
    check(sum(x != y for x, y in enumerate(p)) == sum(map(len, cycles)), "moved count")
    return p

def xor_all(values):
    acc = 0
    for x in values:
        acc ^= x
    return acc

def matrix(p, tests, columns):
    values = [sum(1 << j for j, s in enumerate(columns) if s & i == s) for i in range(len(p))]
    rows = {s: xor_all(values[y] for i, y in enumerate(p) if i & s == s) for s in tests}
    return values, rows

def finite():
    for n, d, expected in [(6, 2, 20), (7, 3, 62), (8, 3, 90), (9, 3, 128), (10, 3, 174)]:
        ball = [w for w in range(1, 1 << n) if w.bit_count() <= d]
        parts = [[w for w in ball if (w.bit_count() == d and bool(w & 1)) == flag]
                 for flag in (False, True)] if len(ball) % 2 == 0 else [ball]
        p = matching(n, parts)
        vals, rows = matrix(p, [0]+ball, ball)
        check(rank(rows.values()) == expected == len(ball)-len(parts), "positive rank")
        for choice in range(1, 1 << len(parts)):
            selected = {w for j, c in enumerate(parts) if choice >> j & 1 for w in c}
            anf = [s for s in ball if sum((w & s) == w for w in selected) % 2]
            vector = sum(1 << ball.index(s) for s in anf)
            check(all((vector & r).bit_count() % 2 == 0 for r in rows.values()), "kernel")
            top = [s for s in anf if s.bit_count() == d]
            contraction = [sum(1 << (s ^ (1 << i)) for s in top if s >> i & 1) for i in range(n)]
            check(rank(contraction) > d, "decomposable top")
        if n == 8:
            bad = lambda x: int(x & 3 == 3) ^ int(x & 12 == 12)
            split = [[x for x in ball if bad(x) == b] for b in (0, 1)]
            check(list(map(len, split)) == [78, 14] and list(map(len, parts)) == [71, 21], "parts")
            g = matching(8, split)
            check(all(bad(x) == bad(y) for x, y in enumerate(g)), "cheap invariant")
            _, other = matrix(g, [0]+ball, ball)
            cheap = sum(1 << ball.index(i) for i in (3, 12))
            check(rank(other.values()) == 90 and not any((cheap & row).bit_count() % 2 for row in other.values()),
                  "undetected signal")
            check(any((cheap & row).bit_count() % 2 for row in rows.values()), "detecting split")
    print("PASS widths 6 to 10, positive ranks 20 62 90 128 174, N=8 blind 78+14 and detecting 71+21")

def dense():
    h = [x for x in range(1024) if x.bit_count() <= 3]
    active = [x for x in range(1024) if 4 <= x.bit_count() <= 6]
    assigned = [x for x in active if x.bit_count() == 4][:len(h)-1]
    chain = [x for x in active if x not in assigned]
    seq = chain+[0]+[w for pair in zip(assigned, h[1:], strict=True) for w in pair]
    p = matching(10, [seq[:-2], seq[-2:]])
    check((len(h), len(assigned), len(chain), len(seq)) == (176, 175, 497, 848), "split length")
    check(all(p[i] == j for i, j in zip(seq, seq[1:]) if i in active), "outgoing split edges")
    vals, rows = matrix(p, active, h[1:])
    check(rank(rows.values()) == 175, "scaled rank")
    evaluations = {s: sum(1 << w for w in seq if s & w == s) for s in active}
    for x in active:
        above = [s for s in active if s & x == x]
        check(xor_all(evaluations[s] for s in above) == 1 << x, "dual support")
        check(xor_all(rows[s] for s in above) == vals[x] ^ vals[p[x]], "return leakage")
    common = sum(1 << x for x in active)
    supports = [common ^ (1 << x) for x in active]
    check(all((a & b).bit_count() == len(active)-2 for a, b in combinations(supports, 2)), "dense overlap")
    print("PASS split 846+2, rank 175, all 672 dual rows, pairwise overlap 670")

def local():
    count = groups = draws = good = 0
    for i, j, k in product(range(3), range(3, 6), range(6, 9)):
        chosen = {i, j, k}
        x = sum(1 << pos for pos in chosen)
        u, v = [min(set(range(start, start+3))-chosen) for start in (3, 6)]
        free = [1 << pos for pos in set(range(9))-chosen-{u, v}]
        masks = [(int(a)*(1 << i | 1 << u)) ^ (int(b)*(1 << j | 1 << v)) for a, b in product(range(2), repeat=2)]
        samples = [(f ^ mask, f) for f, mask in product([0]+free, masks)]
        check(len(free) == 4 and len(samples) == 20, "residual count")
        for (a, fa), (b, fb) in combinations(samples, 2):
            y = x ^ a ^ b
            check(y.bit_count() == 3+(fa ^ fb).bit_count(), "paired weight")
            check(any((y >> start & 7).bit_count() != 1 for start in (0, 3, 6)), "center exclusion")
            count += 1
    coeff = [23,30,30,18,26,14,28,0,26,54,42,45,16,15,40,14,0,18,19,52,21,42]
    masks = [s for s in range(64) if s.bit_count() <= 2]
    z = [6-xor_all(a for s, a in zip(masks, coeff, strict=True) if s & x == s).bit_length() for x in range(64)]
    check(z[0] <= 3, "zero block")
    for j in range(7):
        check(sum(s >= 6-j for s in z) <= 2**(j+3), "local volume")
        if j < 3:
            for eqs in combinations(range(1, 64), j):
                check(len({tuple((x & e).bit_count() & 1 for e in eqs) for x in range(64) if z[x] >= 3-j}) == 2**j,
                      "local hitting")
    for i, j in product(range(3), range(3, 6)):
        x = 1 << i | 1 << j
        pair = 1 << i | 1 << min({3,4,5}-{j})
        sample = [p ^ (1 << k) for k in range(6) if not (x | pair) >> k & 1 for p in (0, pair)]
        dirs = {v ^ w for v, w in combinations(sample, 2)} | set(sample) | {pair}
        positive = [v for v in dirs if z[x ^ v]]
        ok = z[x] <= 3
        for size in range(1, len(positive)+1):
            for group in combinations(positive, size):
                groups += 1
                ok &= 1000*sum(z[x ^ v] for v in group) <= 793*6*rank(group)
        if ok:
            good += 1
            for seq in product(sample, repeat=4):
                saving = sum(z[x ^ v ^ w] for v, w in combinations(seq, 2) if v != w)
                check(4000*saving <= 793*6*16, "collision cost")
                draws += 1
    check((count, good, groups, draws) == (5130, 8, 3015, 10368), "local totals")
    for mask in range(1, 256):
        t = [v for v in range(8) if mask >> v & 1]
        mult = Counter(v ^ w for v, w in combinations(t, 2))
        check(max(mult.values(), default=0) <= len(t)-rank(mult), "affine matching")
    for seq in product(range(8), repeat=4):
        mult = Counter(v ^ w for v, w in combinations(seq, 2) if v != w)
        exceptional = len(set(seq)) < 4 or not xor_all(seq)
        check(max(mult.values(), default=0)*rank(mult) <= 3+exceptional, "four draws")
    print("PASS 5130 pair checks, 8/9 centers, 3015 subsets, 10368 local draws, 255 supports and 4096 quadruples")

def check_records(raw):
    docs = [raw[k] for k in ("BRIEF.md", "PROOF_DRAFT.md")]
    for doc, title, label in zip(docs, (b"Kernel signatures", b"Audit transcript"),
                                 (b"Signature", b"Transcript"), strict=True):
        marker = b"### " + title + b"\n\n```text\n"
        check(doc.count(marker) == 1 and doc.endswith(b"```\n"), "record fence")
        payload = doc.split(marker)[1][:-4]
        check(payload.endswith(b"\n") and b"```" not in payload, "record bytes")
        pin = label + b" SHA-256 `" + sha256(payload).hexdigest().encode() + b"`"
        check(all(d.count(pin) == 1 for d in docs), "record digest")
    check(b"PASS direct proof constants and isDefEq 182/182\n" in docs[1], "component transcript")
    check(b"TOTAL: 39 modules, 494 declarations checked, bad=0, banned_token_hits=0\n" in docs[1], "foundation transcript")

def check_status(raw):
    status = raw["TRACK93_LEAN_STATUS.md"]
    records = re.findall(rb"(?:Passed|Rejected as expected) .{2} (\d+) stdout bytes .{2} SHA-256 `([a-f0-9]{64})`\n\n```text\n(.*?)```\n", status, re.S)
    check(len(records) == 23, "status command count")
    for size, digest, payload in records:
        check(len(payload) == int(size) and sha256(payload).hexdigest().encode() == digest, "stdout bytes")
    check(records[9][2] + records[10][2] == raw["PROOF_DRAFT.md"].split(b"### Audit transcript\n\n```text\n")[1][:-4],
          "audit output mismatch")
    check(records[7][2] == b"" and records[21][2] == b"", "strict diagnostics")
    check(all(b"expected end of input" in records[i][2] for i in [14, 15, 17, 18]), "EOF controls")
    mutations = records[22][2]
    check(mutations.count(b"Explicit kernel type or BRIEF.md mismatch") == 2 and
          mutations.count(b"Unreachable definition") == 4 and b"PASS independent runtime digest rejection" in mutations and
          mutations.count(b"PASS Python unused declaration rejection") == 2, "mutation controls")

def main():
    check(os.sched_getaffinity(0) == {0}, "expected core 0")
    data = {name: (STAGE/name).read_bytes() for name in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track93*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md", HERE/"TRACK93_LEAN_STATUS.md"]}
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    rates()
    finite()
    dense()
    local()
    verify_digests(raw)
    check_records(raw)
    check_status(raw)
    check((len(files), n, d) == (40, 182, 88), "component count")
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < (1460 if path.suffix == ".py" else 1500), "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    print(f"PASS CPU 0, hashes 2/2 frozen + {len(raw)} pinned, {len(files)-1} modules plus Audit, raw Lean bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data, raw)} category-checked negative controls")

if __name__ == "__main__":
    main()
