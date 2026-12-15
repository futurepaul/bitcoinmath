#!/usr/bin/env python3
"""Independent rational replays and a conservative source audit. No prover subprocess."""
import ast
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import ceil, prod
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/alien_hunter_14a"
HASHES = {
    "ALIEN_HUNT_14A.md": "3085bba979c67cc7c7e33ad1e6e72d72382681302a23a3a2cfbc28ae2fb76163",
    "COUPLED_AVOID_PROOFS_14A.md": "7cfc4fc0754176b9e2727eed4a6c6e82e0f83cc7eb426b7722c121a5a4aa9bf0",
    "probe_alien14a.py": "b2856edf27fee56b185b6c4860ff6e74cb246cd4e27e1ffb9b5be38c5026b3d8",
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


def clean(text):
    # Blank line comments, arbitrarily nested Lean block comments, and escaped strings.
    out = list(text)
    pos = depth = 0
    quoted = False
    while pos < len(text):
        pair = text[pos:pos + 2]
        size = 1
        if quoted:
            if text[pos] == "\\":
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
            elif text[pos] == '"':
                quoted = True
            else:
                pos += 1
                continue
        for j in range(pos, pos + size):
            if out[j] != "\n":
                out[j] = " "
        pos += size
    check(not depth and not quoted, "comment or string nesting")
    return "".join(out)


def angle_groups(text, trigger_re):
    out = []
    for match in re.finditer(trigger_re, text):
        pos = match.end()
        if pos < len(text) and text[pos] == "⟨":
            depth = 0
            start = pos + 1
            while pos < len(text):
                if text[pos] == "⟨":
                    depth += 1
                elif text[pos] == "⟩":
                    depth -= 1
                    if depth == 0:
                        out.append(text[start:pos])
                        break
                pos += 1
    return out


GROUP = IDENT + r"(?:\s+" + IDENT + r")*"
TYPED = re.compile(r"[(\{⦃]\s*(" + GROUP + r")\s*:\s*(?![=])(" + NAME + r")")
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|structure|inductive|instance)\b")
MASTER = "Track86.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track86"
CAP = "track86_master_capstone"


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


def head_end(text):
    depth = 0
    for m in re.finditer(r"«[^»]*»|:=|[\(\{\[⦃\)\}\]⦄:|]|\bwhere\b", text):
        t = m[0]
        if t in "([{⦃":
            depth += 1
        elif t in ")]}⦄":
            depth -= 1
        elif depth == 0 and not t.startswith("«"):
            return m.start()
    return len(text)


def enclosing(text, pos):
    stack = []
    for m in re.finditer(r"«[^»]*»|[(){}\[\]⟨⟩]", text[:pos]):
        if m[0] in "({[⟨":
            stack.append(m.start())
        elif not m[0].startswith("«") and stack:
            stack.pop()
    return stack


def receiver_type(text, pos, var, prior):
    # Only accept positive evidence which dominates this particular occurrence.
    # The closest shadow wins. Unknown type, projections or closed scopes fail shut.
    before = text[:pos]
    stack = enclosing(text, pos)
    found = [(-1, prior.get(var))]
    header = head_end(text)
    for m in TYPED.finditer(before):
        if var not in re.findall(IDENT, m[1]):
            continue
        prefix = before[:m.start()]
        if m.start() >= header:
            if not re.search(r"(?:\bfun\b|[∀∃])[^,=;\n]*$", prefix):
                continue
            if any(p not in stack for p in enclosing(text, m.start())):
                continue
            if not re.search(r"=>|,", before[m.end():]):
                continue
            # Reject type ascriptions in a previous expression or tactic line.
            if re.search(r";|\n\s*(?:exact|have|let|show|·)\b", before[m.end():]):
                continue
        found.append((m.start(), m[2]))
    for m in re.finditer(r"\b(?:have|let(?:\s+mut)?|by_cases|intro|rintro|obtain|fun)\s+\(?\s*"
                         + re.escape(var) + r"(?![\w'])\s*(?::(?![=])\s*(" + NAME + r"))?", before):
        if any(p not in stack for p in enclosing(text, m.start())):
            continue
        ty = m[1]
        if ty and m[0].startswith(("let", "have")):
            rest = before[m.end():]
            if ":=" not in rest or not re.search(r"\n|;|\bin\b", rest.split(":=", 1)[1]):
                ty = None
            line = before[before.rfind("\n", 0, m.start()) + 1:m.start()]
            if any(s.strip() and len(s) - len(s.lstrip()) < len(line) for s in rest.split("\n")[1:]):
                ty = None
        elif ty and ("\n" in before[m.end():] or ";" in before[m.end():]):
            ty = None
        found.append((m.start(), ty))
    return max(found, key=lambda rec: rec[0])[1]


def local_binders(part, prior, kind):
    body = re.split(r"(?m)^[ \t]*(?:variable|omit|section|end|namespace)\b", part)[0]
    bound = set(prior)
    head = body[:head_end(body)]
    for m in TYPED.finditer(body):
        bound.update(re.findall(IDENT, m[1]))
    # Both explicit and inferred parameters, including nested pattern binders.
    for grp in [head, *re.findall(r"\bfun\s+([^=;]+)=>", body),
                *re.findall(r"\b(?:let|have)\s+([^:←\n]*)\s*(?::=|←)", body)]:
        bare = re.sub(r"[(\{⦃\[][^)]*?:[^)}⦄\]]*[)}⦄\]]", " ", grp)
        bound.update(re.findall(IDENT, bare))
    for grp in angle_groups(body, r"(?:\bfun\b|[∀∃]|\bobtain\b|\brintro\b|\blet\b)\s*"):
        bound.update(re.findall(IDENT, grp))
    for pat in [
        r"[∀∃∑∏]\s*(" + GROUP + r")\s*(?:,|:|∈|≤|≥|<|>)",
        r"\b(?:let(?:\s+mut)?|have|for|by_cases|obtain|rename_i)\s+(" + IDENT + r")",
        r"\b(?:intro|rintro|next|funext|ext)\s+(" + IDENT + r"(?:[ \t]+" + IDENT + r")*)",
        r"\b(?:cases|if|match|induction)\s+(" + IDENT + r")\s*:(?!=)",
        r"\bchoose\s+(" + GROUP + r")\s+using\b",
        r"\brcases\b[^\n]*?\bwith\s+([^\n;]+)",
        r"\|([^=|\n]+)=>",
        r"\b(?:let|have)\s+" + IDENT + r"\s+\((" + GROUP + r")\)",
    ]:
        for grp in re.findall(pat, body):
            bound.update(re.findall(IDENT, grp))
    if kind == "structure":
        body = re.sub(r"(?m)^[ \t]+(?:" + IDENT + r"[ \t]+)*" + IDENT + r"[ \t]*:", " :", body)
    body = re.sub(r"(?m)([({,]|\bwith\b|^[ \t]+)\s*" + IDENT + r"(?=\s*:=)", r"\1 ", body)
    body = re.sub(r"\bwith\s+(" + IDENT + r"(?:\s*,\s*" + IDENT + r")*)\s*(?=})", "", body)
    body = re.sub(r"\bs!|[+↓]" + IDENT, " ", body)
    return body, bound


def parse(files):
    entries, imports, fields = [], {}, {}
    for file, raw in sorted(files.items()):
        check(len(raw.splitlines()) < 1500, "LOC " + file)
        check(URI not in raw.lower(), "URL " + file)
        check(not any(s in raw.lower() for s in FORBIDDEN), "banned " + file)
        text = flatten(strip_attrs(clean(raw)))
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+RhoFloor\.Frontier\.(Track86\w*)\b", text))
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
            check(file == AUDIT or (prefix and prefix[0] == PRE), "unexpected namespace")
            ns = ".".join(prefix[1:])
            full = (ns + "." if ns else "") + name
            part = text[m.end():hits[i+1].start() if i+1 < len(hits) else len(text)]
            prior = {}
            for line in re.findall(r"(?m)^[ \t]*variable\b.*(?:\n[ \t]+[({\[].*)*", text[:m.start()]):
                for v in TYPED.finditer(line):
                    prior.update(dict.fromkeys(re.findall(IDENT, v[1]), v[2]))
            if kind == "structure":
                fields[full] = set(re.findall(r"(?m)^[ \t]+(" + IDENT + r")\s*:", part))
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


def check_defs(entries, fields, visible):
    bodies, defs = [], []
    values = {"univ"}
    for i, (file, ns, name, hidden, kind, part, prior) in enumerate(entries):
        if kind in ("def", "abbrev"):
            values.add(name.split(".")[-1])
            if file != AUDIT or name != "main":
                sig = {m[2] for m in TYPED.finditer(part[:head_end(part)])}
                defs.append((i, file, name, hidden, sig))
        body, bound = local_binders(part, prior, kind)
        single, qualified = set(), {}
        for m in re.finditer(r"(?<![.\w'₀-₉])" + NAME, body):
            if "." in m[0]:
                qualified.setdefault(m[0], []).append(m.start())
                base = m[0].split(".")[0]
                if base not in bound and base not in KEYWORDS:
                    single.add(base)
            elif m[0] not in bound and m[0] not in KEYWORDS:
                single.add(m[0])
        bodies.append((file, ns, single, qualified, bound, body, prior))
    public = {name for _, _, name, hidden, _ in defs if not hidden}
    unused = []
    for idx, file, full, hidden, sig in defs:
        owner, _, token = full.rpartition(".")
        method = owner in fields and token not in fields[owner] and owner in sig
        for j, (client, ns, single, qualified, bound, body, prior) in enumerate(bodies):
            if client == file:
                if j <= idx:
                    continue
            elif hidden or file not in visible[client]:
                continue
            if token in single and (not owner or ns == owner or ns.startswith(owner + ".")):
                break
            if hidden and full in public:
                continue
            if any(q in {full, PRE + "." + full, "Track86." + full}
                   and q.split(".")[0] not in (bound | values) for q in qualified):
                break
            if method and any(q.count(".") == 1 and q.endswith("." + token)
                              and receiver_type(body, pos, q.split(".")[0], prior) == owner
                              for q, locs in qualified.items() for pos in locs):
                break
        else:
            unused.append(full)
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
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track86\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track86\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT])
    for marker in ["declRangeExt.find?", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env roots",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected"]:
        check(marker in audit, "audit missing " + marker)
    return len(names), check_defs(entries, fields, visible)


def python_usage(source):
    tree = ast.parse(source)
    funcs = {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    reachable, todo = set(), [n for n in tree.body if not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    while todo:
        block = todo.pop()
        for ref in ast.walk(block):
            if isinstance(ref, ast.Name) and isinstance(ref.ctx, ast.Load) and ref.id in funcs - reachable:
                reachable.add(ref.id)
                todo.extend(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == ref.id)
    check(reachable == funcs, f"unused Python function {funcs-reachable}")


def controls(files, data):
    # Each failure must be from the intended guard, including the specific dead name.
    a, b = "Track86A.lean", "Track86B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track86"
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
    for header in ["lemma missed", "public protected theorem\n lost", "@[simp [f [g [h]]]]\n"
                   "@[simp]\npublic\nprotected\nlemma\n «has spaces»", "theorem «def theorem»"]:
        tests.append((a, header + " : True := trivial", "public proof coverage"))
    for k in ["def", "lemma", "theorem", "abbrev", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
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
    cases = [(inventory, ({**fixture, file: fixture[file] + snippet},), category)
             for file, snippet, category in tests]
    for old, new, why in [("@ok,", "@ok2,", "public proof coverage"), ("@ok)", "@ok2)", "public proof coverage"),
                          ("@ok,", "(by exact @ok),", "public proof coverage"),
                          ("public import", "import", "import coverage")]:
        cases.append((inventory, ({**fixture, MASTER: fixture[MASTER].replace(old, new)},), why))
    for marker in ["isDefEq", "declRangeExt.find?", "getProjectionFnInfo?", "trustLevel := 0", "pf.isConstOf"]:
        cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT].replace(marker, "missing")},), "audit missing"))
    for hidden, link in [(False, False), (True, True), (False, True)]:
        test = {**fixture, a: fixture[a] + (decl if hidden else decl.removeprefix("private ")),
                b: ((imports + "A\n") if link else "") + fixture[b] + "private theorem use := dead"}
        if hidden or not link:
            cases.append((inventory, (test,), "unused declarations ['dead']"))
        else:
            inventory(test)
    cases.append((inventory, ({**fixture, a: imports + "A\n" + fixture[a]},), "import DAG"))
    cases.append((python_usage, ("def f(): return g()\ndef g(): return f()",), "unused Python function"))
    for key in HASHES:
        cases.append((provenance, ({**data, key: data[key] + b"!"},), "Stage 1 hash"))
    for key, old, new, why in [
        ("Pairs", "99/200", "1/200", "cubic residual"),
        ("Shared", "191/1000", "1191/1000", "cubic residual"),
        ("Offsets", "0,1,2,4,7", "1,1,2,4,7", "dual annihilation"),
        ("Offsets", "0x0693,0x0697", "0x0697,0x0697", "seven offsets"),
    ]:
        file = "Track86" + key + ".lean"
        check(old in files[file], "missing mutation site")
        test = atlas if key == "Offsets" else envelopes
        cases.append((test, ({**files, file: files[file].replace(old, new, 1)},), why))
    for i, (test, args, expected) in enumerate(cases):
        try:
            test(*args)
        except ValueError as err:
            check(str(err).startswith(expected), f"control {i} expected {expected}, got {err}")
        else:
            raise AssertionError(f"control {i} survived, expected {expected}")
    return len(cases)


MESH = F(1, 10**7)


def round_up(P, q):
    check(0 <= q <= P, "leverage range")
    lo, hi = F(), P/(P+F(1, 2))
    for _ in range(26 + max(1, ceil(P).bit_length())):
        c = (lo+hi)/2
        if (1-c*c)*q <= c:
            hi = c
        else:
            lo = c
    check(lo <= (1-lo*lo)*q and (1-hi*hi)*q <= hi < 1 and hi-lo <= MESH
          and (hi-q)*P <= MESH, "rounding certificate")
    return hi


def cubic(B, t, u, slope, price, r):
    for delta in (F(0), MESH):
        a = t - price - (u+delta)*B
        s = 2*r - a/B
        R0, R1 = a - B*r*r*s, slope - B*(1-r)**2*(1+s)
        check(B > 0 and min(slope, s, R0, R1) >= 0, "cubic residual")
        check([a, slope-B, -a, B] ==
              [B*r*r*s+R0, B*(r*r-2*r*s)-R0+R1, B*(s-2*r), B], "cubic coefficients")
    for P in (F(0), F(1, 11), F(3), F(997, 13), F(10**32)):
        for q in (F(0), P/7, P/2, P):
            check((u+round_up(P, q))*B-t <= slope*q-price, "rounded envelope")


def envelopes(files):
    p = files["Track86Pairs.lean"]
    rates = {i: tuple(map(F, raw.split(","))) for i, raw in re.findall(r"def rate(\d) : Rate := ⟨([^⟩]+)⟩", p)}
    specs = re.findall(r": Covers rate(\d) \(([\d/]+)\) (\d) :=\s*from_cubic _ _ _ "
                       r"\(([\d/]+)\) \(([\d/]+)\)", p)
    check([(i, t) for i, _, t, _, _ in specs] == [("3", "3"), ("4", "5"), ("4", "3"), ("5", "7")],
          "pair coverage")
    for i, aa, top, low, high in specs:
        a = F(aa)
        u, m, h = rates[i]
        check(min(a, u, h) > 0 and m < {"3": F(9, 2), "4": 8, "5": 12}[i]*u*h, "pair budget")
        for t, r in ((1, F(low)), (int(top), F(high))):
            cubic(a/2 + t*t/(2*a), t, u, m, h, r)
    s = files["Track86Shared.lean"]
    costs = re.findall(r"CycleRate (\d) ⟨([^⟩]+)⟩ \(([\d/]+)\)", s)
    roots = re.findall(r"cert _ _ _ \(([\d/]+)\) \(([\d/]+)\)", s)
    check([l for l, *_ in costs] == list("357") and len(roots) == 3, "cycle coverage")
    for (ell, raw, aa), rr in zip(costs, roots, strict=True):
        l, a = int(ell), F(aa)
        u, m, h = map(F, raw.split(","))
        check(min(a, u, h) > 0 and m < (4*l-1)*u*h, "cycle budget")
        for t, r in zip((2, 2*l), rr, strict=True):
            cubic(l*a/2 + t/a, t, u, m, h, F(r))
    for l in range(3, 16, 2):
        w = 1/(F(l, 2)+2)
        check(36*(4*l-1) > 50*l+200 and F(5, 2)/(F(9, 10)*w) == F(50*l+200, 36),
              "edge budget")
        for bits in product((-1, 1), repeat=l):
            t = sum(1+b*bits[k-1] for k, b in enumerate(bits))
            check(2 <= t <= 2*l and (t-2) % 4 == 0 and t-w*(F(l, 2)+t) >= 1, "odd cycle")
            if l == 3:
                check(t == 2*abs(sum(bits)), "triangle")
    return rates["3"]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mul(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols] for row in A]


def add(A, B, c=1):
    return [[a+c*b for a, b in zip(x, y, strict=True)] for x, y in zip(A, B, strict=True)]


def scale(c, A):
    return [[c*a for a in row] for row in A]


def trprod(A, B):
    return sum(a*B[j][i] for i, row in enumerate(A) for j, a in enumerate(row))


def inv(A):
    n = len(A)
    M = [list(map(F, r))+e for r, e in zip(A, eye(n), strict=True)]
    for i in range(n):
        check(M[i][i] > 0, "inverse SPD")
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(n):
            if j != i:
                M[j] = [a-M[j][i]*b for a, b in zip(M[j], M[i], strict=True)]
    B = [r[n:] for r in M]
    check(mul(A, B) == eye(n), "inverse")
    return B


def eliminate(A, strict=True):
    # Symmetric elimination, skipping a zero pivot only for a completely zero column.
    M = [list(map(F, row)) for row in A]
    check(M == list(map(list, zip(*M))), "symmetry")
    n, pivots = len(M), []
    for k in range(n):
        d = M[k][k]
        live = [i for i in range(k+1, n) if M[i][k]]
        check(d > 0 or (not strict and not d and not live), "LDL pivot")
        pivots.append(d)
        for i in live:
            for j in live:
                M[i][j] -= M[i][k]*M[j][k]/d
    return pivots


def outer(v, w):
    return [[F(a*b) for b in w] for a in v]


def replay_pass(pairs, u, credit):
    n = len(pairs[0][0])
    D = scale(F(0), eye(n))
    for B, E in pairs:
        eliminate(add(B, E), False)
        eliminate(add(B, E, -1), False)
        D = add(D, B)
    P = n/u
    S = add(scale(u, D), eye(n), credit/(n+1))
    total, output = F(), []
    for B, E in pairs:
        old = inv(S)
        psi, q = trprod(old, D), trprod(old, B)
        total += q
        D = add(D, B, -1)
        R = add(S, B, round_up(P, q))
        minus, plus = add(R, E, -1), add(R, E)
        A, C = inv(minus), inv(plus)
        avg = scale(F(1, 2), add(A, C))
        check(avg == inv(add(R, mul(mul(E, inv(R)), E), -1)), "Schur equality")
        eliminate(add(old, avg, -1), False)
        bit = trprod(C, D) < trprod(A, D)
        output.append(int(bit))
        S = plus if bit else minus
        check(trprod(inv(S), D) <= psi-q and total <= P, "direct drop")
    return output


def schur(rate):
    for n in (2, 4, 6):
        I = eye(n)
        rows = [add(I, [[F(i+1) for i in range(n)]]*n, F(k, 5)) for k in (1, 2, 3)]
        blocks = []
        for k, V in enumerate(rows):
            ps = [outer(v, v) for v in V]
            B, E = ps[0], ps[0]
            for i, p in enumerate(ps[1:]):
                B, E = add(B, p), add(E, p, (-1)**(k+i+1))
            eliminate(B)
            blocks.append((B, E))
        check(mul(*blocks[0]) != mul(*reversed(blocks[0])), "noncommuting test")
        replay_pass(blocks, F(1, 3), F(1))
    # An actual signed output, verified against the entire Boolean cube.
    u, m, h = rate
    a, I = F(9, 5), eye(4)
    gates = [(j % 3, (j+1) % 3, (j+2) % 3, j//3) for j in range(18)]
    for order in (gates, gates[::-1], gates[::2]+gates[1::2]):
        blocks = []
        for i, j, k, mask in order:
            v = [z + (-1)**(mask & 1)*x + (-1)**((mask >> 1) & 1)*y
                 for x, y, z in zip(I[i], I[j], I[3], strict=True)]
            p = [(-1)**(mask >> 2)*x for x in I[k]]
            B = add(scale(a/2, outer(p, p)), outer(v, v), 1/(2*a))
            E = scale(F(1, 2), add(outer(p, v), outer(v, p)))
            blocks.append((B, E))
        out = replay_pass(blocks, u, len(order)*h-m*4/u)
        for x in product((0, 1), repeat=3):
            check(out != [((x[i] ^ (mask & 1)) & (x[j] ^ ((mask >> 1) & 1))) ^ x[k] ^ (mask >> 2)
                          for i, j, k, mask in order], "signed avoid")


def gram(rows, pivots, floor):
    gram_matrix = [[sum(a*pivots[k]*s.get(k, 0) for k, a in r.items()) for s in rows] for r in rows]
    check(all(gram_matrix[i][i] == 1 and max(row) == i and row[i] == 1
              for i, row in enumerate(rows)), "unit Gram and unit lower")
    check(eliminate(gram_matrix) == pivots and min(pivots) == floor, "pivot floor")
    return gram_matrix


def quad(X, a, b, c, sign):
    check(1+X[0][a] == sign*(X[0][c]+X[a][c]) and
          1+X[0][b] == sign*(X[0][c]+X[b][c]) and
          1+X[0][a]+X[0][b]-X[a][b] == 2*sign*X[0][c], "quadratic ideal")


def xor_eq(X, a, b, c, sign):
    check(X[a][b] == sign*X[0][c] and X[b][c] == sign*X[0][a] and X[c][a] == sign*X[0][b],
          "XOR moments")


def goldreich():
    edges = [(1, 2, 3, 4, 5), (1, 2, 3, 4, 5), (5, 3, 4, 2, 1)]
    for signs in product((-1, 1), repeat=2*len(edges)):
        rows = [{i: F(1)} for i in range(6)]
        d = [F(1)]*6
        for i, (a, _, _, b, c) in enumerate(edges):
            y, s = signs[2*i:2*i+2]
            rows.append({len(rows): 1, 0: F(y, 2), b: F(y, 2), c: F(y, 2)})
            rows.append({len(rows): 1, a: F(y*s, 2)})
            d.extend([F(1, 4), F(3, 4)])
        X = gram(rows, d, F(1, 4))
        for i, (a, b, c, g, h) in enumerate(edges):
            y, s = signs[2*i:2*i+2]
            j = 6+2*i
            quad(X, g, h, j, y)
            xor_eq(X, a, j, j+1, s)
            for t in (-1, 1):
                xor_eq(X, b, c, j+1, t)


def uv(n, r):
    cells = list(product(range(n), repeat=2))
    U = {(i, k): 1+i*r+k for i in range(n) for k in range(r)}
    V = {(k, j): 1+n*r+k*n+j for k in range(r) for j in range(n)}
    coin = {**dict.fromkeys(U.values(), F(2, 3)), **dict.fromkeys(V.values(), F(3, 4))}
    cells_nodes = {c: [] for c in cells}
    for c in cells:
        for _ in range(r-3):
            cells_nodes[c].append(len(coin)+1)
            coin[len(coin)+1] = F(1, 2)
    rows, d, features = [{0: F(1)}], [F(1)], [(1, ())]
    for i, p in coin.items():
        rows.append({i: 1, 0: 1-2*p})
        d.append(4*p*(1-p))
        features.append((1, (i,)))
    leaves = []
    for i, j in cells:
        for k in range(r):
            s = (-1)**(i*j+j+k)
            a, b, l = U[i, k], V[k, j], len(rows)
            leaves.append((a, b, l, s))
            cells_nodes[i, j].append(l)
            features.append((s, (a, b)))
            rows.append({l: 1, a: F(3*s, 4), b: F(2*s, 3)})
            d.append(F(1, 6))
    X = gram(rows, d, F(1, 6))
    check(len(X) == 1+2*n*r+n*n*(2*r-3), "UV dimension")
    # Marginalize the product law to the union of the two queried supports.
    # Cache is by probabilities and incidence pattern, independent of L and D.
    moments = {}
    for i, (s, left) in enumerate(features):
        for j, (t, right) in enumerate(features[:i+1]):
            ids = list(dict.fromkeys(left+right))
            ps = tuple(coin[v] for v in ids)
            f, g = (tuple(ids.index(v) for v in sub) for sub in (left, right))
            key = (ps, f, g)
            if key not in moments:
                val = F()
                for bits in product((0, 1), repeat=len(ids)):
                    mass = prod(p if x else 1-p for x, p in zip(bits, ps, strict=True))
                    a = bool(f) and all(bits[v] for v in f)
                    b = bool(g) and all(bits[v] for v in g)
                    val += (-1)**(a ^ b)*mass
                moments[key] = val
            check(X[i][j] == s*t*moments[key], "UV product-law moment")
    for leaf in leaves:
        quad(X, *leaf)
    for nodes in cells_nodes.values():
        for triple in combinations(nodes, 3):
            for s in (-1, 1):
                xor_eq(X, *triple, s)


def plane():
    differences = (0, 1, 4, 14, 16)
    check(Counter((a-b) % 21 for a in differences for b in differences if a != b) ==
          Counter(range(1, 21)), "difference set")
    E = [(x, (x+d) % 21) for x in range(21) for d in differences]
    check(len(set(E)) == 105 and all(e in E for e in [(0, 1), (1, 1), (1, 5), (5, 5), (5, 0), (0, 0)]),
          "six-cycle")
    # Independent field model of PG(2,4), with X^2 = X + 1.
    points = [(1, x, y) for x in range(4) for y in range(4)] + [(0, 1, t) for t in range(4)] + [(0, 0, 1)]
    times = [[(a if b & 1 else 0) ^ (((a << 1) ^ (7 if a & 2 else 0)) if b & 2 else 0)
              for b in range(4)] for a in range(4)]
    F4 = [(i, j) for i, p in enumerate(points) for j, q in enumerate(points)
          if times[p[0]][q[0]] ^ times[p[1]][q[1]] ^ times[p[2]][q[2]] == 0]
    for edges in (E, F4):
        size = len(edges)
        check((84+size, 2*size) == (189, 210) and len(set(edges)) == size, "plane sizes")
        X = [sum(1 << k for k, e in enumerate(edges) if e[0] == i) for i in range(21)]
        Y = [sum(1 << k for k, e in enumerate(edges) if e[1] == i) for i in range(21)]
        for masks in (X, Y):
            check(all(x.bit_count() == 5 for x in masks), "regularity")
            check(all((a & b) == 0 for a, b in combinations(masks, 2)), "partition")
        lines = [{b for a, b in edges if a == i} for i in range(21)]
        check(all(len(a & b) == 1 for a, b in combinations(lines, 2)), "unique line")
        count = 0
        for weight in range(3):
            for support in combinations(range(2*size), weight):
                word = sum(1 << k for k in support)
                bottom, top = word & ((1 << size)-1), word >> size
                odd = bottom ^ top
                hits = [0, 0]
                for j in range(odd.bit_count()):
                    bit = odd & -odd
                    a, b = edges[bit.bit_length()-1]
                    hits[j] = X[a] & Y[b]
                    odd ^= bit
                pin = bottom ^ hits[0]
                check((pin ^ hits[0], pin ^ hits[1]) == (bottom, top), "weight cover")
                count += 1
        check(count == 22156, "low weight count")
        # Each pattern except 111 extends by zeros to a tested target. All pins one
        # and both AND layers zero give the single remaining pattern on every triple.
        check(all(sum(w) <= 2 or all(w) for w in product((0, 1), repeat=3)), "triple extension")
    check(sum((-1)**((a & b) ^ (c & d)) for a, b, c, d in product((0, 1), repeat=4)) == 4, "bias")


def spin(t, x):
    return 1-2*((t >> x) & 1)


def character(mask):
    return sum(((mask & x).bit_count() & 1) << x for x in range(16))


def dual(t, sample):
    for mask in range(16):
        if mask.bit_count() <= 2:
            check(sum(spin(t ^ character(mask), x) for x in sample) == 0, "dual annihilation")


def atlas(files):
    rows = [ast.literal_eval(x) for x in re.findall(r"⟨(0x[^⟩]+)⟩", (FRONT/"Track73Tables.lean").read_text())]
    records = [ast.literal_eval(x) for x in re.findall(r"⟨(0x[^⟩]+)⟩", (FRONT/"Track81Records.lean").read_text())]
    check(len(rows) == 222 and sum(r[1] for r in rows) == 65536 and len(records) == 41, "atlas size")
    planes = [character(i)^flip for i in range(1, 16) for flip in (0, 65535)]
    hard = set()
    for t, _, _, _, mu in rows:
        if not mu:
            continue
        check(len(mu) == 16 and sum(mu) and min(mu) >= 0, "table dual")
        dual(t, [i for i, n in enumerate(mu) for _ in range(n)])
        if any(not any((a & h) and t & (a & h) in (0, a & h) for h in planes) for a in [65535]+planes):
            hard.add(t)
    check(len(hard) == 29, "hard orbit count")
    core = [r for r in records if r[0] in hard and r[0] not in (0x6996, 0x3cc3)]
    check(len(core) == 29 and {r[0] for r in core} == hard, "core membership")
    check(Counter(r[1] for r in core) == {0: 18, 1: 6, 3: 5}, "tier counts")
    check({(t, tier) for t, tier, *_ in core if t in (0x06f9, 0x1ee1)} ==
          {(0x06f9, 1), (0x1ee1, 0)}, "substitution tiers")
    raw = files["Track86Offsets.lean"]
    extras = {int(t, 16): [0]+ast.literal_eval(xs)
              for t, xs in re.findall(r"\| (0x\w+) => (\[[^]]+\])", raw)}
    pairs = [m for m in range(16) if m.bit_count() == 2]
    quadratic = {character(m) for m in range(16) if m.bit_count() <= 2}
    hits, outliers, offsets = [], [], []
    for t, tier, den, q, a, sample in core:
        check(den > 0 and sample and all(0 <= x < 16 for x in sample), "record domain")
        check(all(c in quadratic for c, _ in q+a) and all(c for c, _ in a), "record degree")
        dual(t, sample)
        for i in range(4):
            moment = abs(sum(spin(character(1 << i), x) for x in sample))
            check((not moment) if not tier else tier*moment <= len(sample), "dual bias")
        values = [sum(k*spin(t ^ col, x) for col, k in q) for x in range(16)]
        check(all(v+sum(k*spin(col, x) for col, k in a) >= den for x, v in enumerate(values)), "primal bound")
        if tier:
            check(sum(abs(k) for _, k in a) == den*tier and
                  all(c in {character(1 << i) for i in range(4)} for c, _ in a), "linear offset")
            continue
        success = []
        for mask in pairs:
            indices = [i for i in range(4) if (mask >> i) & 1]
            three = character(15 ^ (1 << indices[1]))
            for parity in (0, 1):
                pts = [x for x in range(16) if (x & mask).bit_count() % 2 == parity]
                if abs(sum(spin(t ^ three, x) for x in pts)) == 8:
                    success.append((pts, parity))
        if success:
            check((sample, int(t != 0x1ee1)) in success, "plane sample")
            hits.append(t)
        else:
            outliers.append(t)
            z = [x ^ (8 if t == 0x1681 else 4) for x in sample]
            check(len(z) == 12 and len(set(z)) == 10 and
                  all(F(sum(spin(character(m), x) for x in z), 12) == F(1, 3) for m in pairs) and
                  sum(spin(character(15), x) for x in z) == -4, "ten-point dual")
        if any(all(v >= den*(1+spin(character(m), x)) for x, v in enumerate(values)) for m in pairs):
            offsets.append(t)
        else:
            check(t in extras and all(0 <= x < 16 for x in extras[t]), "missing separator")
            dual(t, extras[t])
            check(all(sum(1+spin(character(m), x) for x in extras[t]) > 0 for m in pairs), "separator")
    check(len(hits) == 16 and outliers == [0x1681, 0x19e1], "hyperplane count")
    check(offsets == [0x0693, 0x0697, 0x069f, 0x1698, 0x169a, 0x169e, 0x1be4]
          and offsets == ast.literal_eval(re.search(r"def seven.*?(\[[^]]+\])", raw)[1])
          and len(extras) == 11, "seven offsets")


def truth_tables():
    for a, b, c, d in product((0, 1), repeat=4):
        x = a+2*b+4*c+8*d
        for t, mask, y in [(0x03fc, 6, 1 ^ (b & c) ^ d), (0x01fe, 7, 1 ^ (a & b & c) ^ d),
                           (0x3cc3, 0, 1 ^ b ^ c ^ d), (0x1ee1, 3, (a & b) ^ c ^ d),
                           (0x06f9, 4, 1 ^ ((a ^ b) & c) ^ d), (0x7888, 0, (a & b) ^ (c & d)),
                           (0x1be4, 0, (c if a else b) ^ d)]:
            check(spin(t, x ^ mask) == (-1)**y, "truth table")
        w = b ^ c
        check((b ^ w) == c and spin(0x1be4, x) == spin(0x1ee1, 1-a + 2*(1-w) + 4*b + 8*d),
              "matched shear")
        za, zb, zc, zd = [(-1)**i for i in (a, b, c, d)]
        check(spin(0x7888, x)*(1+za+zb)*(1+zc+zd) >= 1, "bent threshold")
        check(spin(0x069f, x)*(-zc-zd) == 1+zc*zd, "triangle signal")
        check(spin(0x1be4, x)*zd*(zb+zc) == 1+zb*zc, "mux identity")
    check(all(abs(sum(spin(0x7888 ^ character(m), x) for x in range(16))) == 4 for m in range(16)),
          "bent spectrum")
    # Exhaust all two-row binary systems on four variables, including deficient systems.
    for u, v in product(range(16), repeat=2):
        kernel = [x for x in range(16) if (x & u).bit_count() % 2 == (x & v).bit_count() % 2 == 0]
        rows = [tuple((x >> k) & 1 for x in kernel) for k in range(4)]
        span = {0, u, v, u ^ v}
        for i in range(4):
            check((not any(rows[i])) == (1 << i in span), "zero column")
            for j in range(4):
                check((rows[i] == rows[j]) == (((1 << i) ^ (1 << j)) in span), "identical columns")
        live = {row for row in rows if any(row)}
        for k, x in enumerate(kernel):
            z = {row: row[k] for row in live}
            check(sum(z.get(row, 0) << j for j, row in enumerate(rows)) == x, "kernel projection")


def main():
    check(os.sched_getaffinity(0) == {3}, "run pinned to CPU 3")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    files = {p.name: p.read_text() for p in [*FRONT.glob("Track86*.lean"), HERE/AUDIT]}
    for path in HERE.iterdir():
        if path.suffix in {".lean", ".py", ".md"}:
            check(URI not in path.read_text().lower(), "URL " + path.name)
    python_usage(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (26, 105, 99), "inventory totals")
    print(f"PASS CPU 3, hashes 3/3, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data)} category-checked negative controls")
    schur(envelopes(files))
    print("PASS 14 endpoint cubics with and without mesh, Schur ranks 2/4/6, 3 exact signed passes")
    goldreich()
    for n, r in [(1, 3), (3, 3), (4, 3), (3, 4), (3, 5), (7, 3)]:
        uv(n, r)
    print("PASS Goldreich pivots 1/4, UV pivots 1/6, 6 product-law Grams through dimension 190")
    plane()
    print("PASS 2 x PG(2,4), cyclic and field models, 22156/22156 low weights each, triples and bias 1/4")
    truth_tables()
    atlas(files)
    print("PASS kernels 256/256, packed substitutions, bent spectrum, 16/18 planes, 2/18 ten-point, 7/18 offsets")


if __name__ == "__main__":
    main()
