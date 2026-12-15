"""Independent finite certificates and fail-closed source checks. Python stdlib only."""

import ast
from dataclasses import dataclass
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations, product
from math import comb
from operator import xor
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LIB = ROOT / "RhoFloor" / "Frontier"
FROZEN = ROOT / "sketches" / "blueprints" / "alien_hunter_13b"
HASHES = {
    "ALIEN_HUNT_13B.md": "d8afb6855c92403a52121f46bdfd0ddf0480c676096c035a09a310dac0a889fe",
    "REVERSIBILITY_PROOFS_13B.md": "14c38c42d7ba19974f3ca852138647074a30d15fbf001796173c2d22848895ba",
    "probe_alien13b.py": "60c1871eea284b6ef92c1050f23af59727291416dbda740090c3342222b2e444",
}
BANNED = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
          "implemented"+"_by", "ext"+"ern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
LOCAL = "file" + "://"
CAP = "track84_master_capstone"
NS = "RhoFloor.Track84"
UMBRELLA = "Track84"
# The seal supplements semantic checks. An unfamiliar extension of the source grammar fails closed.
SEAL = "7bf47f334f4affb4e28aeb04ae4da5f19cb7705e6a4c71908ed82944910e55e9"


def check(ok, category, info=""):
    if not ok:
        raise ValueError(category, info)


def protected(data):
    check({k: sha256(v).hexdigest() for k, v in data.items()} == HASHES, "frozen")


def raw(text, name):
    check(len(text.splitlines()) < 1500, "length", name)
    check(LOCAL not in text.lower(), "uri", name)
    check(not any(word in text.lower() for word in BANNED), "token", name)


def blank(src):
    """Erase nested comments, strings and character literals while preserving newlines, offsets and escaped names."""
    out = list(src)
    i = 0
    while i < len(src):
        a = i
        if src.startswith("--", i):
            i = src.find("\n", i)
            if i < 0:
                i = len(src)
        elif src.startswith("/-", i):
            depth = 1
            i += 2
            while depth:
                check(i < len(src), "lex")
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif src[i] == '"':
            i += 1
            while i < len(src) and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            check(i < len(src), "lex")
            i += 1
        elif src[i] == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_'!?»")):
            j = i + 1
            if j < len(src) and src[j] == "\\":
                j += 1
                check(j < len(src), "lex")
                if src[j] == "x":
                    j += 3
                elif src[j] == "u":
                    j += 5
                elif src[j] == "U":
                    j += 9
                else:
                    j += 1
                check(j < len(src) and src[j] == "'", "lex")
                i = j + 1
            elif j + 1 < len(src) and src[j] not in ("\n", "'") and src[j+1] == "'":
                i = j + 2
            else:
                i += 1
                continue
        elif src[i] == "«":
            i = src.find("»", i + 1) + 1
            check(i > a, "lex")
            continue
        else:
            i += 1
            continue
        for j in range(a, i):
            if out[j] != "\n":
                out[j] = " "
    return "".join(out)


ID = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
NAME = ID + r"(?:\." + ID + r")*"
MOD = r"(?:private|public|protected|noncomputable|partial|meta|scoped|local)"
ATTR = r"@\[(?:[^\[\]]|\[(?:[^\[\]]|\[[^\[\]]*\])*\])*\]"
DECL = re.compile(
    rf"^[ \t]*(?:{ATTR}\s*)*(?P<mods>(?:{MOD}\s+)*)"
    rf"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class)\s+(?P<name>{NAME})",
    re.MULTILINE,
)
COMMAND = re.compile(r"^[ \t]*(?:namespace|section|end|open|variable|omit|include|attribute)\b.*", re.M)
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.M)
TOKEN = re.compile(NAME)
STRUCT_FIELD = re.compile(rf"^\s+({ID})\s*(?::|\()", re.M)


def clean(name):
    return name.replace("«", "").replace("»", "")


def qualify(prefix, name):
    if name.startswith("_root_."):
        return name[7:]
    return f"{prefix}.{name}" if prefix else name


@dataclass(frozen=True)
class Decl:
    mod: str
    pos: int
    path: str
    kind: str
    private: bool
    protected: bool
    scope: str
    opened: tuple
    variables: str
    body: str


def balanced_angle(text, start):
    depth, pos = 0, start
    while pos < len(text):
        ch = text[pos]
        if ch == "⟨":
            depth += 1
        elif ch == "⟩":
            depth -= 1
            if depth == 0:
                return text[start+1:pos], pos + 1
        pos += 1
    return text[start+1:], len(text)


def bracket_depth(prefix):
    depth = 0
    for ch in prefix:
        if ch in "({[⦃":
            depth += 1
        elif ch in ")}]⦄":
            depth = max(0, depth - 1)
    return depth


def line_indent(text, pos):
    ls = text.rfind("\n", 0, pos) + 1
    i = ls
    while i < len(text) and text[i] in " \t":
        i += 1
    return i - ls


def subblock_end(text, pos, strict_less=False):
    """End of a tactic or expression sub-block anchored at `pos`."""
    ind = line_indent(text, pos)
    ls = text.rfind("\n", 0, pos) + 1
    prefix_depth = bracket_depth(text[ls:pos])
    depth, i = 0, pos
    while i < len(text):
        ch = text[i]
        if ch in "({[⦃":
            depth += 1
        elif ch in ")}]⦄":
            if depth == 0 and prefix_depth > 0:
                return i
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0 and not strict_less:
            return i
        elif ch == "\n" and depth == 0:
            j = i + 1
            while j < len(text) and text[j] in " \t":
                j += 1
            if j < len(text) and text[j] != "\n":
                next_ind = j - (i + 1)
                if (next_ind < ind) if strict_less else (next_ind <= ind):
                    return i
        i += 1
    return len(text)


def signature_end(text, start=0):
    depth, pos = 0, start
    while pos < len(text):
        ch = text[pos]
        if ch in "({[⦃":
            depth += 1
        elif ch in ")}]⦄":
            depth = max(0, depth - 1)
        elif ch in (":", "←") and depth == 0:
            return pos
        pos += 1
    return start


@lru_cache(maxsize=1000)
def binders(variables, body):
    """Collect local binder names and position-scoped receiver types."""
    combined = variables + "\n" + body
    vlen = len(variables) + 1
    decl_sig_end = vlen + signature_end(body, 0)
    names, events = set(), []

    def record(pos, ident, ty=None, end=None):
        c = clean(ident)
        if c and c != "_" and c != "rfl":
            names.add(c)
            events.append((pos, len(combined) if end is None else end, c, ty))

    def scan_untyped_header(text, base, start, end=None):
        sig_stop = signature_end(text, start)
        if sig_stop <= start:
            return
        head = text[start:sig_stop]
        for g in re.finditer(rf"[\(\{{⦃]\s*({ID}(?:\s+{ID})*)\s*[\)\}}⦄]", head):
            for b in re.findall(ID, g[1]):
                record(base + start + g.start(), b, None, end)
        if text[sig_stop:sig_stop+2] == ":=":
            bare = re.sub(r"[\(\{⦃\[][^()\{\}⦃⦄\[\]]*[\)\}⦄\]]", " ", head)
            for b in re.findall(ID, bare):
                record(base + start, b, None, end)

    # 1. Typed binders: optional type name handles `(hn : 1 ≤ N)` and `(h : (A ∧ B) ∨ C)`.
    for m in re.finditer(rf"[\(\{{⦃\[]\s*({ID}(?:\s+{ID})*)\s*:(?!=)\s*({NAME})?", combined):
        ty = clean(m[2]) if m[2] else None
        end = len(combined) if m.start() < decl_sig_end else subblock_end(combined, m.start())
        for b in re.findall(ID, m[1]):
            record(m.start(), b, ty, end)

    # 2. Untyped declaration, have, and let header binders.
    scan_untyped_header(body, vlen, 0)
    for m in re.finditer(rf"\b(?:have|let)\s+(?:rec\s+)?{ID}\b", body):
        scan_untyped_header(body, vlen, m.end(), subblock_end(combined, vlen + m.start()))

    # 3. Scoped `let`/`have` explicit type annotations.
    for m in re.finditer(rf"\b(?:let|have)\s+(?:rec\s+)?({ID})\s*:(?!=)\s*({NAME})?", combined):
        end = subblock_end(combined, m.start(), strict_less=True)
        record(m.start(), m[1], clean(m[2]) if m[2] else None, end)

    # 4. Lambda headers (`fun ... =>`, `λ ... =>`) with bare, typed, tuple, or angle binders.
    for m in re.finditer(r"(?:\bfun\b|λ)(.*?)=>", combined, re.S):
        if "\n\n" in m[1]:
            continue
        header, pos = m[1], m.start()
        end = subblock_end(combined, pos)

        def strip_group(gm):
            lhs = gm[1].split(":", 1)[0]
            rhs = gm[1].split(":", 1)[1] if ":" in gm[1] else ""
            ty_m = re.match(rf"\s*({NAME})", rhs)
            ty = clean(ty_m[1]) if ty_m else None
            for b in re.findall(ID, lhs):
                record(pos + gm.start(), b, ty, end)
            return " "

        rest = re.sub(r"[\(\{⦃]([^()\{\}⦃⦄]*)[\)\}⦄]", strip_group, header)
        for gm in re.finditer(r"⟨([^⟩]*)⟩", rest):
            for b in re.findall(ID, gm[1]):
                record(pos + gm.start(), b, None, end)
        rest = re.sub(r"⟨[^⟩]*⟩", " ", rest)
        for b in re.findall(ID, rest.split(":", 1)[0]):
            record(pos, b, None, end)

    # 5. Match / induction / cases branch patterns `| pat =>`.
    for m in re.finditer(r"\|([^|⇒=\n]*?)=>", combined):
        for b in re.findall(ID, m[1]):
            record(m.start(), b, None)

    # 6. Tactic and expression binders (including `rcases ... with ... | ...`, `case`, `induction`).
    for pat in (
        rf"(?:∑|∏|⨆|⨅)\s*({ID})",
        rf"\b(?:have|let|suffices|set|by_cases|by_contra!?|for)\s+(?:rec\s+)?({ID})",
        rf"\b(?:cases|if)\s+({ID})\s*:(?!=)",
        rf"\bgeneralize\b[^\n;]*?=\s*({ID})",
        rf"\bcase\s+(?:_|\.?{NAME})((?:[ \t]+{ID})+)[ \t]*=>",
        rf"\bchoose\s+([^\n]+?)\s+using\b",
        rf"\bext\s+({ID}(?:[ \t]+{ID})*)",
        rf"\bnext\s+({ID}(?:[ \t]+{ID})*)\s*=>",
        rf"\b(?:let|have)\s*\(([^):\n]+)\)\s*:=",
        r"(?:∀|∃!?)\s*([^:=→\n,∈⦃\(\{]+)",
        r"\b(?:intro|rintro|rename_i)\b([^\n;:=]*)",
        r"\bobtain\b([^\n;]*?)(?::=|$)",
        rf"(?m)^[ \t]+{ID}((?:[ \t]+{ID})+)[ \t]*:=",
    ):
        for m in re.finditer(pat, combined):
            chunk = re.sub(r":[^,\)\]⟩;]*", " ", m[1])
            for b in re.findall(ID, chunk):
                record(m.start(), b, None)
    for m in re.finditer(
        r"\brcases\b(?:(?!\bwith\b)[\s\S]){0,300}\bwith\s+([^\n;]*(?:\n[ \t]*\|[^\n;]*)*)",
        combined,
    ):
        for b in re.findall(ID, m[1]):
            record(m.start(), b, None)

    # 7. Nested angle-bracket destructuring (`obtain`/`rintro`/`let`/`have`/`fun`/`∀`/`∃` `⟨...⟩`).
    for m in re.finditer(r"(?:\bobtain\b|\brintro\b|\blet\b|\bhave\b|\bfun\b|[∀∃])\s*", combined):
        if m.end() < len(combined) and combined[m.end()] == "⟨":
            inner, _ = balanced_angle(combined, m.end())
            for b in re.findall(ID, inner):
                record(m.start(), b, None)
    for m in re.finditer(r"⟨([^⟩\n:=]+)⟩\s*:=", combined):
        for b in re.findall(ID, m[1]):
            record(m.start(), b, None)

    events.sort(key=lambda e: e[0])
    return frozenset(names), tuple(events), vlen


def receiver_type(events, var, pos):
    active = None
    for start, end, name, ty in events:
        if start >= pos:
            break
        if name == var and pos < end:
            active = ty
    return active


@lru_cache(maxsize=160)
def parse(mod, src):
    raw(src, mod)
    code = blank(src)
    decls = list(DECL.finditer(code))
    for group in (("theorem", "lemma"), ("def", "abbrev")):
        count = len(re.findall(r"\b(?:" + "|".join(group) + r")\b", code))
        check(count == sum(m["kind"] in group for m in decls), "inventory", mod)
    result = []
    scopes, opened, variables = [], [], []
    commands = list(COMMAND.finditer(code))
    ci = 0
    for i, match in enumerate(decls):
        while ci < len(commands) and commands[ci].start() < match.start():
            cmd = commands[ci].group().strip()
            words = cmd.split()
            if words[0] in ("namespace", "section"):
                scopes.append((clean(words[1]) if words[0] == "namespace" else "",
                               len(opened), len(variables)))
            elif words[0] == "end" and scopes:
                _, op, var = scopes.pop()
                del opened[op:]
                del variables[var:]
            elif words[0] == "open" and not cmd.endswith(" in"):
                opened.extend(clean(w) for w in words[1:] if re.fullmatch(NAME, w))
            elif words[0] == "variable":
                variables.append(cmd)
            ci += 1
        stop = decls[i+1].start() if i+1 < len(decls) else len(code)
        if ci < len(commands):
            stop = min(stop, commands[ci].start())
        scope = ".".join(p for p, _, _ in scopes if p)
        name = clean(match["name"])
        path = ".".join(p for p in (scope, name) if p)
        body = code[match.end():stop]
        modifiers = match["mods"].split()
        result.append(Decl(mod, match.start(), path, match["kind"], "private" in modifiers,
                           "protected" in modifiers, scope, tuple(opened), "\n".join(variables), body))
    imports = tuple(x.split(".")[-1] for x in IMPORT.findall(code)
                    if x.startswith("RhoFloor.Frontier.Track84"))
    return imports, tuple(result)


def graph_closure(graph):
    closure = {}

    def visit(m, stack):
        check(m in graph and m not in stack, "import", m)
        if m not in closure:
            deps = set(graph[m])
            for d in graph[m]:
                deps.update(visit(d, stack | {m}))
            closure[m] = deps
        return closure[m]

    for key in graph:
        visit(key, set())
    return closure


def visible(target, use, closure):
    if target.mod == use.mod:
        return target.pos < use.pos
    return not target.private and target.mod in closure[use.mod]


def scope_prefixes(use):
    ns = use.scope.split(".") if use.scope else []
    paths = [".".join(ns[:k]) for k in range(len(ns), -1, -1)]
    return paths + [qualify(p, op) for op in use.opened for p in paths]


def unused(decls, closure):
    definitions = [d for d in decls if d.kind in ("def", "abbrev")]
    pool, fields = {}, set()
    for d in decls:
        pool.setdefault(d.path, []).append(d)
        if d.kind in ("structure", "class", "inductive"):
            for name in STRUCT_FIELD.findall(d.body):
                fields.add((d.path, clean(name)))
    last_names = {d.path.rsplit(".", 1)[-1] for d in definitions}
    used = set()
    for use in decls:
        bound, events, vlen = binders(use.variables, use.body)
        prefixes = scope_prefixes(use)

        def resolve(name):
            if name.startswith("_root_."):
                cands = [d for d in pool.get(name[7:], ()) if visible(d, use, closure)]
                if not cands:
                    return None
                local = [d for d in cands if d.mod == use.mod]
                return (local or cands)[-1]
            for prefix in prefixes:
                full = qualify(prefix, name)
                cands = [d for d in pool.get(full, ())
                         if visible(d, use, closure) and not (d.protected and "." not in name)]
                if cands:
                    local = [d for d in cands if d.mod == use.mod]
                    return (local or cands)[-1]
            return None

        for token in TOKEN.finditer(use.body):
            name = clean(token.group())
            if name.rsplit(".", 1)[-1] not in last_names:
                continue
            left = use.body[:token.start()]
            right = use.body[token.end():]
            trimmed = left.rstrip()
            if left.endswith("."):
                continue
            assignment = re.match(r"\s*:=", right)
            in_type = (use.kind in ("theorem", "lemma") and ":=" not in left
                       and bracket_depth(left) == 0
                       and not trimmed.endswith(("(", "{", ","))
                       and not re.search(r"\bwith$", trimmed))
            if assignment and not in_type:
                continue
            line_start = left.rfind("\n") + 1
            if (re.match(r"^[ \t]+$", left[line_start:])
                    and re.match(rf"(?:[ \t]+{ID})+[ \t]*:=", right)):
                continue
            if use.kind in ("structure", "class", "inductive"):
                if re.match(r"\s*:", right) or trimmed.endswith("|"):
                    continue
            if re.search(r"(?:\blet|\bhave|\bintro|\bobtain|\bfun|\brename_i)\s*$", left):
                continue
            if re.search(r"(?:^|\n)\s*(?:\||case\b)[^=\n]*$", left) and "=>" in right.split("\n")[0]:
                continue
            head, dot, tail = name.partition(".")
            if head in bound:
                if not dot or "." in tail or tail in bound:
                    continue
                rty = receiver_type(events, head, vlen + token.start())
                if not rty or rty in bound:
                    continue
                owner = resolve(rty)
                if not owner or owner.kind not in ("structure", "class", "inductive"):
                    continue
                if (owner.path, tail) in fields:
                    continue
                target = resolve("_root_." + owner.path + "." + tail)
                if not target or target.kind not in ("def", "abbrev"):
                    continue
                if any(d.private != target.private for d in pool[target.path]):
                    continue
                sig = target.body.split(":=", 1)[0]
                if not re.search(rf"\b{re.escape(owner.path.rsplit('.', 1)[-1])}\b", sig):
                    continue
                used.add(target)
                continue
            target = resolve(name)
            if target and target.kind in ("def", "abbrev"):
                if dot or not any(d.private != target.private for d in pool[target.path]):
                    used.add(target)
    return [d.path for d in definitions if d not in used]


def inventory(files, audit, seal=True):
    raw(audit, "Audit")
    parsed = {mod: parse(mod, src) for mod, src in files.items()}
    graph = {m: x[0] for m, x in parsed.items()}
    check(UMBRELLA in graph and sorted(graph[UMBRELLA]) == sorted(set(files) - {UMBRELLA}),
          "import")
    exports = re.findall(r"^public\s+import\s+RhoFloor\.Frontier\.(Track84\w+)$",
                         blank(files[UMBRELLA]), re.M)
    check(sorted(exports) == sorted(graph[UMBRELLA]), "import")
    closure = graph_closure(graph)
    decls = [d for _, ds in parsed.values() for d in ds]
    public = [d for d in decls if d.kind in ("theorem", "lemma") and not d.private]
    cap = [d for d in public if d.mod == UMBRELLA]
    check([d.path for d in cap] == [NS + "." + CAP], "umbrella")
    expected = [d.path for d in public if d.mod != UMBRELLA]
    check(len(expected) == len(set(expected)), "inventory")
    sides = cap[0].body.split(":=")
    check(len(sides) == 2, "capstone")
    types = [NS + "." + clean(x) for x in re.findall(r"type_of%\s*@(" + NAME + ")", sides[0])]
    proofs = [NS + "." + clean(x) for x in re.findall(r"@(" + NAME + ")", sides[1])]
    check(sorted(types) == sorted(expected), "coverage", (set(types) ^ set(expected), len(types),len(expected)))
    leaves = [x.removeprefix(NS + ".") for x in types]
    want_type = ":" + "∧".join("(type_of%@" + name + ")" for name in leaves)
    want_body = "⟨" + ",".join("@" + name for name in leaves) + "⟩"
    check(proofs == types and "".join(sides[0].split()) == want_type
          and "".join(sides[1].split()) == want_body, "capstone")
    check(re.findall(chr(96) + r"(RhoFloor\.Track84\.[\w'!?]+)", audit)
          == types + [NS + "." + CAP], "audit")
    for marker in ("importAll := true", "level := .private", "trustLevel := 0",
                   "env.checked.get.constants", "declRangeExt.find?", "getProjectionFnInfo?",
                   "isGeneratedHelper", "value.getUsedConstants", "dependencies env names",
                   "isDefEq actual wanted", "witness.isConstOf n", "isPrivateName n",
                   "sourceCompThms.size == expected.size", "umbrellaSourceThms == #[capstoneName]",
                   "deadDefs.isEmpty", "reached.contains n", "sourceDefs.push n",
                   f"count == {len(graph)}", "propext", "Classical.choice", "Quot.sound"):
        check(marker in blank(audit), "audit", marker)
    dead = unused(decls, closure)
    check(not dead, "unused", dead)
    if seal:
        digest = sha256((audit + "".join(m + files[m] for m in sorted(files))).encode()).hexdigest()
        check(digest == SEAL, "seal", digest)
    return len(types), len(decls)


def bits(value, n):
    return [(value >> i) & 1 for i in range(n)]


def pack(xs):
    return sum(v << i for i, v in enumerate(xs))


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def anf(table):
    result = list(table)
    for j in range((len(table)-1).bit_length()):
        for i in range(len(table)):
            if i >> j & 1:
                result[i] ^= result[i ^ (1 << j)]
    return result


def homogeneous_rank(table, d):
    coeffs = anf(table)
    check(not any(x and i.bit_count() > d for i, x in enumerate(coeffs)), "degree", d)
    return rank(x for i, x in enumerate(coeffs) if i.bit_count() == d)


def forward(c, x, m):
    return x ^ (c & ((x >> 1) | ((x & 1) << (m-1))))


def back(c, y, m, shorten=False):
    out = [0] * m
    for j in range(1, 2*m - int(shorten)):
        i = (-j) % m
        out[i] = ((y >> i) & 1) ^ (((c >> i) & 1) & out[(i+1) % m])
    return pack(out)


def cyclic_checks(shorten=False):
    for m in range(2, 9):
        for c, x in product(range(1 << m), repeat=2):
            y = forward(c, x, m)
            z = back(c, y, m, shorten)
            check(forward(c, z, m) == y and (c == (1 << m)-1 or z == x), "cycle", (m, c, x))
        for i in range(m):
            q = 1 << ((i-1) % m)
            col = reduce(xor, (back(c, y, m) for c in range(1 << m) if not c & q for y in (0, q)))
            check(col == 1 << i, "cyclic rank", (m, i))
    vals = [back(c, 3*w, 3) for w in (0, 1) for c in range(8)]
    check((reduce(xor, vals) & 3).bit_count() == 1, "quartic")
    print("cyclic m=2..8 all inputs, identity cubes and quartic obstruction")


def breaker_checks(fault=False):
    cases = 0
    for m in range(3, 9):
        for t in range(2, m):
            marks = [j*m//t for j in range(t)]
            gap = (m+t-1)//t
            check(len(set(marks)) == t and max(y-x for x, y in zip(marks, marks[1:]+[m])) == gap,
                  "spacing")
            for a in marks:
                mask = sum(1 << j for j in marks if j != a)
                image = set()
                for u in range(1 << (m-1)):
                    c = (u & ((1 << a)-1)) | ((u >> a) << (a+1))
                    c |= (int((c & mask) != mask) ^ fault) << a
                    check(c < (1 << m)-1, "breaker")
                    for x in range(1 << m):
                        y = forward(c, x, m)
                        check(back(c, y, m) == x, "inverse")
                        saved = x & 1
                        w = x
                        for i in range(m):
                            v = (w >> (i+1)) & 1 if i+1 < m else saved
                            w ^= (v & (c >> i)) << i
                        check(w == y, "saved bit")
                        image.add((u << m) | y)
                check(len(image) == 1 << (2*m-1), "permutation")
                cases += 1
    check(2*64-2*6-(64+5)//6 == 105 and 3*68 < 2*105, "cliff")
    print(f"bijections m=3..8, all {cases} mark choices, inverse and saved-bit sweeps")


def lane(s, copy, hidden):
    return copy ^ hidden ^ ((hidden.bit_count() & 1) << (s-1))


def mds(s, a, b, c, d):
    return a, b, lane(s, a, c) & lane(s, b, d)


def dispatch(s, a, b, g, fault=False):
    def move(x, order):
        q = (x ^ g).bit_count() & 1
        r = g
        for i in order[:-1]:
            carry = q & (g >> i)
            r ^= (carry ^ q) << i
            q = carry
        return r ^ (q << order[-1])

    lo = move(a, list(range(s)))
    hi = move(b, list(range(s)) if fault else list(reversed(range(s))))
    mask = (1 << (s-1)) - 1
    return a, b, (a ^ lo) & mask, (b ^ hi) & mask


def mds_checks(fault=False):
    for s in range(3, 6):
        for a, b in product(range(1 << s), repeat=2):
            for c, d in product(range(1 << (s-1)), repeat=2):
                y = mds(s, a, b, c, d)
                check(mds(s, *dispatch(s, *y, fault)) == y, "dispatch")
    for s, copies in product(range(3, 9), (1, 2, 3, 7)):
        a = (1 << (s-1)) - 1
        unit = (1 << s) - 1
        for block, side, j in product(range(copies), range(2), range(s-1)):
            corners, column = [], 0
            for hole, v in product((s-1, j), range(2)):
                src = [a, a, unit ^ (1 << hole)]
                src[side] ^= v << (s-1)
                inp = dispatch(s, *src)
                check(mds(s, *inp) == tuple(src), "image")
                corners.append(src[0] | src[1] << s | src[2] << (2*s))
                for ell in range(2):
                    read = lane(s, inp[ell], inp[2+ell])
                    check(read == (unit ^ ((1 ^ (v if ell == side else 0)) << hole)), "forced")
                    column ^= (read & a) << ((block*2+ell)*(s-1))
            check(reduce(xor, corners) == 0 and column == 1 << ((block*2+side)*(s-1)+j),
                  "mds identity")
        rows = []
        for block, i in product(range(copies), range(s)):
            rows.append(reduce(xor, (mds(s, a << i, b << i, 0, 0)[2] << (block*s)
                                     for a, b in product(range(2), repeat=2))))
        check(rows == [1 << j for j in range(copies*s)], "mds forward")
    print("parity exhaustive s=3..5, both identity matrices s=3..8, copies 1,2,3,7")


def sl2_checks(fault=False):
    checks = 0
    for a, b, c, d in product(range(2), repeat=4):
        if a*d ^ b*c != 1:
            continue
        for u, v in product(range(2), repeat=2):
            table = [(u ^ a*x ^ b*y) & (v ^ c*x ^ d*y) for x, y in product(range(2), repeat=2)]
            p, q, r, _ = table
            check(sum(table) == 1 and p == ((q ^ p) & (r ^ p)) ^ fault, "sl2")
            checks += 1
    check(checks == 24, "matrix count")
    # Coefficients of the two variable slopes are arbitrary linear forms in three bits.
    good = 0
    for slopes in product(range(8), repeat=4):
        for x in range(8):
            a, b, c, d = ((x & l).bit_count() & 1 for l in slopes)
            if ((1 ^ a) * (1 ^ d) ^ b*c) != 1:
                break
        else:
            good += 1
            check(rank(slopes) <= 1, "matrix span")
    check(good == 36, "matrix count")
    print("SL2 all 6 invertible matrices, 24 translates and 4096 affine matrix families")


def gf_mul(a, b, modulus):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return result


def inv_circuit(x, fault=False):
    a, b, c, d = bits(x, 4)
    p = b*c
    q = (p ^ a ^ b ^ c)*d
    r = (a ^ b ^ c)*(1 ^ a ^ b ^ d ^ p)
    s = (1 ^ a ^ c ^ p)*(b ^ c ^ q)
    t = (b ^ d)*(b ^ c ^ p ^ q ^ s) ^ fault
    return pack([a ^ b ^ d ^ q ^ r, b ^ d ^ s, d ^ q ^ r ^ t, b ^ c ^ d ^ q])


def pair_check(table, width, d, expected):
    mask = (1 << width)-1
    both = [table[x & mask] | table[x >> width] << width for x in range(1 << (2*width))]
    check(homogeneous_rank(both, d) == 2*width, "joint rank")
    check(2*width+2 == expected, "joint cost")


def inverse_checks(fault=False):
    table = [inv_circuit(x, fault) for x in range(16)]
    check(table[0] == 0 and all(gf_mul(x, table[x], 19) == 1 for x in range(1, 16)), "gf16")
    pair_check(table, 4, 3, 10)
    for n, mod in ((3, 11), (5, 37), (7, 131)):
        size = 1 << n
        gold = [gf_mul(gf_mul(x, x, mod), x, mod) for x in range(size)]
        check(len(set(gold)) == size, "gold")
        for a in range(1, size):
            rows = [pack(((gold[1 << i] ^ gold[1 << j] ^ gold[(1 << i) ^ (1 << j)]) & a)
                         .bit_count() & 1 for j in range(n)) for i in range(n)]
            check(rank(rows) == n-1, "gold rank")
        check(homogeneous_rank([gold.index(y) for y in range(size)], (n+1)//2) == n, "power")
    print("GF16 inversion 16 inputs and 256 pairs, Gold polar and inverse ranks n=3,5,7")


def chi_checks(fault=False):
    for m in range(1, 6):
        n = 2*m+1
        table = []
        for x in range(1 << n):
            a = bits(x, n)
            table.append(pack(a[i] ^ ((1 ^ a[(i+1) % n])*a[(i+2) % n]) for i in range(n)))
        inv = []
        for y in range(1 << n):
            a, b = bits(y, n), [0]*n
            for j in range(1, 3*m+2-int(fault)):
                i = -2*j % n
                b[i] = a[i] ^ ((1 ^ a[(i+1) % n])*b[(i+2) % n])
            inv.append(pack(b))
        check(all(inv[y] == x for x, y in enumerate(table)), "chi")
        check(homogeneous_rank(table, 2) == homogeneous_rank(inv, m+1) == n, "chi rank")
        if m == 2:
            pair_check(inv, 5, 3, 12)
    print("odd chi and scan inverse n=3,5,7,9,11, all 1024 inverse chi5 pairs")


def toffoli_checks(fault=False):
    for x in range(32):
        state = bits(x, 5) + [0]*2
        circuit = [(1, 2, 5), (3, 4, 6), (5, 6, 0), (3, 4, 6), (1, 2, 5)]
        for a, b, c in circuit[:5-int(fault)]:
            check(len({a, b, c}) == 3, "physical")
            state[c] ^= state[a]*state[b]
        check(pack(state) == x ^ int((x >> 1) == 15), "clean")
    # Every degree-three monomial has zero sum on a full four-dimensional face.
    for mask in range(32):
        if mask.bit_count() <= 3:
            check(sum((x & mask) == mask for x in range(0, 32, 2)) % 2 == 0, "midpoint")
    print("clean four-control X all 32 inputs, both scratch bits restored and midpoint parity")


def universal_checks(fault=False):
    for n in range(2, 6):
        size = 1 << n
        linear = [pack((u & x).bit_count() & 1 for x in range(size)) for u in range(size)]
        ones = (1 << size)-1
        rows = [linear[1 << i] & linear[1 << j] for i in range(n) for j in range(i, n)]
        check(rank(rows) == comb(n+1, 2), "universal rank")
        for a, u, v, c in product(range(size), range(size), range(size), range(2)):
            y = linear[a] ^ (ones*c) ^ (linear[u] & linear[v])
            const = y & 1
            col = [((y >> (1 << i)) & 1) ^ const for i in range(n)]
            q = [pack(((y >> ((1 << i) ^ (1 << j))) & 1) ^ col[i] ^ col[j] ^ const
                      for j in range(n)) for i in range(n)]
            p = next((row for row in q if row), 0)
            r = q[(p & -p).bit_length()-1] if p else 0
            l = pack(col) ^ (p & r)
            check(y == (linear[l] ^ (ones*const) ^ (linear[p] & linear[r]) ^ fault), "recover")
        check(n*(n-2)+2*(n-1+n*(n-1))+n <= 3*n*n+n-6, "budget")
    print("universal truth tables all specifications n=2..5, independent rank and recovery")


def mask_counterexample(fault=False):
    """An invertible shear with two independent rank-eight quadratic output parts."""
    n = 10
    h0 = {(1 << i) | (1 << (4+i)) for i in range(4)}
    h1 = {(1 << i) | (1 << (4+j)) for i in (0, 2)
          for i, j in ((i, i+1), (i+1, i), (i+1, i+1))}
    basis = [1 << i for i in range(n)]
    for terms in (h0, h1, h0 ^ h1):
        if fault:
            terms = {17}
        for a in range(1, 1 << n):
            cubic = set()
            for bit in basis:
                if bit & a:
                    cubic ^= {bit | mon for mon in terms if not bit & mon}
            blade = [sum(1 << (mon | bit) for mon in cubic if not mon & bit) for bit in basis]
            derivative = [sum(1 << (mon ^ bit) for mon in cubic if mon & bit) for bit in basis]
            check(rank(blade) == n-1 and rank(derivative) > 5, "mask")
    print("exterior counterexample 3 nonzero symbols, 1023 first masks each, both obstructions")


def python_inventory(text):
    """Verify every Python function is lexically reachable from module top-level."""
    tree = ast.parse(text)
    scope_types = (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef,
                   ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    locals_map, globals_map, nonlocals_map = {}, {}, {}
    type_scopes = {}
    func_bindings = {}
    all_funcs = []

    def type_param_scope(node):
        params = getattr(node, "type_params", ())
        if not params:
            return None
        key = ("type_params", id(node))
        if key not in type_scopes:
            type_scopes[key] = key
            locals_map[key] = {tp.name for tp in params}
            globals_map[key] = set()
            nonlocals_map[key] = set()
        return key

    def walk_type_params(node, walk_fn):
        for tp in getattr(node, "type_params", ()):
            for attr in ("bound", "default_value"):
                val = getattr(tp, attr, None)
                if val is not None:
                    walk_fn(val)

    def collect_scope(scope, stack):
        loc, glob, nonloc = set(), set(), set()
        locals_map[scope], globals_map[scope], nonlocals_map[scope] = loc, glob, nonloc

        def walk_decls(node, is_root=False):
            if not is_root and isinstance(node, scope_types):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    loc.add(node.name)
                    all_funcs.append(node)
                    func_bindings[(scope, node.name)] = node
                    for item in node.decorator_list:
                        walk_decls(item)
                    tp = type_param_scope(node)
                    inner_stack = stack + [scope] + ([tp] if tp else [])
                    walk_type_params(node, walk_decls)
                    for item in (*node.args.defaults,
                                 *(d for d in node.args.kw_defaults if d is not None)):
                        walk_decls(item)
                    if node.returns is not None:
                        walk_decls(node.returns)
                    for arg in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs,
                                *(a for a in (node.args.vararg, node.args.kwarg) if a is not None)):
                        if arg.annotation is not None:
                            walk_decls(arg.annotation)
                    collect_scope(node, inner_stack)
                    return
                if isinstance(node, ast.Lambda):
                    for item in (*node.args.defaults,
                                 *(d for d in node.args.kw_defaults if d is not None)):
                        walk_decls(item)
                    collect_scope(node, stack + [scope])
                    return
                if isinstance(node, ast.ClassDef):
                    loc.add(node.name)
                    for item in node.decorator_list:
                        walk_decls(item)
                    tp = type_param_scope(node)
                    inner_stack = stack + [scope] + ([tp] if tp else [])
                    walk_type_params(node, walk_decls)
                    for item in (*node.bases, *node.keywords):
                        walk_decls(item)
                    collect_scope(node, inner_stack)
                    return
                if isinstance(node, comp_types):
                    walk_decls(node.generators[0].iter)
                    collect_scope(node, stack + [scope])
                    return
            if isinstance(node, ast.TypeAlias):
                loc.add(node.name.id)
                type_param_scope(node)
                walk_type_params(node, walk_decls)
                walk_decls(node.value)
                return
            if isinstance(node, ast.Global):
                glob.update(node.names)
                return
            if isinstance(node, ast.Nonlocal):
                nonloc.update(node.names)
                return
            if isinstance(node, ast.NamedExpr):
                enclosing = scope
                if isinstance(scope, comp_types):
                    for s in reversed(stack):
                        if not isinstance(s, comp_types):
                            enclosing = s
                            break
                locals_map[enclosing].add(node.target.id)
                walk_decls(node.value)
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
                loc.add(node.id)
            elif isinstance(node, (ast.Import, ast.ImportFrom)):
                for alias in node.names:
                    loc.add(alias.asname or alias.name.split(".")[0])
            elif isinstance(node, ast.ExceptHandler) and node.name:
                loc.add(node.name)
            elif isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                loc.add(node.name)
            elif isinstance(node, ast.MatchMapping) and node.rest:
                loc.add(node.rest)
            if is_root and isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for stmt in scope.body:
                    walk_decls(stmt)
                return
            if is_root and isinstance(scope, ast.Lambda):
                walk_decls(scope.body)
                return
            if is_root and isinstance(scope, ast.ClassDef):
                for stmt in scope.body:
                    walk_decls(stmt)
                return
            for child in ast.iter_child_nodes(node):
                if is_root and isinstance(scope, comp_types) and child is scope.generators[0]:
                    walk_decls(child.target)
                    for cond in child.ifs:
                        walk_decls(cond)
                    continue
                walk_decls(child)

        if isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            for arg in (*scope.args.posonlyargs, *scope.args.args, *scope.args.kwonlyargs,
                        *(a for a in (scope.args.vararg, scope.args.kwarg) if a is not None)):
                loc.add(arg.arg)
        walk_decls(scope, True)
        loc.difference_update(glob)
        loc.difference_update(nonloc)

    collect_scope(tree, [])
    check(len({f.name for f in all_funcs}) == len(all_funcs), "python names")

    edges = {tree: set(), **{f: set() for f in all_funcs}}

    def resolve_name(name, stack):
        cur = stack[-1]
        if name in globals_map[cur]:
            return tree
        if name in nonlocals_map[cur]:
            for s in reversed(stack[1:-1]):
                if not isinstance(s, ast.ClassDef) and name in locals_map[s]:
                    return s
            return None
        if name in locals_map[cur]:
            return cur
        for s in reversed(stack[:-1]):
            if isinstance(s, ast.ClassDef):
                continue
            if name in locals_map[s]:
                return s
        return None

    def walk_loads(node, stack, owner):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for item in node.decorator_list:
                walk_loads(item, stack, owner)
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            for item in (*node.args.defaults,
                         *(d for d in node.args.kw_defaults if d is not None)):
                walk_loads(item, tp_stack, owner)
            if node.returns is not None:
                walk_loads(node.returns, tp_stack, owner)
            for arg in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs,
                        *(a for a in (node.args.vararg, node.args.kwarg) if a is not None)):
                if arg.annotation is not None:
                    walk_loads(arg.annotation, tp_stack, owner)
            for stmt in node.body:
                walk_loads(stmt, tp_stack + [node], node)
            return
        if isinstance(node, ast.Lambda):
            for item in (*node.args.defaults,
                         *(d for d in node.args.kw_defaults if d is not None)):
                walk_loads(item, stack, owner)
            walk_loads(node.body, stack + [node], owner)
            return
        if isinstance(node, ast.ClassDef):
            for item in node.decorator_list:
                walk_loads(item, stack, owner)
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            for item in (*node.bases, *node.keywords):
                walk_loads(item, tp_stack, owner)
            for stmt in node.body:
                walk_loads(stmt, tp_stack + [node], owner)
            return
        if isinstance(node, ast.TypeAlias):
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            walk_loads(node.value, tp_stack, owner)
            return
        if isinstance(node, comp_types):
            walk_loads(node.generators[0].iter, stack, owner)
            inner_stack = stack + [node]
            for cond in node.generators[0].ifs:
                walk_loads(cond, inner_stack, owner)
            for gen in node.generators[1:]:
                walk_loads(gen.iter, inner_stack, owner)
                for cond in gen.ifs:
                    walk_loads(cond, inner_stack, owner)
            if isinstance(node, ast.DictComp):
                walk_loads(node.key, inner_stack, owner)
                walk_loads(node.value, inner_stack, owner)
            else:
                walk_loads(node.elt, inner_stack, owner)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            target_scope = resolve_name(node.id, stack)
            callee = func_bindings.get((target_scope, node.id))
            if callee is not None and callee is not owner:
                edges[owner].add(callee)
            return
        for child in ast.iter_child_nodes(node):
            walk_loads(child, stack, owner)

    for stmt in tree.body:
        walk_loads(stmt, [tree], tree)

    reached = set()
    todo = [tree]
    while todo:
        cur = todo.pop()
        for nxt in edges[cur]:
            if nxt not in reached:
                reached.add(nxt)
                todo.append(nxt)
    for fn in all_funcs:
        check(fn in reached, "python unused", fn.name)
    return len(all_funcs)


def control_tests(files, audit, frozen, own):
    count = 0

    def reject(category, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError as err:
            check(err.args[0] == category, "wrong rejection", (category, err))
            count += 1
        else:
            raise RuntimeError("accepted mutation", category, args[-1] if len(args) == 1 else count)

    mod = "Track84Cost"
    marker = "namespace " + NS
    last = "end " + NS

    def change(module, text, first=False):
        source = files[module]
        if first:
            new = source.replace(marker, marker + "\n" + text + "\n", 1)
        else:
            new = source.replace(last, "\n" + text + "\n" + last, 1)
        check(source != new, "fixture")
        return files | {module: new}

    for word in BANNED:
        reject("token", inventory, change(mod, "-- " + word.upper()), audit, False)
    reject("uri", inventory, change(mod, "-- " + LOCAL + "local"), audit, False)
    reject("length", inventory, change(mod, "\n"*1500), audit, False)
    for header in ("lemma orphan", "@[simp]\nlemma\norphan", "protected noncomputable lemma orphan",
                   "@[tag [x, [y]]]\n@[simp]\npublic\nprotected\nlemma «escaped name»",
                   "local scoped meta partial lemma hidden", "lemma «odd name»"):
        reject("coverage", inventory, change(mod, header + " : True := trivial"), audit, False)
    for kind in ("lemma", "theorem"):
        reject("coverage", inventory, change(
            mod,
            "example : Char := '\"'\n"
            f"@[simp] public protected {kind} extra (n : Nat) : n + 0 = n := rfl\n"
            "example : Char := '\"'",
        ), audit, False)
    for header in ("unknown lemma extra : True := trivial", "unknown def extra := 1",
                   "unknown abbrev extra := Nat", "unknown theorem extra : True := trivial"):
        reject("inventory", inventory, change(mod, header), audit, False)
    reject("umbrella", inventory, change(UMBRELLA, "lemma extra : True := trivial"), audit, False)
    reject("unused", inventory, change("Track84Scale", "private def hn := 23", True), audit, False)
    for first in (False, True):
        for addition in (
            "@[inline]\nnoncomputable def dead := 1",
            "@[tag [a, [b]]]\nprivate\nnoncomputable def\n«unused name» := 1",
            "abbrev «A type» := Nat",
            "def recursive (x : Nat) := recursive x",
            "def recursive := 1\n-- recursive\nprivate theorem quiet : True := by trivial",
            "def orphan := 1\nprivate theorem boundHere (orphan : Nat) : orphan = orphan := rfl",
            "def orphan := 1\nprivate theorem letHere : True := by\n  let orphan := 0\n  trivial",
            "def orphan := 1\nprivate theorem named : True := by\n  exact helper (orphan := 1)",
            "def orphan := 1\nprivate theorem call : True := by\n  exact orphan.value",
            "def orphan := 1\nprivate theorem value : True := by\n  exact x.orphan",
            "def orphan := 1\nprivate theorem hidden : True := by\n  exact Other.orphan",
            "private def ghost := 23\nprivate theorem ok (h : (True ∧ True) ∨ True) : True := by\n"
            "  rcases h with ⟨_,_⟩ | ghost\n  · trivial\n  · exact ghost",
            "private def ih := 23\nprivate theorem ind (n : Nat) : n = n := by\n"
            "  induction n with\n  | zero => rfl\n  | succ k ih => exact congrArg Nat.succ ih",
            "private def z := 23\nprivate theorem lam : Nat → Nat → Nat := fun x z => z",
            "private def b := 23\nprivate theorem destr (h : True ∧ True) : True := by\n"
            "  have ⟨a, b⟩ := h\n  exact b",
            "private def b := 23\nprivate theorem letDestr (h : Nat × Nat) : Nat := by\n"
            "  let ⟨a, b⟩ := h\n  exact b",
            "private def h := 23\nprivate theorem parenTy (h : (True ∧ True) ∨ True) : True := by\n"
            "  cases h <;> trivial",
            "namespace Nested\nprivate def secret := 1\nend Nested\n"
            "namespace Nested\nprivate theorem inner (secret : Nat) : secret = secret := rfl\nend Nested",
            "structure Box where\n  v : Nat\ndef Box.op (p : Box) : Nat := p.v\n"
            "private theorem leaked (p : Nat) : True := by\n"
            "  have _ (p : Box) : Nat := p.v\n  let _ := p.op\n  trivial",
            "structure Box where\n  v : Nat\ndef Box.op (p : Box) : Nat := p.v\n"
            "namespace Inner\nstructure Box where\n  v : Nat\n"
            "private theorem shadowed (p : Box) : True := by\n  let _ := p.op\n  trivial\nend Inner",
            "structure Box where\n  v : Nat\ndef Box.op (p : Box) : Nat := p.v\n"
            "private theorem typeVarShadow (Box : Type) (p : Box) : True := by\n  let _ := p.op\n  trivial",
            "def val := 1",
            "def property := 1",
            "def gate := 1",
            "def trans := 1",
            "def comp := 1",
            "def symm := 1",
            "def outsider := 1\nnamespace Shadow\nprivate theorem call (outsider : Nat) :\n"
            "  outsider = outsider := rfl\nend Shadow",
            "structure TestRow where\n  fieldX : Nat\ndef fieldX := 1\n"
            "private theorem proj (p : TestRow) : p.fieldX = p.fieldX := rfl",
            "structure TestRow where\n  fieldX : Nat\ndef TestRow.fieldX := 1\n"
            "private theorem proj (p : TestRow) : p.fieldX = p.fieldX := rfl",
            "structure TestRow where\n  fieldX : Nat\ndef TestRow.op := 1\n"
            "private theorem proj (p : TestRow) (op : Nat) : p.op = p.op := rfl",
            "structure TestRow where\n  fieldX : Nat\ndef TestRow.op := 1\n"
            "private theorem proj (p : Nat) : p.op = p.op := rfl",
        ):
            reject("unused", inventory, change(mod, addition, first), audit, False)
    across = change(mod, "private def ghost := 1")
    child = "Track84Scan"
    across[child] = across[child].replace(last, "private theorem seen : ghost = ghost := rfl\n" + last)
    reject("unused", inventory, across, audit, False)
    backward = change(child, "def ghost := 1")
    backward[mod] = backward[mod].replace(last, "private theorem seen : ghost = ghost := rfl\n" + last)
    reject("unused", inventory, backward, audit, False)
    reject("unused", inventory, change(mod, "private theorem early : ghost = ghost := rfl\n"
                                       "def ghost := 1"), audit, False)
    reject("unused", inventory, change(mod, "namespace Island\ndef ghost := 1\nend Island\n"
                                       "private theorem blind : ghost = ghost := rfl"), audit, False)
    for text in (
        "def «kept name» := 1\nprivate theorem good : «kept name» = «kept name» := rfl",
        "structure Datum where\n  n : Nat\ndef Datum.ok (p : Datum) := p.n\n"
        "private theorem good (p : Datum) : p.ok = p.n := rfl",
        "/- nested /- lemma notReal -/ def fake -/\nprivate theorem ok : True := by\n"
        '  let _ := "lemma fake def nil"\n  trivial',
    ):
        inventory(change(mod, text), audit, False)
    cap = files[UMBRELLA]
    reject("coverage", inventory, files | {UMBRELLA: cap.replace("type_of% @", "type_of% @x", 1)},
           audit, False)
    reject("capstone", inventory, files | {UMBRELLA: cap.replace("⟨@", "⟨@x", 1)}, audit, False)
    reject("capstone", inventory, files | {UMBRELLA: cap.replace(" ∧", " ∨", 1)}, audit, False)
    reject("import", inventory, files | {UMBRELLA: cap.replace("public import", "import", 1)},
           audit, False)
    reject("import", inventory, files | {UMBRELLA: cap.replace("public import", "-- removed", 1)},
           audit, False)
    reject("import", inventory, files | {child: "public import RhoFloor.Frontier.Track84\n" + files[child]},
           audit, False)
    for item in ("trustLevel := 0", "getProjectionFnInfo?", "declRangeExt.find?", "importAll := true",
                 "level := .private", "witness.isConstOf", "isDefEq actual wanted", "dependencies env names",
                 "deadDefs.isEmpty", "reached.contains n"):
        reject("audit", inventory, files, audit.replace(item, ""), False)
    reject("seal", inventory, change(mod, "-- unreviewed source"), audit)
    for path in HASHES:
        reject("frozen", protected, frozen | {path: frozen[path] + b"\n"})
    for snippet in (
        "\ndef unused_example(): return 1\n",
        "\ndef mask(): return 1\n",
        "\ndef x(): return 1\n",
        "\ndef rows(): return 1\n",
        "\ndef node(): return 1\n",
        "\ndef fault(): return 1\n",
        "\ndef dead_a(): return dead_b()\ndef dead_b(): return dead_a()\n",
    ):
        reject("python unused", python_inventory, own + snippet)
    for body in (
        "    _ = [ghost_s for ghost_s in (1, 2)]\n",
        "    match 1:\n        case ghost_s:\n            _ = ghost_s\n",
        "    match [1]:\n        case [*ghost_s]:\n            _ = ghost_s\n",
        "    match {'a': 1}:\n        case {**ghost_s}:\n            _ = ghost_s\n",
        "    _ = (lambda a=(ghost_s := 1): a), ghost_s\n",
        "    _ = [1 for _ in (1,) if (ghost_s := 1)], ghost_s\n",
        "    def _tp[ghost_s]():\n        return ghost_s\n    _ = _tp()\n",
    ):
        src_mut = (own + "\ndef ghost_s(): return 1\n").replace(
            "\ndef main():\n", "\ndef main():\n" + body, 1
        )
        reject("python unused", python_inventory, src_mut)
    for tag, routine in (("cycle", cyclic_checks), ("breaker", breaker_checks),
                         ("dispatch", mds_checks), ("sl2", sl2_checks), ("gf16", inverse_checks),
                         ("chi", chi_checks), ("clean", toffoli_checks), ("recover", universal_checks),
                         ("mask", mask_counterexample)):
        reject(tag, routine, True)
    print(f"PASS {count} negative controls by category, 3 positive source fixtures")


def main():
    files = {p.stem: p.read_text() for p in sorted(LIB.glob("Track84*.lean"))}
    audit = (HERE / "Audit.lean").read_text()
    frozen = {name: (FROZEN / name).read_bytes() for name in HASHES}
    own = Path(__file__).read_text()
    protected(frozen)
    for path in HERE.rglob("*"):
        if path.is_file():
            check(LOCAL.encode() not in path.read_bytes().lower(), "uri", path)
    raw(own, "verifier")
    functions = python_inventory(own)
    count, total = inventory(files, audit)
    print(f"source {len(files)} modules, {total} declarations, {count} conjuncts, 3 frozen hashes")
    print(f"Python {functions} functions, zero unused. Source seal and audit roster match.")
    cyclic_checks()
    breaker_checks()
    mds_checks()
    sl2_checks()
    inverse_checks()
    chi_checks()
    toffoli_checks()
    universal_checks()
    mask_counterexample()
    control_tests(files, audit, frozen, own)
    print("PASS Track 84 finite verification")


if __name__ == "__main__":
    main()
