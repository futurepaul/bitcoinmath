#!/usr/bin/env python3
"""Track 83 source inventory, mutation tests and independent finite replays."""
import ast
import hashlib
import itertools as it
import math
import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
BLUE = ROOT / "sketches/blueprints/alien_hunter_13a"
FROZEN = {
    "ALIEN_HUNT_13A.md": "dabaa8c8846b6c79b1b24bde417c300407d82efae3b08e75ab567ebef7b869dc",
    "AIK06_STRETCH_PROOFS_13A.md": "3a01090901d976847aafbbe825e73e054536d45880372f7aac6ce82004417d8a",
    "probe_alien13a.py": "849c7edc56cad4459bc7b41cd63c71f0c9b2c4e2f71b3d155a1775640e9531cd",
}
DENY = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
        "implemented"+"_by", "ex"+"tern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
URI = "file" + "://"
CAP = "track83_master_capstone"
NS = "RhoFloor.Track83"
MOD = "RhoFloor.Frontier."
TOP = "Track83"
REJECT = Counter()


class Failure(ValueError):
    def __init__(self, category, detail):
        super().__init__(f"{category} — {detail}")
        self.category = category


def check(ok, category, detail=""):
    if not ok:
        raise Failure(category, detail)


def reject(category, test, *args):
    try:
        test(*args)
    except Failure as err:
        check(err.category == category, "wrong control", (category, str(err)))
        REJECT[category] += 1
        return
    raise Failure("control accepted", category)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def frozen(data):
    check({name: digest(raw) for name, raw in data.items()} == FROZEN, "frozen")


def hygiene(name, text):
    check(len(text.splitlines()) < 1500, "length", name)
    folded = text.casefold()
    check(URI not in folded, "uri", name)
    for token in DENY:
        check(token not in folded, "token", (name, token))


@cache
def blank(text):
    """Keep offsets and line boundaries. Skip nested comments and quoted regions."""
    chars = list(text)
    depth = i = 0

    def hide(lo, hi):
        for j in range(lo, hi):
            if chars[j] != "\n":
                chars[j] = " "

    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            hide(i, i+2)
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            hide(i, i+2)
            i += 2
        elif depth:
            hide(i, i+1)
            i += 1
        elif text.startswith("--", i):
            stop = text.find("\n", i)
            stop = len(text) if stop < 0 else stop
            hide(i, stop)
            i = stop
        elif text[i] == "«":
            end = text.find("»", i+1)
            check(end >= 0, "syntax", "identifier")
            i = end+1
        elif text[i] == '"':
            j = i+1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            check(j < len(text), "syntax", "string")
            hide(i, j+1)
            i = j+1
        else:
            i += 1
    check(depth == 0, "syntax", "block")
    return "".join(chars)


@cache
def mask_attributes(src):
    # Match balanced brackets before the full multiline declaration regex.
    chars = list(src)
    i = 0
    while (start := src.find("@[", i)) >= 0:
        i = start+2
        depth = 1
        while depth and i < len(src):
            if src[i] == "«":
                i = src.index("»", i)+1
                continue
            depth += (src[i] == "[") - (src[i] == "]")
            i += 1
        check(not depth, "syntax", "attribute")
        for k in range(start+2, i-1):
            if chars[k] != "\n":
                chars[k] = " "
    return "".join(chars)


ID = r"(?:«[^»\n]+»|[^\W\d][\w'!?₀-₉]*)"
NAME = rf"{ID}(?:\.{ID})*"
MODIFIERS = r"private|public|protected|noncomputable|partial|meta|scoped|local"
DECL = re.compile(
    rf"(?m)^[ \t]*(?:@\[\s*\]\s*)*"
    rf"(?P<mods>(?:(?:{MODIFIERS})\s+)*)"
    rf"(?P<kind>theorem|lemma|def|abbrev|inductive|structure)\s+(?P<id>{NAME})")
SCOPE = re.compile(rf"(?m)^[ \t]*(?:(?:noncomputable|public)[ \t]+)?"
                   rf"(namespace|section|end|open|variable)\b(?:[ \t]+({NAME}))?[^\n]*")
IMPORT = re.compile(rf"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+({NAME})")
TOKEN = re.compile(rf"(?<![\w'!?])\.?{NAME}")
TYPES = {"inductive", "structure"}
PROOFS = {"theorem", "lemma"}
DEFS = {"def", "abbrev"}


@dataclass(frozen=True)
class Declaration:
    file: str
    start: int
    ns: str
    opens: tuple
    variables: str
    kind: str
    full: str
    mods: tuple
    body: str

    @property
    def private(self):
        return "private" in self.mods


def canonical(s):
    return s.replace("«", "").replace("»", "")


def qualify(ns, name):
    return name[7:] if name.startswith("_root_.") else ".".join(filter(None, (ns, name)))


@cache
def declarations(file, code):
    src = blank(code)
    normalized = mask_attributes(src)
    found = list(DECL.finditer(normalized))
    for kinds in (PROOFS, DEFS, TYPES):
        count = len(re.findall(r"\b(?:" + "|".join(sorted(kinds)) + r")\b", src))
        check(sum(m["kind"] in kinds for m in found) == count, "inventory", (file, count))
    scope = iter(SCOPE.finditer(normalized))
    nxt = next(scope, None)
    ns, opened, variables, stack = "", [], "", []
    items = []
    for i, m in enumerate(found):
        while nxt and nxt.start() < m.start():
            cmd, arg = nxt.groups()
            if cmd == "end":
                check(stack, "syntax", "end")
                ns, opened, variables = stack.pop()
            elif cmd == "variable":
                end = re.search(r"\n(?=\S)", normalized[nxt.end():])
                stop = nxt.end()+end.start() if end else len(normalized)
                variables += normalized[nxt.start():stop]+"\n"
            elif cmd == "open":
                if arg and arg != "scoped":
                    opened.extend(map(canonical, nxt[0].split()[1:]))
            else:
                stack.append((ns, opened.copy(), variables))
                if cmd == "namespace":
                    ns = qualify(ns, canonical(arg))
            nxt = next(scope, None)
        stop = found[i+1].start() if i+1 < len(found) else len(src)
        if nxt:
            stop = min(nxt.start(), stop)
        name = qualify(ns, canonical(m["id"]))
        body = normalized[m.end():stop]
        items.append(Declaration(file, m.start(), ns, tuple(opened), variables, m["kind"],
                                 name, tuple(m["mods"].split()), body))
    return items


def dag(sources):
    edges = {}
    for name, src in sources.items():
        local = [s[len(MOD):] for s in IMPORT.findall(blank(src)) if s.startswith(MOD+TOP)]
        check(len(set(local)) == len(local) and set(local) <= sources.keys(), "imports", name)
        edges[name] = set(local)
    check(edges[TOP] == sources.keys()-{TOP}, "imports", "umbrella")
    closure = {}

    def visit(f, stack):
        check(f not in stack, "imports", "cycle")
        if f not in closure:
            closure[f] = edges[f].union(*(visit(g, stack | {f}) for g in edges[f]))
        return closure[f]

    visit(TOP, set())
    return closure


def visible(target, caller, closure):
    if target.file == caller.file:
        return target.start < caller.start
    return not target.private and target.file in closure[caller.file]


def scopes(caller):
    ns = caller.ns.split(".")
    paths = [".".join(ns[:i]) for i in range(len(ns), -1, -1)]
    return paths + [qualify(scope, op) for op in caller.opens for scope in paths]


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
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
    return depth


def line_indent(text, pos):
    ls = text.rfind("\n", 0, pos) + 1
    i = ls
    while i < len(text) and text[i] in " \t":
        i += 1
    return i - ls


def subblock_end(text, pos, strict_less=False):
    """End of a tactic/expression sub-block anchored at `pos`."""
    ind = line_indent(text, pos)
    # First check if `pos` sits inside enclosing parentheses/brackets on its expression.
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


@cache
def binders(variables, body):
    """Local terms and position-scoped receiver types cannot serve as free references."""
    combined = variables + body
    vlen = len(variables)
    decl_sig_end = vlen + signature_end(body, 0)
    names, events = set(), []

    def record_binding(pos, ident, ty=None, end=None):
        c = canonical(ident)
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
                record_binding(base + start + g.start(), b, None, end)
        if text[sig_stop:sig_stop+2] == ":=":
            bare = re.sub(r"[\(\{⦃\[][^()\{\}⦃⦄\[\]]*[\)\}⦄\]]", " ", head)
            for b in re.findall(ID, bare):
                record_binding(base + start, b, None, end)

    # 1. Typed binders: (a b : T), {a b : T}, ⦃a b : T⦄, [a : T].
    # Only file-level `variable` binders and outer declaration parameters live for the whole body;
    # every typed binder inside `body` after `decl_sig_end` (have/let params, multi-param lambdas,
    # inner ∀/∃) is bounded to its local expression or indentation sub-block.
    for m in re.finditer(rf"[\(\{{⦃\[]\s*({ID}(?:\s+{ID})*)\s*:(?!=)\s*({NAME})?", combined):
        ty = canonical(m[2]) if m[2] else None
        end = len(combined) if m.start() < decl_sig_end else subblock_end(combined, m.start())
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, ty, end)

    # 2. Inferred-type untyped binders in declaration, have, and let headers (any order!)
    scan_untyped_header(body, vlen, 0)
    for m in re.finditer(rf"\b(?:have|let)\s+(?:rec\s+)?{ID}\b", body):
        scan_untyped_header(body, vlen, m.end(), subblock_end(combined, vlen + m.start()))

    # 3. let / have explicit type annotations: let x : T := ... (scoped to enclosing block)
    for m in re.finditer(rf"\b(?:let|have)\s+(?:rec\s+)?({ID})\s*:(?!=)\s*({NAME})", combined):
        end = subblock_end(combined, m.start(), strict_less=True)
        record_binding(m.start(), m[1], canonical(m[2]), end)

    # 4. Parenthesized / tuple / angle / bare lambda headers: fun ... =>
    for m in re.finditer(r"\bfun\b(.*?)=>", combined):
        header, pos = m[1], m.start()
        end = subblock_end(combined, pos)
        def _strip_group(gm):
            lhs = gm[1].split(":", 1)[0]
            rhs = gm[1].split(":", 1)[1] if ":" in gm[1] else ""
            ty_m = re.match(rf"\s*({NAME})", rhs)
            ty = canonical(ty_m[1]) if ty_m else None
            for b in re.findall(ID, lhs):
                record_binding(pos+gm.start(), b, ty, end)
            return " "
        rest = re.sub(r"[\(\{⦃]([^()\{\}⦃⦄]*)[\)\}⦄]", _strip_group, header)
        rest = re.sub(r"⟨([^⟩]*)⟩", lambda gm: (
            [record_binding(pos+gm.start(), b, None, end) for b in re.findall(ID, gm[1])], " ")[1], rest)
        for b in re.findall(ID, rest.split(":", 1)[0]):
            record_binding(pos, b, None, end)

    # 5. Inline and multiline match patterns: | pat =>
    for m in re.finditer(r"\|([^|⇒=\n]*?)=>", combined):
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, None)

    # 6. Tactic and expression binders: by_cases, by_contra!, cases h :, if h :,
    #    generalize e = x, case tag vars =>, choose ... using, ext vars, next vars =>,
    #    have/let/suffices/set/obtain/intro/rintro/rcases/for, ∑/∏/⨆/⨅, ∀/∃
    for pat in (
        rf"(?:∑|∏|⨆|⨅)\s*({ID})",
        rf"\b(?:have|let|suffices|set|by_cases|by_contra!?|for)\s+(?:rec\s+)?({ID})",
        rf"\b(?:cases|if)\s+({ID})\s*:(?!=)",
        rf"\bgeneralize\b[^\n;]*?=\s*({ID})",
        rf"\bcase\s+(?:_|\.?{NAME})((?:[ \t]+{ID})+)[ \t]*=>",
        rf"\bchoose\s+([^\n]+?)\s+using\b",
        rf"\bext\s+({ID}(?:[ \t]+{ID})*)",
        rf"\bnext\s+({ID}(?:[ \t]+{ID})*)\s*=>",
        rf"(?:\blet\b)\s*\(([^):\n]+)\)\s*:=",
        r"(?:∀|∃!?)\s*([^:=→\n,∈⦃\(\{]+)",
        r"\b(?:intro|rintro)\b([^\n;:=]*)",
        r"\bobtain\b([^\n;]*?)(?::=|$)",
        rf"(?m)^[ \t]+{ID}((?:[ \t]+{ID})+)[ \t]*:=",
    ):
        for m in re.finditer(pat, combined):
            chunk = m[1]
            chunk = re.sub(r":[^,\)\]⟩;]*", " ", chunk)
            for b in re.findall(ID, chunk):
                record_binding(m.start(), b, None)
    for m in re.finditer(r"\brcases\b(?:(?!\bwith\b)[\s\S]){0,300}\bwith\s+([^\n;]+)", combined):
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, None)

    # 7. Nested angle-bracket destructuring: obtain/rintro/let/fun/∀/∃ ⟨⟨a,b⟩,c⟩
    for m in re.finditer(r"(?:\bobtain\b|\brintro\b|\blet\b|\bfun\b|[∀∃])\s*", combined):
        if m.end() < len(combined) and combined[m.end()] == "⟨":
            inner, _ = balanced_angle(combined, m.end())
            for b in re.findall(ID, inner):
                record_binding(m.start(), b, None)
    for m in re.finditer(r"⟨([^⟩\n:=]+)⟩\s*:=", combined):
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, None)

    events.sort(key=lambda e: e[0])
    return names, tuple(events)


def receiver_type(events, var, pos):
    active = None
    for start, end, name, ty in events:
        if start >= pos:
            break
        if name == var and pos < end:
            active = ty
    return active


def usage(items, closure):
    pool, fields = {}, set()
    for decl in items:
        pool.setdefault(decl.full, []).append(decl)
        if decl.kind == "structure":
            for f in re.findall(rf"(?m)^\s+({ID})\s*(?::|\()", decl.body):
                fields.add(decl.full+"."+canonical(f))
    last = {d.full.rsplit(".", 1)[-1] for d in items if d.kind in DEFS}
    used = set()
    for caller in items:
        vlen = len(caller.variables)
        bound, events = binders(caller.variables, caller.body)
        paths = scopes(caller)

        def resolve(name):
            for path in paths:
                qualified = qualify(path, name)
                candidates = [d for d in pool.get(qualified, ()) if visible(d, caller, closure)]
                if candidates:
                    # File-local names shadow imported names. A public method
                    # is never evidence for a same-named hidden declaration.
                    local = [d for d in candidates if d.file == caller.file]
                    return (local or candidates)[-1]
            return None

        for m in TOKEN.finditer(caller.body):
            token = canonical(m[0])
            if token.rsplit(".", 1)[-1] not in last:
                continue
            first, dot, tail = token.partition(".")
            prefix = caller.body[:m.start()]
            trimmed = prefix.rstrip()
            assignment = re.match(r"\s*:=", caller.body[m.end():])
            # In a record update `{ s with field := val }` or named arg `(arg := val)`,
            # the label is inside brackets or preceded by `with`/`(`/`,`/`{`.
            in_type = (caller.kind in PROOFS and ":=" not in prefix
                       and bracket_depth(prefix) == 0
                       and not trimmed.endswith(("(", "{", ","))
                       and not re.search(r"\bwith$", trimmed))
            # Ignore `where`-block field method headers like `  toFun x := ...`.
            line_start = prefix.rfind("\n") + 1
            if (re.match(r"^[ \t]+$", prefix[line_start:])
                    and re.match(rf"(?:[ \t]+{ID})+[ \t]*:=", caller.body[m.end():])):
                continue
            if caller.kind in TYPES and re.match(r"\s*:", caller.body[m.end():]):
                continue
            if caller.kind in TYPES and trimmed.endswith("|"):
                continue
            if not first or (assignment and not in_type):
                continue
            if first in bound:
                rty = receiver_type(events, first, vlen + m.start())
                if not dot or not rty or "." in tail:
                    continue
                owner = resolve(rty)
                if not owner or owner.kind not in TYPES:
                    continue
                name = owner.full+"."+tail
                if name in fields:
                    continue
                target = resolve("_root_."+name)
                if not target or target.kind not in DEFS:
                    continue
                if any(d.private != target.private for d in pool[name]):
                    continue
                # Require the declared receiver type in the method signature.
                signature = target.body.split(":=", 1)[0]
                if not re.search(rf"[:→]\s*(?:{re.escape(owner.full)}|"
                                 rf"{re.escape(owner.full.split('.')[-1])})\b", signature):
                    continue
            else:
                target = resolve(token)
                if not target or (not dot and "protected" in target.mods):
                    continue
            if target.kind in DEFS:
                used.add(target)
    unused = sorted(d.full for d in items if d.kind in DEFS and d not in used)
    check(not unused, "unused", unused)


def inspect_sources(sources, audit):
    for file, text in list(sources.items()) + [("Audit", audit)]:
        hygiene(file, text)
    closure = dag(sources)
    items = [d for file, text in sorted(sources.items()) for d in declarations(file, text)]
    components = [d.full for d in items if d.kind in PROOFS and not d.private and d.file != TOP]
    top = [d for d in items if d.kind in PROOFS and not d.private and d.file == TOP]
    check(len(top) == 1 and top[0].full == NS+"."+CAP, "umbrella")
    check(all(name.startswith(NS+".") for name in components), "coverage")
    check(len(components) == len(set(components)), "coverage", "duplicate")
    body = re.sub(r"\s+", "", top[0].body)
    names = [x[len(NS)+1:] for x in components]
    ty = "∧".join("(type_of%@"+x+")" for x in names)
    pf = "⟨"+",".join("@"+x for x in names)+"⟩"
    check(body == ":"+ty+":="+pf, "coverage", "conjunction or proof")
    markers = ("importAll := true", "level := .private", "trustLevel := 0",
               "Lean.declRangeExt.find?", "getProjectionFnInfo?", "isGeneratedHelper",
               "getUsedConstants", "isDefEq actual wanted", "witness.isConstOf n",
               "dependencies env names", "sourceCompThms.size == expected.size",
               "umbrellaSourceThms == #[capstoneName]", "setExporting false",
               "unless count == "+str(len(sources)), "propext", "Classical.choice", "Quot.sound")
    clean = blank(audit)
    for marker in markers:
        check(marker in clean, "audit", marker)
    roster = clean.partition("let expected : Array Name := #[")[2].partition("]")[0]
    check(re.findall(r"\x60([\w.]+)", roster) == components, "audit", "list")
    usage(items, closure)
    return items


def python_inventory(text):
    tree = ast.parse(text)
    defs = {n.name: n for n in ast.walk(tree)
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "__init__"}
    check(len(defs) == sum(isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                           and n.name != "__init__" for n in ast.walk(tree)), "python", "duplicate")
    used, todo = set(), [n for n in tree.body if isinstance(n, ast.If)]
    while todo:
        n = todo.pop()
        if isinstance(n, (ast.Name, ast.Attribute)) and isinstance(n.ctx, ast.Load):
            key = n.id if isinstance(n, ast.Name) else n.attr
            if key in defs and key not in used:
                used.add(key)
                todo.append(defs[key])
        for child in ast.iter_child_nodes(n):
            if not isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                todo.append(child)
    check(used == defs.keys(), "python", sorted(defs.keys()-used))
    return len(used)


def shell(a, t):
    return a/2 + Q(t*t)/(2*a)


def envelope(a, T, u, c):
    return max((u+c)*shell(a, t)-t for t in (1, T))


def tilt(q):
    return (q+q*q)/(1+q+q*q)


def sos(src):
    # Read the actual rational squares. For identities of degree at most
    # five, equality at six distinct rational arguments is sufficient.
    blocks = re.findall(r"private theorem sos(\d)_(\d).*?have eq : polyCert "
                        r"\(([\d/]+)\) (\d) \(([\d/]+)\) \(([\d/]+)\) \(([\d/]+)\) q ="
                        r"(.*?) := by", src, re.S)
    check([(int(k), int(t)) for k, t, *_ in blocks] ==
          [(3, 1), (3, 3), (4, 1), (4, 5), (5, 1), (5, 7)], "sos", "roster")
    pattern = (r"([\d/]+)\+([\d/]+)\*q\+\(([\d/]+)-1000\*\(([\d/]+)\)\)\*q\^2\+"
               r"\(\4\)\*q\^2\*\(q-10\)\^2\*\(2\*q\+10\)\+"
               r"q\^3\*\(([\d/]+)\*\(q-([\d/]+)\)\^2\+\(([\d/]+)(-\5\*\(\6\)\^2)?\)\)")
    for key, t0, a, t, u, p, r, rhs in blocks:
        k = int(key)
        a, t, u, p, r = map(Q, (a, t, u, p, r))
        C = {3: 19, 4: 33, 5: 54}[k]
        check(t == int(t0) and min(a, u, p, r) > 0 and p < C*r*u, "sos", k)
        match = re.fullmatch(pattern, re.sub(r"\s", "", rhs))
        check(match, "sos", rhs)
        z, x, y, d, A, s, rem = map(Q, match.groups()[:7])
        if match[8]:
            rem -= A*s*s
        check(min(z, x, y-1000*d, A, d, rem) >= 0, "sos", (k, t))
        for q in map(Q, range(6)):
            D = 1+q+q*q
            c = tilt(q)
            H = 1+2*q+3*q*q+2*q**3
            check(c/(1-c*c)-q == q**4/(1+2*q+2*q*q), "sos", "tilt")
            drop = q/(1+(1+c)*q)
            lhs = D*H*(p*drop+t-r-(u+c)*shell(a, t))
            square = (z+x*q+(y-1000*d)*q**2 + d*q**2*(q-10)**2*(2*q+10)
                      + q**3*(A*(q-s)**2+rem))
            check(lhs == square, "sos", (k, t, q))


def dominance():
    for a, b, u in (("5/2", "7/2", "1/5"), ("2", "14/5", "13/50"), ("9/5", "11/4", "27/100")):
        a, b, u = map(Q, (a, b, u))
        for x in (Q(0), Q(1), 2/(shell(a, 3)-shell(a, 1))-u, 4/(shell(b, 5)-shell(b, 1))-u):
            if 0 <= x <= 1:
                check(envelope(a, 3, u, x) <= envelope(b, 5, u, x), "dominance", x)


def bins(src):
    """Extract every strip, including the lower and upper leverage cuts."""
    totals = {}
    rows = re.findall(r"private theorem strip(\d+)_(\d+) \(q : ℚ\) \(h : 0 ≤ q\)(.*?)"
                      r" :\s+envelope \(([\d/]+)\) (\d) \(([\d/]+)\) \(tilt q\) ≤ "
                      r"\(([-\d/]+)\) \+ \(([\d/]+)\)\*q := by(.*?)\n\n", src, re.S)
    expected = {12: [0], 20: [0], 9: [0, 1, 3], 16: [0, 2, 5]}
    for C, start, cap, a, T, u, b, p, body in rows:
        C, start, T = map(int, (C, start, T))
        a, u, b, p = map(Q, (a, u, b, p))
        check(a > 0 and p >= 0 and u > 0 and T == (3 if C in (9, 12) else 5), "bins")
        if start:
            check(cap.strip() == f"(hx : ({start}:ℚ)*q ≤ 1/({u}))", "bins", cap)
        lows = list(map(Q, re.findall(r"price_bin \(l := ([\d/]+)\)", body)))
        highs = list(map(Q, re.findall(r"q ≤ ([\d/]+)", body)))
        check(lows == sorted(set(lows)) and lows[0] == 0 and
              lows[1:] == highs[:len(lows)-1], "bins", body)
        if start:
            check(len(highs) == len(lows) and highs[-1]*start*u == 1, "bins", cap)
        else:
            check(len(highs)+1 == len(lows) and "(tilt_identity h).2.1.le" in body, "bins")
            highs.append(None)
        for low, high in zip(lows, highs, strict=True):
            c = tilt(high) if high is not None else Q(1)
            check(tilt(low) <= c <= 1 and envelope(a, T, u, 0) <= b, "bins", (C, start))
            cost = b + p*(1+2*low+2*low*low)/(1+low)*c/(1+c)
            check(envelope(a, T, u, c) <= cost, "bins", (C, start, low, high))
        totals.setdefault(C, []).append((start, b, p/u))
    check({C: [j for j, _, _ in group] for C, group in totals.items()} == expected, "bins")
    results = {}
    for C, group in totals.items():
        check(len({price for _, _, price in group}) == 1, "bins")
        results[C] = group[0][2] + sum((end-start)*b for (start, b, _), (end, _, _) in
                                       zip(group, group[1:]+[(C, 0, 0)], strict=True))
        check(results[C] < 0, "bins", C)
    return results


def upper_root(q):
    # Least multiple of 1/M with c >= q(1-c^2), via an integer discriminant.
    M = 100000
    a, b = q.as_integer_ratio()
    if a == 0:
        return Q(0)
    j = max(0, (math.isqrt((M*b)**2+4*(M*a)**2)-M*b)//(2*a))
    j += (j*b*M < a*(M*M-j*j))
    c = Q(j, M)
    check(c >= q*(1-c*c) and c < 1, "root", q)
    return c


def frozen_bins(T, C, a, u, width, cuts, steps):
    """Independently replay the older budget grid as well as the Lean dual.
    Each prefix stores the exact mass and loss above its zero level."""
    from bisect import bisect_right

    B, a, u = 1/Q(u), Q(a), Q(u)
    f0 = envelope(a, T, u, 0)
    unit = B/steps

    @cache
    def table(start, end, cap):
        w = Q(end-start, width)
        mass, cost, slopes = [Q(0)], [w*width*f0], []
        for j in range(width):
            x = start+j*w
            c = upper_root(cap*unit/x) if x else Q(1)
            y, delta = c/(1+c), envelope(a, T, u, c)-f0
            mass.append(mass[-1]+w*y)
            cost.append(cost[-1]+w*delta)
            slopes.append(delta/y)
        check(all(v >= w for v, w in zip(slopes, slopes[1:])), "grid", "slope order")
        return mass, cost, slopes+[Q(0)]

    def block(start, end, cap, budget):
        if not cap or not budget:
            return (end-start)*f0
        mass, cost, slope = table(start, end, cap)
        take = unit*budget
        k = bisect_right(mass, take)-1
        return cost[k]+(take-mass[k])*slope[k]

    if not cuts:
        worst = block(0, C, steps, steps)
    else:
        s, r = cuts
        worst = max(block(0, s, steps-i-j, steps-i-j)
                    + block(s, r, steps-i, j+(i+j < steps))
                    + block(r, C, steps, i+(i+j < steps))
                    for i in range(steps+1) for j in range(steps+1-i))
    check(worst < 0, "grid", C)
    return (10**6*worst).__ceil__()


def grid_replay():
    return [frozen_bins(*args) for args in (
        (3, 12, "2", "1/3", 240, (), 1), (5, 20, "14/5", "13/50", 1000, (), 1),
        (3, 9, "9/5", "9/25", 140, (1, 3), 80), (5, 16, "11/4", "27/100", 80, (2, 5), 48))]


def det(rows):
    # Laplace expansion by subset DP in characteristic two.
    layer = {0: 1}
    for row in rows:
        new = {}
        for mask, parity in layer.items():
            for j in range(len(rows)):
                if (row >> j) & 1 and not (mask >> j) & 1:
                    out = mask | (1 << j)
                    new[out] = new.get(out, 0) ^ parity
        layer = new
    return layer.get((1 << len(rows))-1, 0)


def hessenberg(k, data):
    return tuple((1 << (i-1) if i else 0) | sum(next(data) << j for j in range(i, k))
                 for i in range(k))


def randomization(k):
    width = k*(k+1)//2
    fibers = [set(), set()]
    for vals in it.product((0, 1), repeat=width):
        L = hessenberg(k, iter(vals))
        fibers[det(L)].add(L)
    for fiber in fibers:
        check(len(fiber) == 2**(width-1), "matrix", k)
        for L in sorted(fiber)[:None if k < 4 else 4]:
            seen = set()
            for bits in it.product((0, 1), repeat=width-1):
                row = list(L)
                stream = iter(bits)
                for i, j in it.combinations(range(k), 2):
                    if next(stream):
                        row[i] ^= L[j]
                t = sum(next(stream) << i for i in range(k-1))
                M = tuple(x ^ (((x & t).bit_count() & 1) << (k-1)) for x in row)
                seen.add(M)
            check(seen == fiber, "matrix", (k, L))


def census(k):
    # Monomials are bitsets. Toggling equal products is addition in F2.
    def entry(i, j):
        return 1 << (i*k+j) if i <= j else 0 if i == j+1 else None

    def left(i, j):
        for h in range(i, k):
            m = entry(h, j)
            if m is not None:
                yield m | (0 if i == h else 1 << (k*k+i*k+h))

    quad = cubic = masks = outputs = 0
    for i in range(k):
        for j in range(i, k):
            row = set(left(i, j))
            if j == k-1:
                for col in range(k-1):
                    row.symmetric_difference_update(m | (1 << (2*k*k+col)) for m in left(i, col))
            degrees = Counter(m.bit_count() for m in row)
            check(not degrees.keys()-{1, 2, 3}, "degree")
            t = j-i
            expected = (2, t, 0) if j < k-1 else (1+int(i > 0), 3*t, math.comb(t, 2))
            check(tuple(degrees[r] for r in (1, 2, 3)) == expected, "degree", (k, i, j))
            quad += degrees[2]
            cubic += degrees[3]
            m = degrees[2]+degrees[3]
            x = max(0, m+degrees[1]-2)
            check(not x or 2*(m+x-2)+degrees[1] > m+3*(x-1), "slots")
            masks += max(0, m+x-1)
            outputs += max(1, m+x)
    u, v = math.comb(k, 2), math.comb(k, 3)
    check((quad, cubic) == (v+3*u, v), "degree", k)
    R = k*(k+1)//2-1+masks
    check(R == 4*v+6*u+k-2 == outputs-1 and 3*R == 2*k**3+3*k*k-2*k-6, "count", k)


def accounting(src):
    form = re.search(r"def aikBits \(k : ℕ\) := (\d+)\*k.choose 3 \+ (\d+)\*k.choose 2"
                     r" \+ k - (\d+)", blank(src))
    check(form and "def splits (m l : ℕ) := m+(m+l-2)-1" in blank(src), "accounting")
    a, b, c = map(int, form.groups())
    for k in range(2, 101):
        m = k*(k+1)//2-1
        regular = sum(max(0, 2*t-1) for j in range(k-1) for t in range(j+1))
        final = sum(max(0, 2*(3*t+math.comb(t, 2))-1-(t == k-1)) for t in range(k))
        R = a*math.comb(k, 3)+b*math.comb(k, 2)+k-c
        check(m+regular+final == R and 3*R+2*k+6 == 2*k**3+3*k*k, "accounting", k)


def encoding_replay():
    for k in (2, 3, 4):
        randomization(k)
    for k in range(2, 17):
        census(k)
    for r in range(2, 65):
        n, C = 4*r, 2*r-3
        m, N = 2*n*r+n*n*C, n*n*(C+1)
        check(2*m == n*n*(n-5) and 2*(N-m) == n*n, "uv", r)
        check(m*m <= 2*(N-m)**3 <= 8*m*m, "uv", r)
    for r in range(2, 7):
        for terms in it.product((0, 1), repeat=r):
            image = set()
            for masks in it.product((0, 1), repeat=2*r-3):
                v, w = masks[:r-1], masks[r-1:]
                out = [terms[0]^v[0], terms[-1]^v[-1]]
                out += [t^u for t, u in zip(terms[1:-1], w, strict=True)]
                out += [v[j]^v[j+1]^u for j, u in enumerate(w)]
                check(sum(out) % 2 == sum(terms) % 2, "uv", r)
                image.add(tuple(out))
            check(len(image) == 2**(2*r-3), "uv", "fiber")
    for a, b, c, d, e in it.product(range(4), repeat=5):
        value = a ^ b ^ c ^ (d & e)
        one = {((d & e)^r, a^b^c^r) for r in range(4)}
        two = {((d & e)^r, a^r^s, b^c^s) for r, s in it.product(range(4), repeat=2)}
        check(len(one) == 4 and all(x^y == value for x, y in one), "p5")
        check(len(two) == 16 and all(x^y^z == value for x, y, z in two), "p5")
        for image in (one, two):
            check(len({t[0] for t in image}) == 4 and
                  len({t[1:] for t in image}) == len(image), "p5", "projection")


def forest(edges, tags, m):
    """Independent breadth-first implementation, retaining parallel edges."""
    from collections import deque
    adj, marks = [[] for _ in range(m)], [[] for _ in range(m)]
    for i, (a, b, _) in enumerate(edges):
        adj[a].append((b, i))
        adj[b].append((a, i))
    for i, (p, _) in enumerate(tags, len(edges)):
        marks[p].append(i)
    path, used = {}, set()
    for root in range(m):
        if root in path:
            continue
        first = None
        path[root] = 0
        todo = deque([root])
        while todo:
            u = todo.popleft()
            for mark in marks[u]:
                route = path[u] ^ (1 << mark)
                if first is not None:
                    return first ^ route
                first = route
            for v, i in adj[u]:
                if i in used:
                    continue
                used.add(i)
                route = path[u] ^ (1 << i)
                if v in path:
                    return route ^ path[v]
                path[v] = route
                todo.append(v)
    raise Failure("forest", "no collision")


def walsh(cols, mask, size):
    value = 0
    for i, col in enumerate(cols):
        if (mask >> i) & 1:
            value ^= col
    return Q(abs(size-2*value.bit_count()), size)


def bias_replay():
    m = 5
    size = 2**m
    full = 2**size-1
    x = [sum(((u >> i) & 1) << u for u in range(size)) for i in range(m)]
    signed = [v for pair in zip(x, (t^full for t in x)) for v in pair]
    pairs = [a & b for a, b in it.combinations(signed, 2) if a & b]
    triples = [a & b & c for a, b, c in it.combinations(signed, 3) if a & b & c]
    check(min(walsh([a, b], 3, size) for a, b in it.combinations(triples, 2)) == Q(1, 2),
          "cubic")
    for a, b in it.combinations(pairs, 2):
        check((walsh([a, b], 3, size) >= Q(1, 4)) == bool(a & b), "pin")
    for four in it.combinations(pairs, 4):
        if all(not (a & b) for a, b in it.combinations(four, 2)):
            check(walsh(four, 15, size) == 1, "four")
    small = [0]+[a & b for a, b in it.combinations(x, 2)]+triples
    for a, b in it.combinations_with_replacement(small, 2):
        check(walsh([a, b], 3, size) >= Q(1, 4), "tags")
    for m0 in range(1, m+1):
        options = list(it.combinations(range(m0), 2))
        for sub in range(1 << len(options)):
            edges = [(a, b, x[a]^x[b]) for j, (a, b) in enumerate(options) if (sub >> j) & 1]
            tags = [(j % m0, x[j % m0]^small[(sub+j) % len(small)])
                    for j in range(m0+1-len(edges))]
            sel = forest(edges, tags, m0)
            cols = [e[-1] for e in edges+tags]
            check(sel and walsh(cols, sel, size) >= Q(1, 4), "forest", sub)
    check(forest([(0, 1, 0), (0, 1, 0)], [], 2) == 3, "forest", "parallel")
    check(forest([(0, 0, 0)], [], 1) == 1, "forest", "loop")
    repeated = [x[0]^(x[1] & x[2]), x[0]^((x[1]^full) & (x[1]^full) & x[3]),
                x[1]^(x[2] & x[3]), x[2]^(x[1] & x[3]), x[3]^(x[1] & x[2])]
    witness = forest([], list(zip((0, 0, 1, 2, 3), repeated, strict=True)), 4)
    check(witness == 3 and walsh(repeated, witness, 16*2) == 0, "repeated")
    check(max(walsh(repeated, z, size) for z in range(1, 32)) >= Q(1, 4), "scope")
    cube = (0, 1)
    gadget, triangle, cycle = Counter(), set(), set()
    for p, a, b, c in it.product(cube, repeat=4):
        gadget[(p^(a & b), p^((1-a) & c), p^((1-a) & (1-c)))] += 1
        triangle.add((p^(a & b), p^(b & c), p^(c & a)))
        for d in cube:
            cycle.add((p^(a & b), p^(b & c), p^(c & d), p^(d & a)))
    check(len(gadget) == len(triangle) == 8 and set(gadget.values()) == {2}, "gadget")
    check(set(it.product(cube, repeat=4))-cycle == {(0, 1, 0, 1), (1, 0, 1, 0)}, "cycle")
    for i in range(16):
        a, b, c, d = [(i >> j) & 1 for j in range(4)]
        for table, expr in ((0x03FC, (1-d)^((1-b) & (1-c))),
                            (0x01FE, (1-d)^((1-a) & (1-b) & (1-c))),
                            (0x3CC3, 1^b^c^d), (0x6996, a^b^c^d)):
            check((table >> i) & 1 == expr, "atlas")


# The semantic checks run first. Pin the complete reviewed source too, so
# constructs outside this small Lean grammar cannot silently change a proof.
LEAN_HASH = "ab2a68c43c83128efa4965f7293e49442750586c5987d2c566d46a09d0b50495"
AUDIT_HASH = "86dc5c7247e479e0c8355f8db73cfadb29dee8c18b8a31145941cc4cee75984d"


def sealed(sources, audit):
    raw = b"".join((name+".lean").encode()+b"\0"+text.encode()+b"\0"
                   for name, text in sorted(sources.items()))
    check(digest(raw) == LEAN_HASH, "source drift")
    check(digest(audit.encode()) == AUDIT_HASH, "audit drift")


def controls(sources, audit, data):
    for name, raw in data.items():
        reject("frozen", frozen, {**data, name: raw+b" "})
    for token in DENY:
        reject("token", hygiene, "fixture", "/- "+token.upper()+" -/")
    reject("uri", hygiene, "fixture", "-- "+URI+"tmp")
    reject("length", hygiene, "fixture", "\n"*1500)
    reject("python", python_inventory, "def unused_check(): return unused_check()\n")
    check("lemma" not in blank('/- outer /- lemma -/ -/ "lemma \\"x\\"" -- lemma'),
          "syntax", "comment/string")
    key = "Track83Factor"
    src = sources[key]

    def change(kind, file, text):
        reject(kind, inspect_sources, {**sources, file: text}, audit)

    def add(kind, extra, before=False):
        text = src.replace("def shell ", extra+"\n\ndef shell ", 1) if before else src+"\n"+extra+"\n"
        change(kind, key, text)

    for extra in ("lemma newClaim : True := trivial",
                  "public\nnoncomputable\nlemma\n  multiLine : True := trivial",
                  "protected noncomputable lemma «quoted claim» : True := trivial",
                  "@[simp]\n@[foo [bar [baz]]]\npublic\nlemma «deep» : True := trivial",
                  "local scoped meta lemma another : True := trivial"):
        add("coverage", extra)
    for extra in ("strange_modifier lemma mystery : True := trivial",
                  "strange_modifier def hidden := 0"):
        add("inventory", extra)
    for before in (True, False):
        for extra in ("@[simp] private def unusedTest : Nat := 2",
                      "@[test [one [two]]]\nprivate\nnoncomputable\nabbrev\n«not used» := Nat",
                      "def «quoted identifier» := 0",
                      "def recursiveOnly : Nat → Nat\n  | 0 => 0\n  | n+1 => recursiveOnly n",
                      "def binderOnly := 1\nprivate lemma example1 (binderOnly : Nat) : "
                      "binderOnly = binderOnly := rfl",
                      "def argOnly := 1\nprivate lemma example2 : True := by\n"
                      "  exact aux (argOnly := 1)",
                      "def eq := 1\nprivate theorem example3 (x : Nat) : True := by\n"
                      "  have eq := x\n  exact trivial",
                      "def projOnly := 1\nprivate lemma example4 (v : Box) : True := by\n"
                      "  have z := v.projOnly\n  trivial",
                      "def sum := 1\nprivate lemma example5 : True := by\n"
                      "  have z := (someValue).sum\n  trivial",
                      "def Foo := 1\nprivate lemma example6 (Foo : Nat) : True := by\n"
                      "  have z := Foo.method\n  trivial",
                      "structure Collision where\n  shadow : Nat\n"
                      "def Collision.shadow (x : Collision) := 1\n"
                      "private lemma example7 (x : Collision) : x.shadow = x.shadow := rfl",
                      "def sort := 1\nprivate lemma x (n : Nat) : True := by\n"
                      "  let k := n.sort\n  trivial",
                      "private def unusedAlias := 1\nprivate lemma example8 : True := by\n"
                      "  have z := (aux (unusedAlias := 1))\n  trivial"):
            add("unused", extra, before)
    for ident in ("x", "p", "q", "S", "j", "step", "price", "a", "eq"):
        key2 = "Track83Woodbury"
        change("unused", key2, sources[key2].replace("def charge", f"def {ident} := 1\n\ndef charge"))
    add("unused", "private lemma client : later = 0 := rfl\ndef later := 0")
    add("unused", "namespace Foreign\ndef misplaced := 0\nend Foreign\n"
        "private theorem client : misplaced = 0 := rfl")
    add("unused", "def alsoLocal := 0\nprivate lemma client : True := by\n"
        "  let alsoLocal : Nat := 0\n  have h := alsoLocal\n  trivial")
    add("unused", "def localLambda := 0\nprivate lemma client : True := by\n"
        "  let h := fun localLambda => localLambda\n  trivial")
    add("unused", "def localQuant := 0\nprivate theorem client : ∀ localQuant : Nat, "
        "localQuant = localQuant := by intros; rfl")
    # Regression controls for by_cases, inferred-type binders, parenthesized lambdas,
    # inline match patterns, record updates, and shadowed typed receivers.
    change("unused", "Track83Forest", sources["Track83Forest"].replace(
        "def linearSpin", "private def edge : Nat := 17\n\ndef linearSpin", 1))
    change("unused", "Track83Bins", sources["Track83Bins"].replace(
        "private theorem", "private def e0 : Nat := 17\n\nprivate theorem", 1))
    add("unused", "private def inferredB : Nat := 1\nprivate lemma c1 (inferredB) : "
        "inferredB = inferredB := rfl")
    add("unused", "private def inferredB2 : Nat := 1\nprivate lemma c1b (x : Nat) (inferredB2) : "
        "inferredB2 = inferredB2 := rfl")
    add("unused", "private def parenLam : Nat := 1\nprivate lemma c2 : "
        "(fun (parenLam) => parenLam) 0 = 0 := rfl")
    add("unused", "private def inlinePat : Nat := 1\nprivate lemma c3 (n : Nat) : "
        "(match n with | 0 => 0 | inlinePat => inlinePat) = n := by cases n <;> rfl")
    add("unused", "structure Rec where\n  fld : Nat\nprivate def fld : Nat := 1\n"
        "private lemma c4 (r : Rec) : ({ r with fld := 2 }).fld = 2 := rfl")
    add("unused", "structure DemoS where\n  val : Nat\ndef DemoS.m (x : DemoS) := x.val\n"
        "private lemma c5 (x : DemoS) : True := by\n  let x : Nat := 0\n  have _ := x.m\n  trivial")
    add("unused", "structure DemoS2 where\n  val : Nat\ndef DemoS2.m (x : DemoS2) := x.val\n"
        "private lemma c6 (x : Nat) : True := by\n  have _ := x.m\n  have _ (x : DemoS2) := x\n  trivial")
    add("unused", "structure DemoS3 where\n  val : Nat\ndef DemoS3.m (x : DemoS3) := x.val\n"
        "private lemma c7 (x : Nat) : True := by\n  have _ := (fun (x : DemoS3) => x)\n  have _ := x.m\n  trivial")
    add("unused", "structure DemoS4 where\n  val : Nat\ndef DemoS4.succ (x : DemoS4) := x.val\n"
        "private theorem c8 (x : Nat) : x + 1 = Nat.succ x := by\n"
        "  have h (x : DemoS4) : DemoS4 := x\n"
        "  exact show x + 1 = x.succ from rfl")
    add("unused", "structure DemoS5 where\n  val : Nat\ndef DemoS5.succ (x : DemoS5) := x.val\n"
        "private theorem c9 (x : Nat) : x + 1 = Nat.succ x := by\n"
        "  have h := (fun (y : Nat) (x : DemoS5) => x)\n"
        "  exact show x + 1 = x.succ from rfl")
    add("unused", "structure DemoS6 where\n  val : Nat\ndef DemoS6.succ (x : DemoS6) := x.val\n"
        "private theorem c10 (x : Nat) : x + 1 = Nat.succ x := by\n"
        "  have h : Nat := by\n    let x : DemoS6 := ⟨0⟩\n    exact x.val\n"
        "  exact show x + 1 = x.succ from rfl")
    for private, other in (("private ", "Track83Avoid"), ("", "Track83IK02")):
        other_src = sources[other]+"\nprivate lemma client : cross = 0 := rfl\n"
        for before in (True, False):
            extra = private+"def cross := 0\n"
            here = src.replace("def shell ", extra+"def shell ") if before else src+"\n"+extra
            reject("unused", inspect_sources, {**sources, key: here, other: other_src}, audit)
    add("unused", "def Pricing.step (p : Pricing) := 0")
    add("unused", "def Pricing.price (p : Pricing) := 0", True)
    add("unused", "structure Demo where\n  data : Nat\n"
        "def Demo.test (x : Demo) := x.data\n"
        "private theorem testUse (z : Nat) : z.test = z.test := rfl")
    # Positive typed receiver, and a hidden method which collides with it.
    demo = "\nstructure Demo where\n  val : Nat\ndef Demo.f (x : Demo) := x.val\n"
    use = "\nprivate lemma ok (x : Demo) : x.f = x.f := rfl\n"
    inspect_sources({**sources, key: src+demo+use}, audit)
    reject("unused", inspect_sources, {**sources, key: src+demo,
           "Track83Avoid": sources["Track83Avoid"]+"\nprivate def Demo.f (x : Demo) := 1\n"+use}, audit)
    top = sources[TOP]
    change("umbrella", TOP, top+"\npublic lemma extra : True := trivial\n")
    change("coverage", TOP, top.replace("(type_of% @masks)", "True"))
    change("coverage", TOP, top.replace("⟨@masks,", "⟨@atlas_three,"))
    change("imports", TOP, top.replace("public import "+MOD+key, ""))
    change("imports", key, src.replace("module", "module\npublic import "+MOD+TOP))
    for marker in ("importAll := true", "level := .private", "trustLevel := 0", "getProjectionFnInfo?",
                   "declRangeExt.find?", "isGeneratedHelper", "witness.isConstOf", "isDefEq"):
        reject("audit", inspect_sources, sources, audit.replace(marker, "removed"))
    reject("audit", inspect_sources, sources, audit.replace(".Track83.masks,", ".Track83.bogus,"))
    reject("sos", sos, sources["Track83SOS"].replace("43/64", "44/64"))
    reject("bins", bins, sources["Track83Bins"].replace("(-27/50)", "(-29/50)"))
    reject("accounting", accounting, sources["Track83Randomness"].replace("4*k.choose", "5*k.choose"))
    reject("accounting", accounting, sources["Track83Randomness"].replace("m+(m+l-2)", "m+(m+l-3)"))
    reject("grid", frozen_bins, 3, 12, "2", "1", 240, (), 1)
    reject("source drift", sealed, {**sources, key: src+"\n"}, audit)
    reject("audit drift", sealed, sources, audit+"\n")


def main():
    data = {name: (BLUE/name).read_bytes() for name in FROZEN}
    frozen(data)
    sources = {p.stem: p.read_bytes().decode() for p in sorted(FRONT.glob("Track83*.lean"))}
    audit = (HERE/"Audit.lean").read_bytes().decode()
    code = Path(__file__).read_text()
    hygiene("Python", code)
    functions = python_inventory(code)
    brief = (HERE/"BRIEF.md").read_text()
    hygiene("brief", brief)
    for report in ("PROOF_DRAFT.md", "TRACK83_LEAN_STATUS.md"):
        hygiene(report, (HERE/report).read_text())
    items = inspect_sources(sources, audit)
    printed = re.findall(r"(?m)^@?(RhoFloor\.Track83\.[\w]+) :", brief)
    check(printed == [d.full for d in items if d.kind in PROOFS and not d.private and d.file != TOP],
          "types", "order")
    print(f"PASS {len(data)} frozen hashes, {len(sources)} modules, {functions} reachable Python functions")
    print("PASS source inventory", dict(sorted(Counter(d.kind for d in items).items())))
    print("PASS covered public components", sum(d.kind in PROOFS and not d.private
                                                and d.file != TOP for d in items))
    sos(sources["Track83SOS"])
    dominance()
    margins = bins(sources["Track83Bins"])
    print("PASS six degree-five squares, mixed dominance, dual bin sums",
          ", ".join(f"{k} => {v}" for k, v in sorted(margins.items())))
    print("PASS original grid upper bounds in millionths (12, 20, 9, 16)", grid_replay())
    accounting(sources["Track83Randomness"])
    encoding_replay()
    print("PASS IK02 fiber checks k=2..4, symbolic census k=2..16, mask totals k=2..100, UV paths and P5 masks")
    bias_replay()
    print("PASS signed pins, breadth-first witnesses, repeated-pair failure, gadget and cycle")
    sealed(sources, audit)
    controls(sources, audit, data)
    print(f"PASS {sum(REJECT.values())} category-checked negative controls", dict(sorted(REJECT.items())))


if __name__ == "__main__":
    main()
