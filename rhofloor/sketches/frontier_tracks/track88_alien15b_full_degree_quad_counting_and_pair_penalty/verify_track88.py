#!/usr/bin/env python3
"""Track 88 source inventory, mutation tests and independent finite replays."""
import ast
import hashlib
import itertools as it
import math
import random
import re
import symtable
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
BLUE = ROOT / "sketches/blueprints/alien_hunter_15b"
FROZEN = {
    "ALIEN_HUNT_15B.md": "3395d7ef265916e4b616f03ceaa44ada8a713bc718a8d6ba75cabb6836502985",
    "STRUCTURED_TSEITIN_PROOFS_15B.md": "1f0a217df19d686b75d6e979f75065e72ac810aff3b5477129455cee87683fd3",
    "probe_alien15b.py": "0b0833e6d15af48c2e6a4ebddc54cdb381cbbc2cd938f0447231036fbb3ba155",
}
DENY = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
        "implemented"+"_by", "ex"+"tern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
URI = "file" + "://"
CAP = "track88_master_capstone"
NS = "RhoFloor.Track88"
MOD = "RhoFloor.Frontier."
TOP = "Track88"
LEAN_HASH = "ca885a6bf10002862361f9f1b06ccbfcd541d474b9f78c471e5dccfa8bef591e"
AUDIT_HASH = "28edfa3989c79e0fe5cbb3bda39e79d20b914cb0e98d5fefbbf076f710644604"
TYPES_HASH = "5dc34b0d86c4b133e2691c1544c747e2e748650ecbe0e76d5efaed6361a87704"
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
def blank(text, literals=False):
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
        elif text[i] == "'" and (not i or not re.match(r"[\w'!?»]", text[i-1])):
            # A prime following an identifier belongs to that identifier.
            char = re.match(r"'(?:[^'\\\n]|\\(?:[nrt0\\'\"]|x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}))'", text[i:])
            check(char is not None, "syntax", ("character", i))
            hide(i + int(literals), i+len(char[0]))
            i += len(char[0])
        elif text[i] == '"':
            j = i+1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            check(j < len(text), "syntax", "string")
            hide(i + int(literals), j+1)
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
    check(not re.search(r"(?m)^\s*(?:macro|elab|syntax|opaque|alias|instance|class|example|run_cmd|#)\b",
                        normalized), "inventory", "unrecognized command")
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


def bracket_depth(prefix):
    depth = 0
    for ch in prefix:
        if ch in "({[⦃⟨":
            depth += 1
        elif ch in ")}]⦄⟩":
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
        if ch in "({[⦃⟨":
            depth += 1
        elif ch in ")}]⦄⟩":
            if depth == 0 and prefix_depth > 0:
                return i
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0 and not strict_less and line_indent(text, i) <= ind:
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


def header_end(text, start, separators):
    """Find a top-level delimiter, ignoring nested binder groups and patterns."""
    depth = 0
    for pos in range(start, len(text)):
        if text[pos] in "({[⦃⟨":
            depth += 1
        elif text[pos] in ")}]⦄⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(separators, pos):
            return pos
    return len(text)


def signature_end(text, start=0):
    pos = header_end(text, start, (":", "←"))
    return start if pos == len(text) else pos


@cache
def binders(variables, body):
    """Local terms and position-scoped receiver types cannot serve as free references."""
    combined = variables + body
    vlen = len(variables)
    decl_sig_end = vlen + signature_end(body, 0)
    events = []

    def record_binding(pos, ident, ty=None, end=None):
        c = canonical(ident)
        if c and c != "_" and c != "rfl":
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

    # Scan complete binder headers. Indentation delimits tactics, but balanced
    # groups can span dedented lines. A branch ends sooner than a tactic local.
    for m in re.finditer(r"\b(?:fun|case|next|intros?|rintro|rcases|rename_i|obtain|have|let)\b|\|", combined):
        kind, pos = m[0], m.start()
        stop = subblock_end(combined, pos)
        header = combined[m.end():stop]
        if kind in ("fun", "case", "next", "|"):
            arrow = header_end(header, 0, ("=>", "|"))
            if not header.startswith("=>", arrow):
                continue
            header = header[:arrow]
            rhs = m.end()+arrow+2
            if kind == "case":
                header = re.sub(rf"^\s*\.?{NAME}", "", header)
            if kind == "|":
                bar = combined.find("|", rhs, stop)
                if bar >= 0 and "\n" not in combined[rhs:bar]:
                    stop = bar
            if kind == "fun" and combined[rhs:].lstrip().startswith("?_"):
                stop = subblock_end(combined, pos, True)
        else:
            if kind == "rcases":
                parts = re.split(r"\bwith\b", header, maxsplit=1)
                if len(parts) != 2:
                    continue
                header = parts[1]
                pos = stop-len(header)
            if kind in ("have", "let") and not header.lstrip().startswith(("⟨", "(")):
                continue  # Ordinary names and local function parameters are handled separately.
            header = header[:header_end(header, 0, (":=", "←", "<;", "<|", ";"))]
            stop = subblock_end(combined, m.start(), True)
        # The typed events above carry the receiver type and take precedence.
        header = re.sub(r":[^,)}⦄\]⟩]*", " ", header)
        for b in re.findall(ID, header):
            record_binding(pos, b, None, stop)

    for m in re.finditer(r"[∀∃]\s*(?=⟨)", combined):
        end = header_end(combined, m.end(), (",", "→"))
        for b in re.findall(ID, combined[m.end():end]):
            record_binding(m.end(), b, None, subblock_end(combined, m.start(), True))

    # Remaining tactic and expression binders.
    for pat in (
        r"\b(?:induction|cases)\b[^\n;]*?\bwith[ \t]+([^\n;|]+)",
        rf"(?:∑|∏|⨆|⨅)\s*({ID})",
        rf"\b(?:have|let|suffices|set|by_cases|by_contra!?|for)\s+(?:rec\s+)?({ID})",
        rf"\b(?:cases|if)\s+({ID})\s*:(?!=)",
        rf"\bgeneralize\b[^\n;]*?=\s*({ID})",
        rf"\bchoose\s+([^\n]+?)\s+using\b",
        rf"\b(?:ext|funext)\s+({ID}(?:[ \t]+{ID})*)",
        r"(?:∀|∃!?)\s*([^:=→\n,∈⦃\(\{]+)",
        rf"(?m)^[ \t]+{ID}((?:[ \t]+{ID})+)[ \t]*:=",
    ):
        for m in re.finditer(pat, combined):
            chunk = m[1]
            chunk = re.sub(r":[^,\)\]⟩;]*", " ", chunk)
            if re.match(r"(?:have|let)\b", m[0]) and re.match(rf"\s*:(?!=)\s*{NAME}", combined[m.end():]):
                continue
            end = subblock_end(combined, m.start(), strict_less=True)
            for b in re.findall(ID, chunk):
                record_binding(m.start(), b, None, end)
    events.sort(key=lambda e: e[0])
    return tuple(events)


def receiver_type(events, var, pos):
    active = None
    for start, end, name, ty in events:
        if start > pos:
            break
        if name == var and pos < end:
            active = ty
    return active


def usage(items, closure, root=None):
    pool, fields = {}, set()
    for decl in items:
        pool.setdefault(decl.full, []).append(decl)
        if decl.kind == "structure":
            for f in re.findall(rf"(?m)^\s+({ID})\s*(?::|\()", decl.body):
                fields.add(decl.full+"."+canonical(f))
    last = {d.full.rsplit(".", 1)[-1] for d in items if root or d.kind in DEFS}
    edges = {d: set() for d in items}
    for caller in items:
        vlen = len(caller.variables)
        events = binders(caller.variables, caller.body)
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
            if root and m.start() and caller.body[m.start()-1] == "`":
                continue  # Quoted Lean names are data, not constant dependencies.
            if token.rsplit(".", 1)[-1] not in last and not (root and token.split(".")[0] in last):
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
            if any(start <= vlen+m.start() < end and n == first for start, end, n, _ in events):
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
                if root and not target and dot:
                    target = resolve(first)  # e.g. audit.toIO
                if not target or (not dot and "protected" in target.mods):
                    continue
            if target.kind in DEFS or root:
                edges[caller].add(target)
    todo = [d for d in items if (d.full == root if root else d.kind in PROOFS)]
    if root:
        check(len(todo) == 1 and todo[0].kind == "def", "audit", root)
    used = set(todo)
    while todo:
        for target in edges[todo.pop()]-used:
            used.add(target)
            todo.append(target)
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
    roster = clean.partition("let definitions : Array Name := #[")[2].partition("]")[0]
    usage(items, closure)
    check(re.findall(r"\x60([\w.]+)", roster) == [d.full for d in items if d.kind in DEFS],
          "audit", "definition list")
    for marker in ("reached.contains n", "dependencies env #[capstoneName]", "env.checked.get.constants",
                   "distinct := distinct.insert n", "foundDefs.size == definitions.size"):
        check(marker in clean, "audit", marker)
    inspect_audit(audit)
    return items


def inspect_audit(audit):
    # Keep a token for every literal so even a standalone string fails the EOF check.
    code = blank(audit, literals=True)
    split = re.split(r"(?m)^run_cmd\s+do\b", code)
    check(len(split) == 2, "audit", "final command")
    prefix, guard = split
    end = re.search(r'(?m)^    IO\.println s!"', guard)
    check(end and not guard[end.end():].strip(), "audit", "trailing code")
    check(not re.search(r"(?m)^\S", guard), "audit", "additional command")
    check(re.search(r'unless rest\.allErrors\.isEmpty && input\.atEnd rest\.pos do\s+throwError "', guard),
          "audit", "EOF guard")
    for marker in ("env.checked.get.constants.map₂", "#[`main]", "ci.getUsedConstantsAsSet",
                   "for (n, ci) in locals", "if seen.contains n then reached", "else throwError",
                   "todo := todo.push dep", "(← getFileMap).source", "Parser.parseCommand", "withRef cmd",
                   "(← getRef).getTailPos?", "Parser.whitespace.run", "input.atEnd rest.pos"):
        check(marker in guard, "audit", marker)
    usage(declarations("Audit", audit[:len(prefix)]), {"Audit": set()}, "main")


def python_inventory(text):
    """Resolve loads in source order, following direct calls without executing the program."""
    tree = ast.parse(text)
    compile(tree, "<inventory>", "exec")
    kinds = (ast.FunctionDef, ast.AsyncFunctionDef)
    functions = {n for n in ast.walk(tree) if isinstance(n, kinds)}
    tables, closures, classes, used, visited = {}, {}, {}, set(), set()
    pending, active = [], set()

    # Python fixes function locals at compile time, even before their first store.
    todo = [symtable.symtable(text, "<inventory>", "exec")]
    while todo:
        table = todo.pop()
        todo.extend(table.get_children())
        if table.get_type() == "function":
            tables[table.get_lineno(), table.get_name()] = table

    def scope(parent, kind, names=None):
        return dict(parent=parent, kind=kind, names={} if names is None else names, glob=(), outer=())

    root = scope(None, "module")

    def mapping(env, name, store=False):
        while env:
            if name in env["glob"]:
                return root["names"]
            if name not in env["outer"] and (store or name in env["names"]):
                return env["names"]
            env, store = env["parent"], False
        return root["names"]

    def bind(env, name, value=None):
        if name:
            mapping(env, name, True)[name] = value

    def load(value):
        if value in closures and value not in used:
            used.add(value)
            pending.append(value)
        return value

    def visit(fn):
        if fn in closures and fn not in active:
            active.add(fn)
            visited.add(fn)
            frame = closures[fn]
            walk(fn.body, dict(frame, names=frame["names"].copy()))
            active.remove(fn)

    def nested(env):
        while env["kind"] == "class":
            env = env["parent"]
        return env

    def generics(node, env):
        if node.type_params:
            env = scope(env, "type", dict.fromkeys(p.name for p in node.type_params))
            walk(node.type_params, env)
        return env

    def walk(node, env, value=None):
        if node is None:
            return
        if isinstance(node, list):
            for child in node:
                walk(child, env)
        elif isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Load):
                return load(mapping(env, node.id).get(node.id))
            bind(env, node.id, value)
        elif isinstance(node, ast.Attribute):
            attrs = classes.get(walk(node.value, env), {})
            if isinstance(node.ctx, ast.Load):
                return load(attrs.get(node.attr))
            attrs[node.attr] = value
        elif isinstance(node, ast.Call):
            fn = walk(node.func, env)
            walk(node.args + node.keywords, env)
            if fn in classes:
                visit(load(classes[fn].get("__init__")))
                return fn
            visit(fn)
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            rhs = walk(node.value, env)
            if isinstance(node, ast.AnnAssign):
                walk(node.annotation, env)
                if node.value is None:
                    return
            if isinstance(node, ast.NamedExpr):
                while env["kind"] == "comp":
                    env = env["parent"]
            for target in node.targets if isinstance(node, ast.Assign) else [node.target]:
                walk(target, env, rhs)
            return rhs
        elif isinstance(node, (ast.ListComp, ast.DictComp, ast.SetComp, ast.GeneratorExp)):
            inner = scope(nested(env), "comp")
            for j, gen in enumerate(node.generators):
                walk(gen.iter, env if j == 0 else inner)
                walk(gen.target, inner)
                walk(gen.ifs, inner)
            walk([node.key, node.value] if isinstance(node, ast.DictComp) else node.elt, inner)
        elif isinstance(node, kinds + (ast.Lambda,)):
            named = isinstance(node, kinds)
            if named:
                walk(node.decorator_list, env)
            args = node.args
            walk(args.defaults + args.kw_defaults, env)
            params = generics(node, env) if named else env
            table = tables[node.lineno, node.name if named else "lambda"]
            inner = scope(nested(params), "function", dict.fromkeys(table.get_locals()))
            inner.update(glob=table.get_globals(), outer=table.get_nonlocals())
            if env["kind"] == "class" and args.args and args.args[0].arg in ("self", "cls"):
                inner["names"][args.args[0].arg] = env["owner"]
            closures[node] = inner
            for arg in [*args.posonlyargs, *args.args, args.vararg, *args.kwonlyargs, args.kwarg]:
                if arg:
                    walk(arg.annotation, params)
            if not named:
                return load(node)
            walk(node.returns, params)
            bind(env, node.name, node)
            if env["kind"] == "class" and any(isinstance(d, ast.Name) and d.id == "property"
                                              for d in node.decorator_list):
                load(node)
        elif isinstance(node, ast.ClassDef):
            walk(node.decorator_list, env)
            params = generics(node, env)
            walk(node.bases + node.keywords, params)
            classes[node] = {}
            walk(node.body, dict(scope(params, "class", classes[node]), owner=node))
            bind(env, node.name, node)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            key = "glob" if isinstance(node, ast.Global) else "outer"
            env[key] = (*env[key], *node.names)
        elif isinstance(node, ast.TypeAlias):
            walk(node.value, generics(node, env))
            walk(node.name, env)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                bind(env, item.asname or item.name.split(".")[0])
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            walk(node.iter, env)
            walk(node.target, env)
            walk(node.body + node.orelse, env)
        elif isinstance(node, ast.ExceptHandler):
            walk(node.type, env)
            bind(env, node.name)
            walk(node.body, env)
            bind(env, node.name)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar, ast.MatchMapping)):
                bind(env, node.rest if isinstance(node, ast.MatchMapping) else node.name)
            if isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name):
                load(mapping(env, node.target.id).get(node.target.id))
            for child in ast.iter_child_nodes(node):
                walk(child, env)

    walk(tree, root)
    for fn in pending:  # Includes functions passed as values and late-bound mutual recursion.
        if fn not in visited:
            visit(fn)
    check(functions <= used, "python", sorted((f.name, f.lineno) for f in functions-used))
    return len(functions)


def transform(values, mobius=False):
    """Recursive Hadamard or squarefree coefficient transform."""
    if len(values) == 1:
        return list(values)
    n = len(values)//2
    a, b = transform(values[:n], mobius), transform(values[n:], mobius)
    if mobius:
        return a + [y-x for x, y in zip(a, b)]
    return [x+y for x, y in zip(a, b)] + [x-y for x, y in zip(a, b)]


def degrees(values):
    return max((x.bit_count() for x, c in enumerate(transform(values, True)) if c % 2), default=0)


def parity(x):
    return x.bit_count() % 2


def quad(rng, n):
    return tuple(i for i in range(2**n) if i.bit_count() <= 2 and rng.getrandbits(1))


def bit(poly, x):
    return sum(x & m == m for m in poly) % 2


def vector(polys, x):
    return sum(bit(p, x) << j for j, p in enumerate(polys))


def eliminate(n, terms):
    # Independent pivot implementation by recursive restrictions of an ANF.
    edges = sorted(t for t in terms if t.bit_count() == 2)
    if not edges:
        return 0 if any(terms) else (-1)**(0 in terms) * 2**n
    uv = edges[-1]
    u, v = uv & -uv, uv ^ (uv & -uv)
    rest = set(terms)-{uv}
    residual = {x for x in rest if not x & uv}
    for i in rest:
        for j in rest:
            if i & u and j & v:
                residual.symmetric_difference_update({(i ^ u) | (j ^ v)})
    return 2*eliminate(n-2, residual)


@cache
def gf(x, y):
    value = 0
    for j in range(8):
        if y >> j & 1:
            value ^= x << j
    while value >= 256:
        value ^= 0x11B << (value.bit_length()-9)
    return value


@cache
def histogram(m):
    hist = Counter()
    for a in range(256):
        # A whole row of eight binary functionals, advanced by the same linear map.
        basis, x = [0]*8, 1
        for _ in range(m):
            basis = [2*b + (gf(1 << j, x) & 1) for j, b in enumerate(basis)]
            x = gf(x, a)
        masks = [0]
        for t in basis:
            masks = masks + [t ^ k for k in masks]
        # Reverse the powers to put the constant term at the low bit.
        hist.update(int(format(k, f"0{m}b")[::-1], 2) for k in masks)
    check(sum(hist.values()) == 65536, "field")
    return hist


def dense_replay():
    rng = random.Random(1501)
    for n in range(1, 9):
        for _ in range(15):
            p = quad(rng, n)
            check(eliminate(n, p) == sum((-1)**bit(p, i) for i in range(2**n)), "pivot")
    dense = [quad(rng, 10) for _ in range(6)]
    table = [vector(dense, i) for i in range(1024)]
    for pred, target in [(lambda y: y == 63, (21, 64)), (lambda y: y.bit_count() >= 3, (684, 64)),
                         (lambda y: y.bit_count() % 3 == 0, (360, 32))]:
        spec = transform([int(pred(i)) for i in range(64)])
        total = 0
        for a, c in enumerate(spec):
            terms = set()
            for j, p in enumerate(dense):
                if a >> j & 1:
                    terms.symmetric_difference_update(p)
            total += c*eliminate(10, terms)
        check((sum(map(pred, table)), sum(bool(t) for t in spec)) == target and
              total == 64*target[0], "Walsh")
    pair = [(0, 3 << i) for i in range(0, 10, 2)]
    groups = [pair, dense[:2], dense[2:5]]
    exact = estimate = 0
    for mask in range(1, 8):
        polys = [p for j, group in enumerate(groups) if mask >> j & 1 for p in group]
        m = len(polys)
        signs = transform([histogram(m)[i] for i in range(2**m)])
        check(signs[0] == 65536 and all(0 <= s <= 256*(m-1) for s in signs[1:]), "field")
        vals = [vector(polys, x) for x in range(1024)]
        exact += (-1)**(mask.bit_count()-1)*Q(vals.count(0), 1024)
        estimate += (-1)**(mask.bit_count()-1)*Q(sum(signs[x] for x in vals), 65536*1024)
        if mask == 1:
            check((exact, estimate) == (Q(1, 1024), Q(163, 16384)), "field")
    check((exact, estimate) == (Q(343, 1024), Q(11047, 32768)), "joins")
    bias = Q(sum(c*(-1)**x.bit_count() * 2**(102-x.bit_count())
                 for x, c in histogram(51).items()), 2**118)
    check(bias == Q(13229409397824511, 2**60) and 0 <= bias-Q(1, 2**102) <= Q(50, 256), "102")


def score_replay():
    rng = random.Random(1503)
    q = quad(rng, 12)
    counts = [0, 0, 0]
    projected = mixed = 0
    for i in range(4096):
        w = i.bit_count()
        counts = [x+y for x, y in zip(counts, (w == 12, w >= 6, w % 3 == 0))]
        images = [sum((1 & (i >> ((a+j) % 12)) ^ (a < j)) << a for a in range(12))
                  for j in range(3)]
        z = vector([q], images[0]) + 2*bit(q, images[1])
        projected += any((x == 4095) ^ bit(q, x) for x in images)
        total = sum((j+1)*(((i >> j) & 3 == 3) ^ parity((j % 3+1) & z)) for j in range(0, 12, 2))
        mixed += (total >= 6) ^ (w % 3 == 0) ^ (z & 1)
    check(counts == [1, 2510, 1366] and (projected, mixed) == (3577, 1932), "scores")
    edges = [(1 << i) | (1 << j) for i, j in it.combinations(range(20), 2) if rng.getrandbits(1)]
    rows = [transform([(-1)**bit(edges, x)*int(x.bit_count() == k)
                       for x in range(1024)]) for k in range(11)]
    split = 0
    for y in range(1024):
        mask = sum(parity(sum(e >> 10 for e in edges if e & 1 << j) & y) << j for j in range(10))
        for k, row in enumerate(rows):
            split += (-1)**(bit(edges, y << 10)+(k+y.bit_count() == 20))*row[mask]
    check((2**20-split)//2 == (2**20-eliminate(20, edges))//2+(-1)**len(edges) == 524799, "split")
    rng = random.Random(1515)
    dense = [quad(rng, 9) for _ in range(2)]
    terms = [(1 << i | 1 << j, rng.randrange(1, 4), rng.randrange(1, 4))
             for i, j in it.combinations(range(9), 2)]
    extra = [quad(rng, 9) for _ in range(3)]
    signs = transform([histogram(3)[i] for i in range(8)])
    accepted = []
    for x in range(512):
        z = vector(dense, x)
        if (sum(w*((x & e == e) ^ parity(a & z)) for e, a, w in terms) % 3 == 0) ^ (z == 2):
            accepted.append(vector(extra, x))
    check((len(accepted), accepted.count(0)) == (198, 25) and
          Q(sum(signs[x] for x in accepted), 512*65536) == Q(6605, 131072), "triangle")
    # Reconstruct signed digits by contracting three independently populated edge matrices.
    base, packed = 2048, 0
    for z, a in it.product(range(4), repeat=2):
        edges = [[] for _ in range(3)]
        for e, b, w in terms:
            edges[next(j for j in range(3) if not e & (7 << (3*((j+2) % 3))))].append((e, b, w))
        phases = [[] for _ in range(3)]
        for j, poly in enumerate(dense):
            if a >> j & 1:
                for e in poly:
                    phases[next(r for r in range(3) if not e & (7 << (3*((r+2) % 3))))].append(e)
        matrices = []
        for i in range(3):
            mat = {}
            for u, v in it.product(range(8), repeat=2):
                x = u << (3*i) | v << (3*((i+1) % 3))
                exponent = sum(w*((e & x == e) ^ parity(z & b)) for e, b, w in edges[i])
                mat[u, v] = (-1)**bit(phases[i], x)*base**exponent
            matrices.append(mat)
        ab, bc, ca = matrices
        code = sum(ab[i, j]*bc[j, k]*ca[k, i] for i, j, k in it.product(range(8), repeat=3))
        for s in range(sum(w for _, _, w in terms)+1):
            code, shifted = divmod(code+base//2, base)
            if (s % 3 == 0) ^ (z == 2):
                packed += (-1)**parity(z & a)*(shifted-base//2)
        check(code == 0, "packing")
    check(packed == 4*198 and 7**125 < 2**351, "packing")


def modular_replay():
    c = math.comb(74, 37)
    check(c == 1746130564335626209832 and 48*2**148 < (75*c)**2, "central")
    check(Q(75, 2**75)/512 == Q(75, 2**84) and
          Q(15, 16)*Q(112, 81)-Q(5, 4) > Q(1, 24), "saving")
    for b in range(12):
        for t in range(b+1):
            tail = sum(math.comb(b, j)*76**(b-j) for j in range(t+1, b+1))
            check(4**(t+1)*tail <= 80**b, "tail")
    for n in range(1, 14):
        m = (n+1)//2
        for a in range(3):
            masks = [(3 << j) & (2**n-1) for j in range(0, n, 2)]
            table = [sum(x & p == p for p in masks) % 3 == a for x in range(2**n)]
            check((sum(table) % 2 == 1) == ((m-2*a) % 3 != 0), "residue")
        if n % 2:
            coeffs = transform([int(x.bit_count() % 4 == 0) for x in range(2**n)])
            check(all(8*a*a == 2**n for a in coeffs[1:-1]), "Parseval")

    def mul(x, y):
        a, b = x
        d, e = y
        return a*d-b*e, (a-b)*e+b*d

    def fourier(t):
        return list(zip(*(transform(row) for row in zip(*t))))

    def tensor(g, h):
        values = []
        for a, b, d in it.product(range(8), repeat=3):
            terms = [mul(mul(g[a], g[b]), g[d]), mul(mul(h[a], g[b]), g[d]),
                     mul(mul(g[a], h[b]), g[d]), mul(mul(g[a], g[b]), h[d])]
            values.append(tuple(map(sum, zip(*terms))))
        return values

    f = [(1, 0), (0, 1), (-1, -1)]
    phase = [f[x.bit_count() % 3] for x in range(8)]
    tau = transform([1 if x.bit_count() < 2 else -1 for x in range(8)])[1]
    h = [mul(fourier(phase)[1], (1 if x.bit_count() < 2 else -1, 0)) for x in range(8)]
    g = [(tau*x-a, tau*y-b) for (x, y), (a, b) in zip(phase, h)]
    check(all(fourier(g)[x] == (0, 0) for x in (1, 2, 4)), "singleton")
    spec = fourier(tensor(g, h))
    check(spec == tensor(fourier(g), fourier(h)), "tensor")
    support = {i for i, v in enumerate(spec) if v != (0, 0)}
    check(len(support) == 350 and support == {i for i in range(512)
          if sum(((i >> j) & 7).bit_count() == 1 for j in (0, 3, 6)) <= 1}, "masks")


def rank(rows):
    basis = {}
    for x in rows:
        while x and (x & -x) in basis:
            x ^= basis[x & -x]
        if x:
            basis[x & -x] = x
    return len(basis)


def natural_replay():
    for n in range(1, 9):
        ball = [x for x in range(2**n) if 2*x.bit_count() < n]
        rows = [sum(1 << y for y in range(2**n) if x & y == x) for x in ball]
        maj = (1 << 2**n)-1-sum(1 << y for y in ball)
        check(rank(rows+[maj & x for x in rows]) == 2*len(rows), "rank")
        if n <= 4:
            good = sum(2*rank(rows+[v & x for x in rows]) >= 3*len(rows)
                       for v in range(1 << 2**n))
            check(2*good >= 1 << 2**n, "density")


def sample_gates(family, s):
    rng = random.Random(15000+s)
    x = [2 << i for i in range(10)]
    g = [2048 << i for i in range(s-1)]
    for i in range(s-1):
        if family == 0:
            yield ((x[3+i % 7], x[i//7]) if i < 21 else
                   (rng.randrange(1, 128)*16, rng.randrange(1, 8)*2))
        elif family == 1:
            yield (x[2*i], x[2*i+1]) if i < 2 else (rng.randrange(1, 2048), g[i % 2])
        elif family == 2:
            j = i % 2*5
            a, b = list(it.combinations(x[j:j+5], 2))[i//2 % 10]
            yield a ^ (g[i-20] if i >= 20 else 0), b
        elif family == 3:
            yield (((g[i-1] if i else x[0]), x[i+1]) if i < 9 else
                   (g[i-1] ^ x[i % 10], 1 ^ x[(i+3) % 10]))
        else:
            yield rng.randrange(2, 2048 << i), rng.randrange(2, 2048 << i)
    yield sum(g), x[0] ^ x[9]


def flat_dimension(table):
    @cache
    def partners(u):
        delta = [x ^ table[j ^ u] for j, x in enumerate(table)]
        return sum(1 << v for v in range(1, 1024) if delta[v] == delta[0] and
                   all(x == delta[j ^ v] for j, x in enumerate(delta)))

    best = 1

    def search(dim, candidates):
        nonlocal best
        best = max(dim, best)
        # Every subspace has a basis in descending order of highest pivot.
        while candidates and dim + candidates.bit_count().bit_length() > best:
            u = candidates.bit_length()-1
            candidates ^= 1 << u
            if u.bit_length()+dim <= best:
                break
            lower = candidates & ((1 << (1 << (u.bit_length()-1)))-1)
            if 1+dim+lower.bit_count().bit_length() > best:
                search(dim+1, lower & partners(u))

    search(0, (1 << 1024)-2)
    return best


def sweep_replay():
    results = [(2, 128, 128), (3, 128, 192), (3, 128, 224), (4, 161, 128),
               (4, 321, 112), (4, 385, 112), (4, 16, 256), (7, 128, 240), (8, 256, 240),
               (9, 49, 253), (9, 166, 267), (9, 173, 127), (9, 482, 263),
               (9, 509, 265), (9, 512, 258)]
    for case, target in enumerate(results):
        s = 15, 20, 30
        gates = list(sample_gates(case//3, s[case % 3]))
        rows = [2*x+1 for x in range(1024)]
        leaves = [rows]
        for j, (left, right) in enumerate(gates[:-1]):
            refined = []
            for leaf in leaves:
                groups = {(a, b): [] for a, b in it.product(range(2), repeat=2)}
                for r in leaf:
                    a, b = parity(left & r), parity(right & r)
                    groups[a, b].append(r | ((a*b) << (11+j)))
                if all(groups.values()):
                    refined += [groups[a, 0]+groups[a, 1] for a in (0, 1)]
                else:
                    refined.append(list(it.chain.from_iterable(groups.values())))
            leaves = refined
        helpers = [0]*1024
        count = 0
        for r in it.chain.from_iterable(leaves):
            helpers[(r >> 1) % 1024] = r >> 11
            count += parity(gates[-1][0] & r)*parity(gates[-1][1] & r)
        check((10-flat_dimension(helpers), len(leaves), count) == target, "sweep", case)


def block_replay():
    # Matrix units make a complete basis test for the bilinear block identity.
    for x, y in it.product(range(4), repeat=2):
        a, b, c, d = (int(i == x) for i in range(4))
        e, f, g, h = (int(i == y) for i in range(4))
        p, q, r, s = (a+d)*(e+h), (c+d)*e, a*(f-h), d*(g-e)
        t, u, v = (a+b)*h, (c-a)*(e+f), (b-d)*(g+h)
        check((p+s-t+v, r+t, q+s, p-q+r+u) ==
              (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h), "Strassen")
    for d in range(1, 5):
        # Exhaust all flats by row-space closure of independent bases.
        for n in range(d, 6):
            spaces = {frozenset({0})}
            for _ in range(d):
                spaces = {s.union(v ^ x for x in s) for s in spaces for v in range(1, 2**n)
                          if v not in s}
            total = math.prod(Q(2**n-2**i, 2**d-2**i) for i in range(d))
            check(len(spaces) == total, "spaces")
            for U in spaces:
                reps = {min(x ^ u for u in U) for x in range(2**n)}
                check(len(reps) == 2**(n-d) and sum(len(U) for _ in reps) == 2**n, "cosets")
        for u, v in it.product(range(2**d), repeat=2):
            affine = degrees([parity(x & u)*parity(x & v) for x in range(2**d)]) <= 1
            check(affine == (u == v or not u or not v), "polar")
    check(len({x for x in range(4) if x != 3}) == 3 and (0 ^ 1 ^ 2) == 3, "retention")
    for k, m in ((2, 3), (3, 1), (3, 3), (4, 3), (5, 2)):
        vectors = {sum(((x >> (i*k)) % (2**k) == 0) << i for i in range(m))
                   for x in range(2**(k*m))}
        check(len(vectors) == 2**m, "patterns")
        for rows in it.product(range(2**m), repeat=m-1):
            check(any(v and all(not parity(v & a) for a in rows) for v in vectors), "sketch")
    for a in [Q(1, 2), Q(1753, 2000), Q(201, 250), Q(6943, 10000)]:
        for k in range(11):
            check(k+a*(20-2*k) == a*20+(1-2*a)*k >= 10, "split tax")
    for length in range(1, 20):
        check(6*length*Q(1, 48*length) == Q(1, 8) and
              2*(3*length) == 6*length and 3*(3*length)+2 == 9*length+2, "copy")


def arithmetic_replay():
    for q in (1, 2, 3):
        norms = []
        for g in it.product((0, 1), repeat=2**q):
            c = transform(g, True)
            check(all(sum(v for i, v in enumerate(c) if i & x == i) == g[x]
                      for x in range(2**q)), "inversion")
            norms.append(sum(abs(v) for v in c[1:]))
        check(max(norms) == (3**q-1)//2, "joins")
        for n in range(1, 100):
            check(max(j for j in range(n) if q*j < n) == (n-1)//q, "boundary")
    for d in range(1, 11):
        volume = math.prod(1-Q(1, 2**j) for j in range(1, d+1))
        check(volume > Q(1, 4), "volume")
        for n in range(d, 18):
            directions = math.prod(Q(2**n-2**i, 2**d-2**i) for i in range(d))
            check(directions.denominator == 1 and directions <= 4*2**(d*(n-d)), "directions")
        count = sum(a == b or not a or not b for a, b in it.product(range(2**d), repeat=2))
        check(count == 3*2**d-2, "dependence")
    for k, m in ((2, 3), (3, 1), (3, 3), (4, 3), (5, 2)):
        table = [sum((x >> (i*k)) % (2**k) == 0 for i in range(m)) for x in range(2**(k*m))]
        check(degrees([v == 0 for v in table]) == k*m and degrees([v % 2 for v in table]) == k,
              "encoding")
        check(((k-1)*m+m-1, (k-1)*m-m) == (k*m-1, (k-2)*m), "cost")
    check((3*427-1, 3*427-2, 2*427, 427) == (1280, 1279, 854, 427), "cost")
    check([Q(10000, r)-1 for r in (8765, 8040, 6943)] ==
          [Q(247, 1753), Q(49, 201), Q(3057, 6943)], "rates")
    for n in (2048, 4096, 8192, 16384):
        h = math.isqrt(n**3//2048)
        check((n-n//2)*math.comb(n//2, 2) >
              2*h*(n+h+1)+1+n+h+math.comb(n+h, 2), "graph")
    for x in range(8):
        check(sum(x == y for y in list(range(8))*2) == 2, "parity")
    images = [[0]*8, [1]*8]+[[((x >> i) & 1) ^ b for x in range(8)]
                             for i in range(3) for b in (0, 1)]
    quadratics = [tuple(i for i in range(7) if s >> i & 1) for s in range(128)]
    weights = [sum(bit(p, x) for x in range(8)) for p in quadratics]
    check(1 not in weights and 7 not in weights, "OR")
    for route in it.product(images, repeat=3):
        words = [x+2*y+4*z for x, y, z in zip(*route)]
        check(all(sum(bit(p, x) for x in words) % 2 == 0 for p in quadratics), "projection")
    for u, v, w, z in it.product((0, 1), repeat=4):
        cost = u*v-2*u*z-2*v*z+3*z+z*w
        coefs = (-1, -1, 3, 1, -1, 2, 2, -1)
        terms = (u, v, z, w, u ^ v, u ^ z, v ^ z, z ^ w)
        check(2*cost == sum(a*b for a, b in zip(coefs, terms)) and cost >= u*v*w
              and (z != u*v or cost == u*v*w), "penalty")
    check(sum(map(abs, coefs)) == 12 and 6*Q(1, 48) == Q(1, 8) < Q(1, 4), "gap")


def scope_controls():
    seed = "def mask(): return 1\n"
    for body in (
        "def f(mask): return mask()",
        "def f():\n mask = int\n return mask()",
        "def f(): return [mask() for mask in []]",
        "def f(): return (mask() for mask in [])",
        "def f(): return {mask(): mask for mask in []}",
        "def f(): return (lambda mask: mask())(int)",
        "def f(): return (lambda mask=int: mask())()",
        "def f():\n def mask(): return 0\n return mask()",
        "def f():\n match []:\n  case mask: return mask()",
        "def f():\n match []:\n  case [*mask]: return mask[0]()",
        "def f():\n match {}:\n  case {**mask}: return mask[0]()",
        "def f():\n match []:\n  case {'x': _ as mask}: return mask()",
        "def f():\n (mask := int)\n return mask()",
        "def f():\n [(mask := int) for _ in []]\n return mask()",
        "def f():\n mask = int\n def g():\n  nonlocal mask\n  return mask()\n return g()",
        "def f[mask](): return mask()",
        "def f(): return object().mask()",
        "def f(mask=int): return (lambda arg=mask: arg)()",
        "def f():\n try: pass\n except Exception as mask: mask()",
        "def f():\n import math as mask\n return mask.sqrt(4)",
        "def f(): return 1\ndef dead(): return mask()",
    ):
        reject("python", python_inventory, seed+body+"\nf()\n")
    for dead in ("def a(): return a()", "def a(): return b()\ndef b(): return a()",
                 "def a(): return 1\ndef b(): return a()", "def outer():\n def never(): pass\nouter()"):
        reject("python", python_inventory, dead)
    for body in ("def f(): return (lambda mask=mask: mask())()",
                 "def f(mask=mask): return mask()",
                 "def f(): return [mask for mask in mask()]",
                 "def f():\n mask = int\n def g():\n  global mask\n  return mask()\n return g()",
                 "def f[T: mask](): return 1",
                 "def f(): return (lambda: mask())()",
                 "def f(): return [mask for mask in []], mask()"):
        python_inventory(seed+body+"\nf()\n")
    python_inventory(seed+"mask()")
    dead = "def dead(): pass\n"
    cls = "class C:\n def dead(self): pass\n"
    for stmt in ("dead = 1", "del dead", "def dead(): pass", "class dead: pass", "import math as dead",
                 "match 0:\n case dead: pass", "try: pass\nexcept E as dead: pass",
                 "for dead in [0]: pass", "with ctx as dead: pass", "(dead := 1)",
                 "def reset():\n global dead\n dead = 0\nr = reset\nr()"):
        reject("python", python_inventory, dead+stmt+"\ndead\n")
    for stmt in ("C.dead = 1", "D = C; D.dead = 1", "del C.dead", "D = C; del D.dead"):
        reject("python", python_inventory, cls+stmt+"\n_ = C.dead")
    for code in ("def prod(): return 0\nfrom math import prod\nprod([1, 2])",
                 "def outer():\n def n(): return 0\n n = 3\n return n\nouter()",
                 "def outer():\n def n(): pass\n def reset():\n  nonlocal n\n  n=0\n r=reset\n r()\n return n\nouter()",
                 dead+"[dead for dead in []]", dead+"(lambda dead=0: dead)()",
                 "def reset():\n global dead\n dead = 0\nreset()\n"+dead+"r = reset\nr()\ndead",
                 dead+"def read(): return dead\ndead = 0\nread()"):
        reject("python", python_inventory, code)
    for code in (dead+"dead()\ndead = 1", dead+"dead = dead", dead+"(lambda dead=dead: dead)()",
                 dead+"[dead for dead in []]\ndead()", dead+"def read(): return dead\nread()\ndead = 0",
                 "def deco(f): return f\n@deco\ndef f(): pass\nf()",
                 "def helper(): pass\nasync def f(x=helper): return x\na = f",
                 "def a(): return b()\ndef b(): return a()\na()",
                 "class C:\n def live(self): return 1\n_ = C.live",
                 cls+" def use(self): return self.dead()\nC().use()",
                 cls+"D = C; saved = D.dead; C.dead = 0; saved()",
                 dead+"def reset():\n global dead\n dead = 0\nr = reset\n_ = dead\nr()"):
        python_inventory(code)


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
    key = "Track88Degree"
    src = sources[key]

    def change(kind, file, text):
        reject(kind, inspect_sources, {**sources, file: text}, audit)

    def add(kind, extra, before=False):
        text = src.replace("def push ", extra+"\n\ndef push ", 1) if before else src+"\n"+extra+"\n"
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
    for module, anchor, locals_ in (
            ("Track88Degree", "push", ("x", "i", "ih", "a", "h", "n", "k")),
            ("Track88Local", "orTest", ("x", "i", "n", "s")),
            ("Track88Rank", "weight", ("x", "i", "v", "ih"))):
        for ident in locals_:
            code = sources[module].replace("def "+anchor+" ", f"private def {ident} := 0\n\ndef {anchor} ")
            change("unused", module, code)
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
    for private, other in (("private ", "Track88Truncation"), ("", "Track88Width")):
        other_src = sources[other]+"\nprivate lemma client : cross = 0 := rfl\n"
        for before in (True, False):
            extra = private+"def cross := 0\n"
            here = sources["Track88Block"]
            here = here.replace("def root3 ", extra+"def root3 ") if before else here+"\n"+extra
            reject("unused", inspect_sources, {**sources, "Track88Block": here, other: other_src}, audit)
    add("unused", "def Pricing.step (p : Pricing) := 0")
    add("unused", "def Pricing.price (p : Pricing) := 0", True)
    add("unused", "structure Demo where\n  data : Nat\n"
        "def Demo.test (x : Demo) := x.data\n"
        "private theorem testUse (z : Nat) : z.test = z.test := rfl")
    for kind, statement in (
        ("lambda", "let q := fun (phantom : Nat) => phantom"),
        ("match", "rcases h with ⟨phantom, h⟩\n  have _ := phantom"),
        ("induction", "induction x with\n  | zero => trivial\n  | succ phantom ih => exact phantom"),
        ("intro", "intro phantom\n  have _ := phantom"),
        ("branch", "have _ := by\n    let phantom := 0\n    exact phantom"),
        ("tuple", "obtain ⟨⟨phantom,y⟩,z⟩ := h\n  exact phantom"),
    ):
        add("unused", "private def phantom := 4\nprivate lemma trial_"+kind+" : True := by\n  "+statement)
    add("unused", "structure Rep where\n  v : Nat\ndef Rep.succ (x : Rep) := x.v\n"
        "private lemma shadow (x : Rep) : True := by\n  rcases h with ⟨x,y⟩\n  exact x.succ")
    # Positive typed receiver, and a hidden method which collides with it.
    demo = "\nstructure Demo where\n  val : Nat\ndef Demo.f (x : Demo) := x.val\n"
    use = "\nprivate lemma ok (x : Demo) : x.f = x.f := rfl\n"
    usage(declarations(key, demo+use), {key: set()})
    reject("unused", inspect_sources, {**sources, key: src+demo,
           "Track88Block": sources["Track88Block"]+"\nprivate def Demo.f (x : Demo) := 1\n"+use}, audit)
    for extra in ("private def dead : Nat := 23", "def trailingDead := 1", "#eval 1", '"literal"'):
        reject("audit", inspect_sources, sources, audit+"\n"+extra)
    inspect_audit(audit+" -- tail\n/- nested /- comment -/ -/\n")
    reject("unused", inspect_sources, sources, audit.replace("run_cmd", "private def dead := 23\nrun_cmd", 1))
    reject("unused", inspect_sources, sources, audit.replace("def main", "def dead := 1\ndef main")
           .replace("run_cmd do", "run_cmd do\n  let _ := dead"))
    for marker in ("run_cmd do", "#[`main]", "ci.getUsedConstantsAsSet", "else throwError",
                   "input.atEnd rest.pos", "Parser.whitespace.run", "(← getRef).getTailPos?"):
        reject("audit", inspect_audit, audit.replace(marker, "removed"))
    for header in ("rcases h with ⟨\n    dead, _⟩", "have ⟨\n    dead, _⟩ := h",
                   "let\n    dead := 0", "have\n    dead := 0", "rcases h with ⟨⟨\n    dead, _⟩, _⟩",
                   "let ⟨\n    dead, _⟩ := h", "let (\n    dead, _) := h",
                   "case succ\n    _ dead =>", "intro\n    dead", "intros\n    dead",
                   "match h with\n  | some\n    dead =>", "exact fun\n    dead =>",
                   "exact fun (\n    dead : Nat) =>", "exact fun {\n    dead : Nat} =>",
                   "exact fun [\n    dead : Inhabited Nat] =>"):
        for defs, ref in (("private def dead := 1", "dead"), (demo, "dead.f")):
            body = " (dead : Demo) : True := by\n  " if ref != "dead" else " : True := by\n  "
            body += header+(" " if header.endswith("=>") else "\n  exact ")+ref
            for root in ("private lemma client", "def main"):
                sample = defs+"\n"+root+body
                live = sample.replace(header, header.replace("dead", "other"))
                if root == "def main":
                    suffix = audit[audit.index("run_cmd do"):]
                    reject("unused", inspect_audit, sample+"\n"+suffix)
                    inspect_audit(live+"\n"+suffix)
                else:
                    add("unused", sample)
                    usage(declarations(key, live), {key: set()})
    for literal in ("'\"'", r"'\''", r"'\\'", r"'\x22'", r"'\u0022'", r"'\U00000022'", "'λ'"):
        check(blank(literal).strip() == "" and blank("x' y''") == "x' y''", "syntax", literal)
        add("coverage", "private def quote := "+literal+"\nlemma escaped : True := trivial\n"
            "private def otherQuote := "+literal)
    for bad in ('/- unclosed', '"oops', "'oops", r"'\x0'", r"'\uFF'", r"'\U00'"):
        reject("syntax", blank, bad)
    top = sources[TOP]
    change("umbrella", TOP, top+"\npublic lemma extra : True := trivial\n")
    change("coverage", TOP, top.replace("(type_of% @phase_norms)", "True"))
    change("coverage", TOP, top.replace("⟨@evaluation_injective,", "⟨@pair_singleton,"))
    change("imports", TOP, top.replace("public import "+MOD+key, ""))
    change("imports", key, src.replace("module", "module\npublic import "+MOD+TOP))
    for marker in ("importAll := true", "level := .private", "trustLevel := 0", "getProjectionFnInfo?",
                   "declRangeExt.find?", "isGeneratedHelper", "reached.contains n", "distinct := distinct.insert n", "witness.isConstOf", "isDefEq"):
        reject("audit", inspect_sources, sources, audit.replace(marker, "removed"))
    reject("audit", inspect_sources, sources, audit.replace(".Track88.phase_norms,", ".Track88.bogus,"))
    reject("source drift", sealed, {**sources, key: src+"\n"}, audit)
    reject("audit drift", sealed, sources, audit+"\n")


def main():
    data = {name: (BLUE/name).read_bytes() for name in FROZEN}
    frozen(data)
    sources = {p.stem: p.read_bytes().decode() for p in sorted(FRONT.glob("Track88*.lean"))}
    audit = (HERE/"Audit.lean").read_bytes().decode()
    functions = python_inventory(Path(__file__).read_text())
    items = inspect_sources(sources, audit)
    sealed(sources, audit)
    for file in HERE.iterdir():
        if file.is_file():
            text = file.read_text()
            check(len(text.splitlines()) < 1500, "length", file.name)
            check(URI not in text.casefold(), "uri", file.name)
    public = [d.full for d in items if d.kind in PROOFS and not d.private and d.file != TOP]
    for file in ("BRIEF.md", "PROOF_DRAFT.md"):
        doc = (HERE/file).read_text()
        printed = re.findall(r"(?m)^@?(RhoFloor\.Track88\.[\w]+) :", doc)
        check(printed == public, "types", file)
        blocks = re.findall(r"```lean\n(.*?)```", doc, re.S)
        check(digest("".join(blocks).encode()) == TYPES_HASH, "signatures", file)
    print(f"PASS {len(data)} frozen hashes, {len(sources)} modules, source and audit seals")
    print("PASS source inventory", dict(sorted(Counter(d.kind for d in items).items())))
    print(f"PASS {len(public)} exact capstone leaves, {functions} reachable Python functions")
    controls(sources, audit, data)
    scope_controls()
    print(f"PASS {sum(REJECT.values())} category-checked negative controls", dict(sorted(REJECT.items())))
    dense_replay()
    score_replay()
    print("PASS 120 quadratic pivots, F256 joins, 102 bits, projected OR 3577, split 524799, triangle 198")
    modular_replay()
    natural_replay()
    print("PASS 75-bit correction, 512 toy coefficients, 350 masks, MOD3/MOD4, majority ranks and density")
    arithmetic_replay()
    block_replay()
    sweep_replay()
    print("PASS 15 helper sweeps, flats, tax, encoding, MQ graphs, 276 Boolean tops, projections, 16 penalties")


if __name__ == "__main__":
    main()
