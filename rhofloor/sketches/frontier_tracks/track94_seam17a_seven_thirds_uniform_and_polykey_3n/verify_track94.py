#!/usr/bin/env python3
"""Track 94 source inventory, mutation tests and independent finite replays."""
import ast
import hashlib
import itertools as it
import math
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
BLUE = ROOT / "sketches/blueprints/seam_17a_blind_perm_3n"
FROZEN = {
    "SEAM_REPORT.md": "717b6d6aa45bc4c47d8dbc64b5dda263852014f110e64b8d48b59c6b560cc17d",
    "probe_seam17a.py": "6baba54ac27b530a95640e633896f5015b402b0fd2c1d8b20945f40b9fe7c162",
}
DENY = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
        "implemented"+"_by", "ex"+"tern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
URI = "file" + "://"
CAP = "track94_master_capstone"
NS = "RhoFloor.Track94"
MOD = "RhoFloor.Frontier."
TOP = "Track94"
LEAN_HASH = "ba560499a711b41f166ba459e77dd1756cf7b6140aa1b5d8532ff72ce5943d65"
AUDIT_HASH = "dad7d4eb979551d948b9e1d4dd9d7a49763262a5e9481ce684e459aac6e8d198"
TYPES_HASH = "9156779664071c69899885313fd09742c7f9ad599141c47a0ebc8662386f1aa1"
STATUS_HASH = "96fe7d214c230339b9c1c9a7a68e5c44cbc24b573ca5410f9481f94b303528c9"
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
    # The instance dictionary shadows, but never mutates, the class dictionary.
    # Preserve the receiver when a bound method escapes through a local alias.
    instances, attributes, methods = {}, {}, {}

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

    def lookup(obj, name):
        cls = instances.get(obj, obj)
        if name in attributes.get(obj, {}):
            return load(attributes[obj][name])
        member = load(classes.get(cls, {}).get(name))
        if obj in instances and member in closures:
            token = object()
            methods[token] = (member, obj)
            return token
        return member

    def visit(fn, args=()):
        if fn in methods:
            fn, receiver = methods[fn]
            args = (receiver, *args)
        if fn in closures and fn not in active:
            active.add(fn)
            visited.add(fn)
            frame = closures[fn]
            names = frame["names"].copy()
            params = fn.args.posonlyargs + fn.args.args
            names.update((p.arg, arg) for p, arg in zip(params, args))
            walk(fn.body, dict(frame, names=names))
            active.remove(fn)

    def nested(env):
        while env["kind"] == "class":
            env = env["parent"]
        return env

    def generics(node, env):
        if getattr(node, "type_params", ()):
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
        elif isinstance(node, (ast.Tuple, ast.List)):
            if isinstance(node.ctx, ast.Load):
                return tuple(walk(item, env) for item in node.elts)
            parts = value if isinstance(value, tuple) and len(value) == len(node.elts) else [None]*len(node.elts)
            for target, item in zip(node.elts, parts, strict=True):
                walk(target, env, item)
        elif isinstance(node, ast.Attribute):
            obj = walk(node.value, env)
            if isinstance(node.ctx, ast.Load):
                return lookup(obj, node.attr)
            attrs = attributes.get(obj, classes.get(obj, {}))
            if isinstance(node.ctx, ast.Del):
                attrs.pop(node.attr, None)
            else:
                attrs[node.attr] = value
        elif isinstance(node, ast.Call):
            fn = walk(node.func, env)
            supplied = tuple(walk(a, env) for a in node.args)
            walk(node.keywords, env)
            if fn in classes:
                obj = object()
                instances[obj] = fn
                attributes[obj] = {}
                visit(lookup(obj, "__init__"), supplied)
                return obj
            if fn in instances:
                fn = lookup(fn, "__call__")
            visit(fn, supplied)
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
        elif isinstance(node, getattr(ast, "TypeAlias", ())):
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
    cls = "class C:\n def dead(self): pass\n"
    for stmt in ("D, = (C,); D.dead = 1", "[D] = [C]; D.dead = 1",
                 "C, D = 1, C; D.dead = 1", "D, = [C]; del D.dead", "D = C; D.dead = 1"):
        reject("python", python_inventory, cls+"A = C\n"+stmt+"\n_ = A.dead")
    for stmt in ("C.dead = 1; C().dead()", "obj = C(); C.dead = 1; obj.dead()",
                 "obj = C(); obj.dead = 1; obj.dead()", "obj = C(); D = C; D.dead = 1; obj.dead()",
                 "D = C; D.dead = 1; obj = D(); obj.dead()"):
        reject("python", python_inventory, cls+stmt)
    live = cls.replace("dead", "live")
    for stmt in ("C().live()", "obj = C(); obj.live()", "obj = C(); obj.live = 1; _ = C.live",
                 "a = C(); b = C(); a.live = 0; b.live()", "D, = (C,); D().live()",
                 "i = C(); f = i.live; C.live = 0; f()",
                 " def __init__(self): self.live()\nC()",
                 " def __call__(self): self.live()\nobj = C(); obj()",
                 " def __init__(self): self.a = 0\n def __call__(self): self.live()\nC()()"):
        python_inventory(live+stmt)
    scope_controls()
    key = "Track94Dual"
    src = sources[key]

    def edit(old, new):
        check(old in src, "fixture", old)
        reject("unused", inspect_sources, {**sources, key: src.replace(old, new, 1)}, audit)

    edit("def onesAt ", "private def unusedAlias := 1\ndef onesAt ")
    for extra in ("public theorem «hidden name» : True := trivial",
                  "@[simp]\npublic\nlemma\n «multi word» : True := trivial"):
        reject("coverage", inspect_sources, {**sources, key: src+"\n"+extra}, audit)
    demo = "structure Demo where\n  x : Nat\ndef Demo.run (x : Demo) := x.x\n"
    for header in ("intro\n    dead", "intros\n    dead", "let\n    dead := 0",
                   "rcases h with ⟨\n    dead, _⟩", "exact fun (\n    dead : Nat) =>",
                   "case succ\n    _ dead =>", "match h with\n  | some\n    dead =>"):
        for root in ("def main", "private lemma client"):
            for pre, binder, ref in (("def dead := 1\n", "", "dead"), (demo, "(dead : Demo)", "dead.run")):
                body = pre+root+" "+binder+" : True := by\n  "+header+(" " if header.endswith("=>") else "\n  exact ")+ref
                good = body.replace(header, header.replace("dead", "other"))
                if root == "def main":
                    tail = "\n"+audit[audit.index("run_cmd do"):]
                    reject("unused", inspect_audit, body+tail)
                    inspect_audit(good+tail)
                else:
                    reject("unused", usage, declarations(key, body), {key: set()})
                    usage(declarations(key, good), {key: set()})
    for extra in ("def dead := 7", "private def «dead name» := 0", "#eval 1", '"x"'):
        reject("audit", inspect_audit, audit+"\n"+extra)
    reject("unused", inspect_audit, audit.replace("def main", "def dead := 1\ndef main"))
    for literal in ("'\"'", r"'\''", r"'\\'", r"'\x22'", r"'\u0022'", r"'\U00000022'", "'λ'"):
        check(not blank(literal).strip(), "syntax", literal)
        reject("coverage", inspect_sources, {**sources, key: src+"\nprivate def c := "+literal+
            "\npublic theorem «claim» : True := trivial\nprivate def d := "+literal}, audit)
    for bad in ('/- unclosed', '"oops', "'oops", r"'\x0'", r"'\uFF'", r"'\U00'"):
        reject("syntax", blank, bad)
    reject("source drift", sealed, {**sources, key: src+"\n"}, audit)
    reject("audit drift", sealed, sources, audit+"\n")


def logarithm(x):
    """Rational log2 enclosure. Normalize the numerator and denominator by bit length."""
    x = Q(x)
    check(x > 0, "log domain")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x * Q(2)**(-e)
    if y < 1:
        e -= 1
        y *= 2

    def series(t):
        z = (t-1)/(t+1)
        a = Q(0)
        for i in range(59, 0, -2):
            a = Q(1, i) + z*z*a
        a *= 2*z
        return a, a + 2*z**61/(61*(1-z*z))

    left, right = series(y)
    low, high = series(Q(2))
    return e+left/high, e+right/low


def entropy(x):
    return tuple(x*a+(1-x)*b for a, b in zip(logarithm(1/x), logarithm(1/(1-x)), strict=True))


def numeric():
    a, b = logarithm(Q(3, 2))
    check(Q(".58496250072115") < a < b < Q(".58496250072116"), "binomial constant")
    x, y = Q(".2270921952193"), Q(".2270921952194")
    check(entropy(x)[1] < 1-x and entropy(y)[0] > 1-y, "crossing")
    p, r = Q(".7"), Q(".3")
    for alpha, i in ((Q(".0011415797227"), 1), (Q(".0011415797229"), 0)):
        volume = r*entropy(alpha/r)[i] + p*entropy((r-alpha)/p)[i]
        check(volume < p if i else volume > p, "split volume")
    for n in range(1, 121):
        volume = 0
        for d in range(n+1):
            volume += math.comb(n, d)
            check(volume*2**(n-d) <= 3**n, "tilted sum", (n, d))
    for target, s, t, upper in [
            (".6332180669628", ".15954421940204", ".18723279298375", True),
            (".6332180669630", ".15954421940212", ".18723279298389", False),
            (".64", ".162392", ".192824", True)]:
        target, s, t = map(Q, (target, s, t))
        j = 0 if upper else 1
        check((entropy(s)[j] > target) == upper, "first entropy")
        check((s+(1-2*s)*entropy(t)[j] > target) == upper, "second entropy")
        rad = s + 2*(1-2*s)*t*(1-t)
        if target == Q(".64"):
            check(rad < Q(".373") and Q(".373")-(1-Q(".633218066963")) <
                  target-Q(".633218066963"), "secant")
        else:
            check((target+rad < 1) == upper, "radius")
    sq = math.isqrt(1001*10**32)
    opt = (61-Q(sq, 10**16))/136
    check(Q(1, 2)+Q(7, 20)*opt < Q(".575563"), "simplex")
    print("PASS rational ceilings, split threshold, simplex, paired optimum and 7380 tilted sums")


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            first = x & -x
            if first not in pivots:
                pivots[first] = x
                break
            x ^= pivots[first]
    return len(pivots)


def interpolation():
    local = []
    for x in range(32):
        label, u, v = x >> 4, x >> 1 & 7, x & 1
        graph = v == (label ^ (u & 3 == 3)) and (u ^ 5 ^ label).bit_count() <= 1
        local.append(5 if x.bit_count() <= 1 else 2 if graph else 3)

    def evaluate(n, words, d):
        # Generate columns as ANDs of the coordinate vectors on the selected points.
        coords = [sum(((x >> i) & 1) << j for j, x in enumerate(words)) for i in range(n)]
        columns = [(1 << len(words))-1]
        for k in range(1, d+1):
            for indices in it.combinations(range(n), k):
                col = columns[0]
                for i in indices:
                    col &= coords[i]
                columns.append(col)
        return rank(columns)

    check(evaluate(5, [x for x, d in enumerate(local) if d == 5], 1) == 6, "dual")
    tensor = [x+y for x, y in it.product(local, repeat=2)]
    for n, grades, pairs in ((5, local, [(2, 6), (3, 26), (5, 32)]),
                             (10, tensor, [(4, 36), (5, 276), (6, 676)])):
        for d, expected in pairs:
            words = [x for x, cost in enumerate(grades) if cost <= d]
            check(len(words) == expected == evaluate(n, words, d), "rank", (n, d))
    for j in range(1, 9):
        for points in it.combinations(range(8), j):
            dim = rank(x ^ points[0] for x in points)
            edges = Counter(x ^ y for x, y in it.combinations(points, 2))
            check(max(edges.values(), default=0)+dim <= j and 4*dim*(j-dim) <= j*j, "matching")
    histogram = Counter()
    for xs in it.product(range(8), repeat=4):
        d = rank(x ^ xs[0] for x in xs)
        diffs = Counter(x ^ y for x, y in it.combinations(xs, 2) if x != y)
        check(d*max(diffs.values(), default=0) <= (3 if d == 3 else 4), "draw")
        histogram[d] += 1
    check(histogram == {0: 8, 1: 392, 2: 2352, 3: 1344}, "affine ranks")
    print("PASS 5-bit ranks 6, 26, 32 and 10-bit ranks 36, 276, 676, 255 subsets, 4096 draws")


def charts():
    probs = [Q(j, 8) for j in (0, 1, 3, 6, 8)]
    mean = sum(probs)
    for m in (2, 4, 6, 8):
        moment = 0
        for xs in it.product(range(2), repeat=len(probs)):
            weight = math.prod(p if x else 1-p for p, x in zip(probs, xs, strict=True))
            moment += weight*(sum(xs)-mean)**m
        check(moment <= m**m * max(1, mean**(m//2)), "moment")
    for den in (7, 11, 99, 10**16):
        e = Q(1, den)
        for p, a, b in it.product(probs, (-6, 6), (-6, 6)):
            check(abs((p+a*e)/(1+b*e)-p) <= 12*e/(1-6*e), "normalization")
    for mask in range(256):
        basis = [1+(x << 1) for x in range(8) if mask >> x & 1]
        deficit = 4-rank(basis)
        updated = [4-rank(basis+[2*y+1]) for y in range(8)]
        check(sum(updated) <= 6*deficit, "deficit")
    # Every affine chart on the 3-cube, with and without singular fallback.
    hits = Counter()
    invertible = 0
    for cols in it.product(range(8), repeat=3):
        inv = rank(cols) == 3
        invertible += inv
        for b in range(8):
            images = [b, b ^ cols[0], b ^ cols[1], b ^ cols[0] ^ cols[1],
                      b ^ cols[2], b ^ cols[2] ^ cols[0], b ^ cols[2] ^ cols[1],
                      b ^ cols[0] ^ cols[1] ^ cols[2]]
            hits[images[3], images[6]] += 1
            if not inv:
                images = list(range(8))
            check(sum(y.bit_count() <= 1 for y in images) == 4, "ball")
    check(invertible == 168 and len(hits) == 64 and set(hits.values()) == {64}, "pairwise")
    for x in range(32):
        u, y = x >> 2, x & 3
        label = y ^ (u*u & 3)
        check(y == label ^ (u*u & 3), "recovery")
    print("PASS unequal means, normalization, 256 rank deficits, 4096 affine charts")


def hybrids():
    matrices = [(1, 2, 4)]*11 + [(1, 3, 2), (3, 1, 0), (1, 0, 0), (1, 0, 0)]
    actions = [[0, x, y, x ^ y, z, z ^ x, z ^ y, z ^ x ^ y] for x, y, z in matrices]
    # Uniform future via exact subgroup convolution, adaptive past via one forward update.
    state = [1]+[0]*7
    prev = None
    changes = []
    for i in range(16):
        span = {0}
        for row in actions[i:]:
            span = {a ^ b for a in span for b in row}
        now = [Q(sum(state[w ^ v] for v in span), len(span)*9**i) for w in range(8)]
        check(sum(now) == 1, "mass")
        if prev is None:
            check(now == [Q(1, 8)]*8, "uniform")
        else:
            charged = not set(actions[i-1]) <= span
            tv = sum(abs(a-b) for a, b in zip(now, prev, strict=True))/2
            check(tv <= charged*Q(7, 72) and bool(tv) == charged, "hybrid", i)
            if tv:
                changes.append(i-1)
        prev = now
        if i < 15:
            nxt = [sum(state[y ^ v] for v in actions[i]) for y in range(8)]
            for y, mass in enumerate(state):
                nxt[y ^ actions[i][(3*y+i) & 7]] += mass
            state = nxt
    check(changes == [10, 12, 14] and now[0] == Q(8510, 59049), "charges")
    print("PASS 15 adaptive updates, 12 exactly zero, charges at 10, 12, 14")


def gf(a, b):
    raw = 0
    for j in range(4):
        if a >> j & 1:
            raw ^= b << j
    while raw >= 16:
        raw ^= 0b10011 << (raw.bit_length()-5)
    return raw


def matching():
    # Difference process. A control collision preserves the existing difference.
    rows = []
    for start in range(1, 16):
        row = [int(x == start) for x in range(16)]
        for shift in (2, 0, 2):
            nxt = [0]*16
            for z, mass in enumerate(row):
                for t in range(4):
                    nxt[z ^ (t << shift) if z >> (2-shift) & 3 else z] += mass
            row = nxt
        rows.append(row)
    ratio = min(Q(15*sum(u*v for u, v in zip(a, b, strict=True)), 4096)
                for a, b in it.product(rows, repeat=2))
    check(ratio == Q(45, 64), "mixing")
    for x, y, r, expected in ((8900, 10, 9000, Q(401, 405)), (9960, 1, 9980, Q(248527, 249001)),
                              (7550, 10, 8000, Q(121, 128))):
        u, v, q = Q(x, 10000), Q(y, 10000), Q(r, 10000)
        check(u/q+v/q**2 == expected < 1, "recurrence")
        first, second = Q(1), u
        for i in range(2, 129):
            first, second = second, u*second+v*first
            check(second <= q**i, "induction", i)
    check(Q(9, 10)**32 < Q(1, 16) and Q(499, 500)**2048 < Q(1, 16)
          and Q(4, 5)**32 < Q(1, 1024), "exponents")
    law = [0]*256
    for z, v in it.product(range(16), repeat=2):
        powers = [1]
        for _ in range(6):
            powers.append(gf(powers[-1], z))
        mask = sum((gf(v, t) & 1) << i for i, t in enumerate(powers))
        mask |= (mask.bit_count() % 2) << 7
        law[mask] += 1
        perm = [x ^ (mask >> (x//2) & 1) for x in range(16)]
        check(all(perm[perm[x]] == x for x in range(16)) and mask.bit_count() % 2 == 0, "involution")
    for mask, weight in enumerate(law):
        if not weight:
            continue
        for a, b in it.product(range(1, 16), repeat=2):
            active = delta = 0
            for x in range(0, 16, 2):
                u, v = (x & a == a), ((x+1) & a == a)
                s, t = (x & b == b), ((x+1) & b == b)
                active |= ((u ^ v) & (s ^ t)) << (x//2)
                if mask >> (x//2) & 1:
                    delta += u*t + v*s - u*s - v*t
            check(delta % 2 == (mask & active).bit_count() % 2, "active parity")
    # Walsh transform over all 256 subsets of slots.
    for shift in range(8):
        for x in range(256):
            y = x ^ (1 << shift)
            if x < y:
                law[x], law[y] = law[x]+law[y], law[x]-law[y]
    check(law[0] == law[255] == 256 and max(map(abs, law[1:-1])) == 96, "bias")
    print("PASS matching ratios 401/405, 248527/249001, 121/128, mixing 45/64, GF(16) bias 3/8")


def main():
    data = {name: (BLUE/name).read_bytes() for name in FROZEN}
    frozen(data)
    sources = {p.stem: p.read_bytes().decode() for p in sorted(FRONT.glob("Track94*.lean"))}
    audit = (HERE/"Audit.lean").read_bytes().decode()
    functions = python_inventory(Path(__file__).read_text())
    items = inspect_sources(sources, audit)
    sealed(sources, audit)
    check(digest((HERE/"TRACK94_LEAN_STATUS.md").read_bytes()) == STATUS_HASH, "status drift")
    for path in HERE.iterdir():
        if path.is_file():
            body = path.read_bytes().decode()
            check(len(body.splitlines()) < (1460 if path.suffix == ".py" else 1500), "length", path.name)
            check(URI not in body.casefold(), "uri", path.name)
    public = [d.full for d in items if d.kind in PROOFS and not d.private and d.file != TOP]
    for file in ("BRIEF.md", "PROOF_DRAFT.md"):
        doc = (HERE/file).read_bytes().decode()
        printed = re.findall(r"(?m)^@?(RhoFloor\.Track94\.[\w]+)\s*:", doc)
        check(printed == public, "types", file)
        blocks = re.findall(r"```lean\n(.*?)```", doc, re.S)
        check(len(blocks) == 1 and digest(blocks[0].encode()) == TYPES_HASH, "signatures", file)
        check(doc.count(TYPES_HASH) == 1, "signature digest", file)
    print(f"PASS {len(data)} frozen files, {len(sources)} modules, source and audit seals")
    print(f"PASS {len(public)} capstone leaves, {functions} reachable Python functions")
    print("PASS exact signature transcript", TYPES_HASH)
    controls(sources, audit, data)
    print(f"PASS {sum(REJECT.values())} mutation controls", dict(sorted(REJECT.items())))
    numeric()
    interpolation()
    charts()
    hybrids()
    matching()


if __name__ == "__main__":
    main()
