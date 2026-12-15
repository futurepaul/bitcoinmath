#!/usr/bin/env python3
"""Track 89 source inventory, mutation tests and independent finite replays."""
import ast
import hashlib
import itertools as it
import math
import symtable
import sys
from random import Random
import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
BLUE = ROOT / "sketches/blueprints/alien_hunter_15a"
FROZEN = {
    "ALIEN_HUNT_15A.md": "73f44a7fc1b6957024cb6239dfc0ea586414bf748bb092ea69c917f6966a8f89",
    "HIGHER_ORDER_UV_PROOFS_15A.md": "dcbd984e826029bfc500c2f7e1b2c74b964d05fae21ed0f5e41d8c079fffa072",
    "probe_alien15a.py": "1caf77786848f04f0732b722fb88bd9e4bf8578762cf91afad857a47e079ccb8",
}
DENY = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
        "par"+"tial", "opa"+"que", "implemented"+"_by", "ex"+"tern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
URI = "file" + "://"
CAP = "track89_master_capstone"
NS = "RhoFloor.Track89"
MOD = "RhoFloor.Frontier."
TOP = "Track89"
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
        elif text.startswith("''", i):  # Set.image notation
            i += 2
        elif text[i] == "'" and not (i and (text[i-1].isalnum() or text[i-1] in "_'!?»")):
            char = re.compile(r"'(?:[^'\\\n]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|[^xuU\n]))'")
            lit = char.match(text, i)
            check(lit, "syntax", "character")
            hide(i + literals, lit.end())
            i = lit.end()
        elif text[i] == "«":
            end = text.find("»", i+1)
            check(end >= 0, "syntax", "identifier")
            i = end+1
        elif text[i] == '"':
            j = i+1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            check(j < len(text), "syntax", "string")
            hide(i + literals, j+1)
            i = j+1
        else:
            i += 1
    check(depth == 0, "syntax", "block")
    return "".join(chars)

@cache
def clean(text):
    return mask_attributes(blank(text))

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

def canonical(s):
    return s.replace("«", "").replace("»", "")

def qualify(ns, name):
    return name[7:] if name.startswith("_root_.") else ".".join(filter(None, (ns, name)))

@cache
def declarations(file, code):
    src = blank(code)
    normalized = clean(code)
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
    return "private" not in target.mods and target.file in closure[caller.file]

def scopes(caller):
    ns = caller.ns.split(".")
    paths = [".".join(ns[:i]) for i in range(len(ns), -1, -1)]
    return paths + [qualify(scope, op) for op in caller.opens for scope in paths]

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
        if ch in "({[⦃⟨":
            depth += 1
        elif ch in ")}]⦄⟩":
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
                line = text[ls+ind:pos+12]
                sibling = (next_ind == ind and line.startswith(("|", "case", "·", "next"))
                           and text.startswith(("|", "case", "·", "next"), j))
                if sibling or next_ind < ind or (not strict_less and next_ind == ind):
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
            if bracket_depth(head[:g.start()]):
                continue
            for b in re.findall(ID, g[1]):
                record_binding(base + start + g.start(), b, None, end)
        if text[sig_stop:sig_stop+2] == ":=":
            bare = re.sub(r"[\(\{⦃\[][^()\{\}⦃⦄\[\]]*[\)\}⦄\]]", " ", head)
            for b in re.findall(ID, bare):
                record_binding(base + start, b, None, end)

    # Typed binders: (a b : T), {a b : T}, ⦃a b : T⦄, [a : T].
    # Bound inner parameters to their expression, outer parameters to the declaration.
    for m in re.finditer(rf"[\(\{{⦃\[]\s*({ID}(?:\s+{ID})*)\s*:(?!=)\s*({NAME})?", combined):
        end = len(combined)
        if m.start() >= decl_sig_end:
            anchor = re.search(rf"(?:\b(?:fun|have|let|suffices)\b|∀|∃)\s*(?:{ID}\s+)*(?:\([^)]*\)\s*)*$",
                               combined[:m.start()])
            if not anchor:
                continue
            end = subblock_end(combined, anchor.start())
        ty = canonical(m[2]) if m[2] else None
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, ty, end)

    # Inferred binders of declarations and local functions.
    scan_untyped_header(body, vlen, 0)
    for m in re.finditer(rf"\b(?:have|let)\s+(?:rec\s+)?{ID}\b", body):
        scan_untyped_header(body, vlen, m.end(), subblock_end(combined, vlen + m.start()))

    # The local name outlives its parameters.
    for m in re.finditer(rf"\b(?:let|have)\s+(?:rec\s+)?({ID})\s*:(?!=)\s*({NAME})", combined):
        end = subblock_end(combined, m.start(), strict_less=True)
        record_binding(m.start(), m[1], canonical(m[2]), end)

    # Scan complete binder headers. Indentation delimits tactics, but balanced
    # groups can span dedented lines. A branch ends sooner than a tactic local.
    for m in re.finditer(r"\b(?:fun|case|next|intros?|rintro|rcases|cases|induction|rename_i|obtain|have|let)\b|\|", combined):
        kind, pos = m[0], m.start()
        if kind != "|" and re.search(r"(?:\bcase|\|)\s*$", combined[:pos]):
            continue  # A constructor tag such as "case intro" is not a tactic.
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
            if kind in ("rcases", "cases", "induction"):
                parts = re.split(r"\bwith\b", header, maxsplit=1)
                if len(parts) != 2:
                    continue
                header = parts[1]
                if header.lstrip().startswith("|"):
                    continue
                pos = stop-len(header)-1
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
            end = subblock_end(combined, m.start(), strict_less=True)
            for b in re.findall(ID, chunk):
                record_binding(m.start(), b, None, end)
    events.sort(key=lambda e: (e[0], e[3] is not None))
    return tuple(events)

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
            if m.start() and caller.body[m.start()-1] == "`":
                continue  # Quoted names are data.
            token = canonical(m[0])
            if token.rsplit(".", 1)[-1] not in last and token.partition(".")[0] not in last:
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
            position = vlen + m.start()
            binding = next((e for e in reversed(events) if e[2] == first and e[0] <= position < e[1]), None)
            if binding:
                rty = binding[3]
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
                if any(("private" in d.mods) != ("private" in target.mods) for d in pool[name]):
                    continue
                # Require the declared receiver type in the method signature.
                signature = target.body.split(":=", 1)[0]
                if not re.search(rf"[:→]\s*(?:{re.escape(owner.full)}|"
                                 rf"{re.escape(owner.full.split('.')[-1])})\b", signature):
                    continue
            else:
                target = resolve(token)
                if target is None and dot and not first.startswith("_"):
                    target = resolve(first)
                if not target or (not dot and "protected" in target.mods):
                    continue
            if root or target.kind in DEFS:
                edges[caller].add(target)
    if root:
        todo = [d for d in items if d.full == root and d.kind == "def"]
        check(len(todo) == 1, "audit", root)
        used = set(todo)
        while todo:
            for dep in edges[todo.pop()] - used:
                used.add(dep)
                todo.append(dep)
    else:
        used = set().union(*edges.values())
    unused = sorted(d.full for d in items if d.kind in DEFS and d not in used)
    check(not unused, "unused", unused)

def inspect_sources(sources, audit):
    for file, text in list(sources.items()) + [("Audit", audit)]:
        hygiene(file, text)
    closure = dag(sources)
    items = [d for file, text in sorted(sources.items()) for d in declarations(file, text)]
    components = [d.full for d in items if d.kind in PROOFS and "private" not in d.mods and d.file != TOP]
    top = [d for d in items if d.kind in PROOFS and "private" not in d.mods and d.file == TOP]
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
    markers += ("ci.value? true", "env.checked.get.constants", "dependencies env #[capstoneName]",
                "unless reached.contains n", "distinct.size", "checkedDefs.insert n",
                "Lean.declRangeExt.find? env n", "let definitions : Array Name")
    inspect_audit(audit)
    clean = blank(audit)
    for marker in markers:
        check(marker in clean, "audit", marker)
    roster = clean.partition("let expected : Array Name := #[")[2].partition("]")[0]
    check(re.findall(r"\x60([\w.]+)", roster) == components, "audit", "list")
    defs = clean.partition("let definitions : Array Name := #[")[2].partition("]")[0]
    usage(items, closure)
    check(re.findall(r"`([\w.]+)", defs) == [d.full for d in items if d.kind in DEFS],
          "definitions", "roster")
    return items

@cache
def inspect_audit(audit):
    # Preserve literal starts so even an extra string counts as trailing input.
    pieces = re.split(r"(?m)^run_cmd\s+do\b", blank(audit, literals=True))
    check(len(pieces) == 2, "audit", "final command")
    prefix, guard = pieces
    check(not re.search(r"(?m)^\S", guard), "audit", "extra command")
    check(re.search(r'unless rest\.allErrors\.isEmpty && input\.atEnd rest\.pos do\s+throwError "\s*\Z',
                    guard), "audit", "EOF")
    check(re.search(r'if ci\.isDefinition && !seen\.contains n then\s+throwError "', guard),
          "audit", "unreachable definition guard")
    for marker in ("env.checked.get.constants.map₂", "#[`main]", "ci.getUsedConstantsAsSet",
                   "todo := todo.push dep", "seen := seen.insert n", "for (n, ci) in locals",
                   "unless seen.contains `main do throwError", "(← getFileMap).source",
                   "Parser.parseCommand input ctx", "withRef cmd", "(← getRef).getTailPos?",
                   "Parser.whitespace.run", ".setPos tail"):
        check(marker in guard, "audit", marker)
    usage(declarations("Audit", audit[:len(prefix)]), {"Audit": set()}, "main")

def python_inventory(text):
    """Resolve lexical slots in evaluation order without executing the input."""
    tree = ast.parse(text)
    compile(tree, "<inventory>", "exec")
    kinds = (ast.FunctionDef, ast.AsyncFunctionDef)
    comps = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    functions = {n for n in ast.walk(tree) if isinstance(n, kinds)}
    tables, parent, local, glob = {}, {}, {}, {}
    todo = [symtable.symtable(text, "<inventory>", "exec")]
    while todo:
        table = todo.pop()
        todo.extend(table.get_children())
        if table.get_type() == "function":
            tables[table.get_lineno(), table.get_name()] = table

    # Values are sets of possible function/class identities. Classes own the
    # same slots through every alias. Only a definite store kills a prior value.
    unknown = frozenset({None})
    state, active, seen, pending, visited = {}, set(), set(), [], set()

    def scope(node, env, names=(), globals_=()):
        parent[node], local[node], glob[node] = env, set(names), set(globals_)
        return node

    def slot(env, name, store=False):
        while env != tree:
            if name in glob[env]:
                break
            dynamic = isinstance(env, (ast.ClassDef, *comps)) and (store or (env, name) in state)
            if name in local[env] or dynamic:
                return env, name
            env = parent[env]
        return tree, name

    def read(values):
        for fn in values:
            if isinstance(fn, (*kinds, ast.Lambda)) and fn not in seen:
                seen.add(fn)
                pending.append(fn)
        return values

    def call(fn):
        if isinstance(fn, ast.ClassDef):
            for init in read(state.get((fn, "__init__"), unknown)):
                call(init)
            return frozenset({fn})
        if fn in seen and fn not in active:
            active.add(fn)
            visited.add(fn)
            walk(fn.body, fn)
            active.remove(fn)
        return unknown

    def alternatives(options, evaluate):
        """Join both return values and side effects of mutually exclusive paths."""
        nonlocal state
        if len(options) == 1:
            return evaluate(next(iter(options)))
        before, paths, values = state, [], frozenset()
        for option in options:
            state = before.copy()
            values |= evaluate(option)
            paths.append(state)
        keys = set().union(*paths)
        state = {k: frozenset().union(*(path.get(k, unknown) for path in paths)) for k in keys}
        return values

    def walk(node, env, value=unknown):
        def unpack(expr):
            if isinstance(expr, (ast.Tuple, ast.List)) and not any(isinstance(e, ast.Starred) for e in expr.elts):
                return [unpack(e) for e in expr.elts]
            return walk(expr, env)
        def bind(target, val):
            if isinstance(target, (ast.Tuple, ast.List)) and isinstance(val, list) and len(target.elts) == len(val) and not any(isinstance(e, ast.Starred) for e in target.elts):
                for t, v in zip(target.elts, val): bind(t, v)
            else: walk(target, env, unknown if isinstance(val, list) else val)
        if node is None:
            return unknown
        if isinstance(node, list):
            for child in node:
                walk(child, env)
                if isinstance(child, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                    break
        elif isinstance(node, (ast.Name, ast.Attribute, ast.AugAssign)):
            aug = isinstance(node, ast.AugAssign)
            target = node.target if aug else node
            load = isinstance(target.ctx, ast.Load)
            if isinstance(target, ast.Name):
                keys = [slot(env, target.id, not load)]
            elif isinstance(target, ast.Attribute):
                keys = [(owner, target.attr) for owner in walk(target.value, env)]
            else:
                walk(target, env)
                keys = []
            if load or aug:
                values = read(frozenset().union(*(state.get(k, unknown) for k in keys)))
                if load:
                    return values
                walk(node.value, env)
            for k in keys:
                if k[0] is not None:
                    state[k] = value if len(keys) == 1 else state.get(k, unknown) | value
        elif isinstance(node, ast.Call):
            targets = walk(node.func, env)
            walk(node.args + node.keywords, env)
            return alternatives(targets, call)
        elif isinstance(node, (ast.If, ast.IfExp)):
            walk(node.test, env)
            return alternatives([node.body, node.orelse], lambda arm: walk(arm, env))
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            rhs = unpack(node.value) if node.value is not None else unknown
            if isinstance(node, ast.AnnAssign):
                walk(node.annotation, env)
                if node.value is None:
                    return unknown
            if isinstance(node, ast.NamedExpr):
                while isinstance(env, comps):
                    env = parent[env]
            for target in node.targets if isinstance(node, ast.Assign) else [node.target]:
                bind(target, rhs)
            return unknown if isinstance(rhs, list) else rhs
        elif isinstance(node, comps):
            scope(node, parent[env] if isinstance(env, ast.ClassDef) else env)
            for j, gen in enumerate(node.generators):
                walk(gen.iter, node if j else env)
                walk(gen.target, node)
                walk(gen.ifs, node)
            walk([node.key, node.value] if isinstance(node, ast.DictComp) else node.elt, node)
        elif isinstance(node, (*kinds, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            walk(getattr(node, "decorator_list", []), env)
            outer = parent[env] if isinstance(env, ast.ClassDef) else env
            if params := getattr(node, "type_params", []):
                outer = scope(params[0], outer, (p.name for p in params))
                walk(params, outer)
            if isinstance(node, ast.TypeAlias):
                walk(node.value, outer)
                walk(node.name, env)
                return unknown
            if isinstance(node, ast.ClassDef):
                walk(node.bases + node.keywords, outer)
                walk(node.body, scope(node, outer))
            else:
                args = node.args
                walk(args.defaults + args.kw_defaults, env)
                for arg in [*args.posonlyargs, *args.args, *args.kwonlyargs, args.vararg, args.kwarg]:
                    walk(arg, outer)
                walk(getattr(node, "returns", None), outer)
                table = tables[node.lineno, getattr(node, "name", "lambda")]
                scope(node, outer, table.get_locals(), table.get_globals())
                if isinstance(env, ast.ClassDef) and args.args and args.args[0].arg in {"self", "cls"}:
                    state[node, args.args[0].arg] = frozenset({env})
                if isinstance(node, ast.Lambda):
                    return read(frozenset({node}))
            state[slot(env, node.name, True)] = frozenset({node})
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                state[slot(env, item.asname or item.name.split(".")[0], True)] = unknown
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            walk(node.iter, env)
            walk(node.target, env)
            walk(node.body + node.orelse, env)
        elif isinstance(node, ast.ExceptHandler):
            walk(node.type, env)
            if node.name:
                state[slot(env, node.name, True)] = unknown
            walk(node.body, env)
            if node.name:
                state[slot(env, node.name, True)] = unknown
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar, ast.MatchMapping)):
                if name := node.rest if isinstance(node, ast.MatchMapping) else node.name:
                    state[slot(env, name, True)] = unknown
            walk(list(ast.iter_child_nodes(node)), env)
        return unknown

    walk(tree.body, tree)
    for fn in pending:  # Follow escaped callables after direct calls and late bindings.
        if fn not in visited:
            call(fn)
    check(functions <= seen, "python", sorted((f.name, f.lineno) for f in functions-seen))
    return len(functions)

def python_controls():
    lead = "def shadow(): return 0\n"
    negative = [
        "def run(shadow): return shadow()\nrun(None)",
        "def run():\n shadow = lambda:1\n return shadow()\nrun()",
        "def run():\n match 1:\n  case shadow: return shadow\nrun()",
        "def run():\n match 1:\n  case [*shadow]: return shadow\nrun()",
        "def run():\n match 1:\n  case {'x': shadow}: return shadow\nrun()",
        "def run(): return (shadow := 2)\nrun()",
        "def run():\n [(shadow:=i) for i in ()]\n return shadow\nrun()",
        "def run[shadow](): return shadow\nrun()",
        "def run(): return [shadow() for shadow in []]\nrun()",
        "def run(): return {shadow for shadow in []}\nrun()",
        "def run(): return {shadow:0 for shadow in []}\nrun()",
        "(lambda shadow=1: shadow)()",
        "def run():\n def shadow(): return 1\n return shadow()\nrun()",
        "def run():\n shadow = 1\n def f():\n  nonlocal shadow\n  return shadow\n return f()\nrun()",
        "def run(): return shadow()\n",
        "def run():\n def shadow(): return 1\n return 2\nshadow()\nrun()",
        "obj.shadow()",
        "def run():\n match 1:\n  case [_, x] as shadow: return shadow\nrun()",
        "def run():\n match 1:\n  case {'name':_, **shadow}: return shadow\nrun()",
        "def run():\n match 1:\n  case C(arg=shadow): return shadow\nrun()",
        "def run(): return [shadow() for x in [] for shadow in x]\nrun()",
        "def run():\n try: pass\n except Exception as shadow: return shadow\nrun()",
        "def run():\n with x as shadow: return shadow\nrun()",
        "def run():\n import os as shadow\n return shadow\nrun()",
        "def run():\n del shadow\n return shadow\nrun()",
        "def run():\n for shadow in []: return shadow\nrun()",
        "def run():\n shadow: int\n return shadow\nrun()",
        "def run():\n type Alias[shadow] = list[shadow]\n return Alias\nrun()",
        "def run():\n def a(): return b()\n def b(): return a()\n return shadow()\nrun()",
        "def run():\n def a(): return shadow()\n return 1\nrun()",
        "async def run(shadow): return await shadow()\nrun(None)",
        "def shadow(): return 2\nshadow()",
    ]
    positive = [
        "shadow()", "x=shadow", "x = [shadow() for _ in []]",
        "x=[shadow for shadow in shadow()]", "(lambda shadow=shadow(): shadow)()",
        "def run(shadow=shadow()): return shadow\nrun()",
        "@shadow\ndef run(): return 1\nrun()",
        "def run():\n global shadow\n return shadow\nrun()",
        "def run():\n def shadow(): return 0\n return shadow()\nrun()\nshadow()",
        "def run():\n def inner(): return shadow\n return inner()\nrun()",
        "def run[T: shadow](): return T\nrun()",
        "def run[shadow](arg=shadow): return shadow\nrun()",
        "def run():\n match 1:\n  case z: return shadow(z)\nrun()",
        "if (x := shadow()): pass",
        "def run():\n match 1:\n  case x if shadow(): return x\nrun()",
        "def run():\n match 1:\n  case shadow.x: return 0\nrun()",
        "def run():\n match 1:\n  case shadow(x): return x\nrun()",
        "def run():\n shadow = 2\n def a():\n  global shadow\n  return shadow()\n return a()\nrun()",
        "def run():\n def inner(shadow=shadow): return shadow()\n return inner()\nrun()",
        "def run(): return [x for x in shadow() if x]\nrun()",
        "def run(): return {shadow():x for x in []}\nrun()",
        "def run(): return [(x:=shadow()) for _ in ()]\nrun()",
        "type Alias[T=shadow] = list[T]",
        "def run[T=shadow](): return T\nrun()",
        "class C:\n shadow = 1\n def f(self): return shadow()\nC().f()",
        "async def run(): return shadow()\nrun()",
        "def run():\n [x for x in (shadow(),)]\n return 1\nrun()",
        "def run():\n def nested(): return 2\n def sub():\n  nonlocal nested\n  return nested()\n return sub()\nrun()\nshadow()",
    ]
    reset = "def reset():\n global shadow\n shadow = 0\nr = reset\n"
    cls = "class C:\n def f(self): pass\n"
    negative.extend([
        "shadow = 1\nshadow", "del shadow\nshadow", "import math as shadow\nshadow",
        "from math import prod as shadow\nshadow", "match 0:\n case shadow: shadow",
        "try: pass\nexcept Exception as shadow: shadow", reset+"r()\n_ = shadow",
        "def read(): return shadow\nshadow = 0\nread()",
    ])
    failures = ["def prod(): return 0\nfrom math import prod\nprod([1])",
                "def run():\n def n(): return 0\n n = 3\n return n\nrun()",
                "def a(): return b()\ndef b(): return a()",
                "def run():\n def n(): pass\n def reset():\n  nonlocal n\n  n=0\n r=reset\n r()\n return n\nrun()"]
    for change in ("C.f=1", "D=C; D.f=1", "D,=(C,); D.f=1", "[D,_]=[C,1]; D.f=1", "(E,(D,))=(1,(C,)); D.f=1", "del C.f", "D=C; del D.f", "if flag: C.f=1\nelse: del C.f"):
        failures.append(cls+change+"\n_ = C.f")
    for snippet in failures:
        reject("python", python_inventory, snippet)
    positive.append(reset+"maybe = r if flag else print\nmaybe()\nshadow")
    positive.extend([reset+"_ = shadow\nr()", "shadow()\nshadow=0", "shadow\nimport math as shadow",
                     "shadow\nmatch 0:\n case shadow: pass", "shadow\ntry: pass\nexcept E as shadow: pass",
                     "if flag: shadow = 1\nshadow", "def read(): return shadow\nread()\nshadow = 0"])
    extra = ["def deco(f): return f\n@deco\ndef f(): pass\nf()",
             "def helper(): pass\nasync def f(x=helper): return x\na=f",
             "def a(): return b()\ndef b(): return a()\na()",
             "def run():\n def n(): pass\n n()\n n=3\n return n\nrun()",
             cls+"if flag: C.f=1\n_ = C.f", cls+"C.f += 1", cls+" def g(self): self.f()\nC().g()",
             cls+"D=C; saved=D.f; del C.f; saved()",
             cls+cls.replace("C:", "B:")+"D=C if flag else B\nD.f=1\n_ = C.f\n_ = B.f"]
    for snippet in extra:
        python_inventory(snippet)
    for body in negative:
        reject("python", python_inventory, lead+body)
    for body in positive:
        python_inventory(lead+body)
    return len(positive) + len(extra)

LEAN_HASH = "da0e98a4bb5bad98a3e33f694ee6a0176b9245833ed64e33003002b9f77de538"
AUDIT_HASH = "81a7d8150bc5fad6e91f7ed9a719353def3f6f275618e320dfdbd91ade12ff2c"

def sealed(sources, audit):
    payload = b"".join((k+".lean").encode()+b"\0"+s.encode()+b"\0"
                       for k, s in sorted(sources.items()))
    check(digest(payload) == LEAN_HASH, "source seal")
    check(digest(audit.encode()) == AUDIT_HASH, "audit seal")

def local_usage(text):
    usage(declarations("Fixture", text), {"Fixture": set()})

def controls(sources, audit):
    key = "Track89Prices"

    def change(extra):
        return sources | {key: sources[key]+"\n"+extra+"\n"}

    reject("frozen", frozen, {})
    reject("length", hygiene, "fixture", "\n"*1500)
    reject("uri", hygiene, "fixture", "-- "+URI)
    for token in DENY:
        reject("token", hygiene, "fixture", "-- "+token.upper())
    for bad in ('"open', "/- /- -/", "'\\xF'", "'\\u123'", "'\\U0132'", "«oops", "@[test"):
        reject("syntax", clean, bad)
    for c in ('"', "\\'", "\\\\", "\\x22", "\\u0022", "\\U00000022"):
        line = "example' := '"+c+"'"
        check(blank(line).strip() == "example' :=", "character", c)
        for kind in ("lemma", "theorem"):
            pair = line+"\n"+kind+" uncovered : True := by trivial\n"+line
            reject("coverage", inspect_sources, change(pair), audit)
    check(blank("v'' v' '' S") == "v'' v' '' S", "prime")
    check(not declarations("Fixture", '/- /- def x -/ -/ -- lemma y\n"theorem q"'), "comments")
    reject("coverage", inspect_sources, change("@[simp, foo [1]] public\nprotected lemma extra : True := by trivial"), audit)
    reject("inventory", declarations, "Fixture", "elab_rules : command => def hidden := 1")
    reject("imports", dag, sources | {key: sources[key]+"\nimport "+MOD+TOP})
    reject("imports", dag, sources | {key: "import "+MOD+"Track89Ghost\n"+sources[key]})
    reject("coverage", inspect_sources,
           sources | {TOP: sources[TOP].replace("@beta_comm", "@beta_radical", 1)}, audit)
    reject("umbrella", inspect_sources, sources | {TOP: sources[TOP].replace(CAP, "other")}, audit)
    for marker in ("witness.isConstOf n", "unless reached.contains n", "dependencies env names",
                   "isDefEq actual wanted", "dependencies env #[capstoneName]", "distinct.size",
                   "env.checked.get.constants", "checkedDefs.insert n", "Lean.declRangeExt.find?"):
        reject("audit", inspect_sources, sources, audit.replace(marker, "-- "+marker))
    reject("definitions", inspect_sources, sources, audit.replace("\x60"+NS+".Ambient,", ""))
    reject("source seal", sealed, change("-- whitespace"), audit)
    reject("audit seal", sealed, sources, audit+" ")
    dead = "private def dead : Nat := 23\n"
    reject("unused", inspect_audit, audit.replace("def main", dead+"private def chain := dead\ndef main"))
    for tail in (dead, "  #check Nat", '"extra"', "run_cmd do pure ()"):
        reject("audit", inspect_audit, audit+tail)
    for marker in ("ci.isDefinition", "Parser.whitespace.run", "getTailPos?", "input.atEnd rest.pos"):
        reject("audit", inspect_audit, audit.replace(marker, "disabled"))
    reject("unused", inspect_audit, audit.replace("def main", dead+"def main"))
    inspect_audit(audit+" /- nested /- ok -/ -/ -- ok\n")
    pre = "@[irreducible] private noncomputable def dead : Nat := 0\n"
    for body in (
        "have ⟨dead, _⟩ := h\n  exact dead",
        "have ⟨w, ⟨dead, _⟩⟩ := h\n  exact dead",
        "have ⟨⟨w, _⟩,\n    ⟨dead, _⟩⟩ := h\n  exact dead",
        "let ⟨_, ⟨dead, _⟩⟩ := h\n  exact dead",
        "obtain ⟨_, dead⟩ := h\n  exact dead",
        "rcases h with ⟨⟨dead,_⟩, _⟩\n  exact dead",
        "rcases h with ⟨_,\n    ⟨dead, _⟩⟩\n  exact dead",
        "induction h with\n  | zero => trivial\n  | succ dead ih => exact dead",
        "cases h with\n  | mk dead => exact dead",
        "intro dead\n  exact dead", "exact (fun dead => dead) 1",
        "have f (dead : Nat) := dead\n  trivial", "let dead := 1\n  exact dead",
        "exact (fun ⟨⟨_, dead⟩,_⟩ => dead) h",
        "exact (fun (dead : Nat) => dead) 1",
        'exact "dead" -- dead\n  /- dead -/',
        "by_cases dead : True\n  · exact dead\n  · trivial",
    ):
        reject("unused", local_usage, pre+"private theorem sample : True := by\n  "+body)
    box = "structure Box where\n  val : Nat\ndef Box.succ (x : Box) := x.val\n"
    reject("unused", local_usage, pre+"theorem bad : True := by\n  have f\n    (dead : Nat) := dead\n  trivial")
    reject("unused", local_usage, box+"theorem bad (x : Box) : True := by\n  have f\n    (x : Nat) := x.succ\n  trivial")
    for header in ("intro\n    x", "intros\n    h\n    x", "case intro\n    x _ =>",
                   "case\n    succ x =>", "rcases h\n    with ⟨x,\n      _⟩", "rcases h with\n    x",
                   "obtain\n    ⟨_, x⟩ := h", "have\n    ⟨x, _⟩ := h", "have\n    x : Nat := 1",
                   "match h with\n  | some\n      x =>", "exact fun\n    x =>"):
        for defs, args, ref in ((pre, "", "x"), (box, " (x : Box)", "x.succ")):
            head = defs.replace("def dead", "def x")+"theorem sample"+args+" : True := by\n  "
            rhs = (" " if header.endswith("=>") else "\n  exact ")+ref
            reject("unused", local_usage, head+header+rhs)
            local_usage(head+re.sub(r"\bx\b", "other", header)+rhs)
    local_usage(box+"theorem good (x : Box) : True := by\n  have h := x.succ\n  intro\n    x\n  trivial")
    local_usage(pre+"theorem good : True := by\n  intro\n    a\n  exact dead")
    reject("unused", local_usage, box+"private theorem bad (x : Nat) : "
           "x.succ = (fun (x : Box) => Nat.succ x.val) ⟨x⟩ := rfl")
    reject("unused", local_usage, box+"private theorem bad (x : Nat) : True := by\n"
           "  have f (x : Box) := x.val\n  have a := x.succ\n  trivial")
    local_usage(box+"theorem good (x : Box) : x.succ = x.val := rfl")
    local_usage(box+"theorem good (x : Box) : True := by\n  have f (x : Nat) := x\n"
                "  have a := x.succ\n  trivial")
    local_usage(pre+"theorem good : True := by\n  have q (dead : Nat) := dead\n  exact dead")
    local_usage(pre+"theorem good (h : P (dead x)) : True := by trivial")
    local_usage(pre+"theorem good : True := by\n  have a := dead\n  have dead := 1\n  trivial")

def bit_row(n, i, j, row, lift):
    side, eq = divmod(row, 3)
    a = 1 << (n*side+i)
    b = 1 << (n*(2+side)+j)
    c = 1 << (4*n+n*i+j)
    z = [(0, 1), (c, -1)] if side and i == j else [(c, 1)]
    if not eq:
        row = [(a | b, 1)]+[(k, -s) for k, s in z]
    else:
        row = z+[(k | (a if eq == 1 else b), -s) for k, s in z]
    return [(k | ((1 << lift)//2), s) for k, s in row]

def rank_two(sources):
    for n, den, loss in [(3, 9216, Q(295, 1024)), (4, 110592, Q(7, 576))]:
        code = sources[f"Track89Dual{n}"]
        roots, lifts = (ast.literal_eval(re.search(
            rf"def {label}{n} : List \w+ := (\[.*?\])\n\n", code, re.S)[1])
            for label in ("roots", "lifts"))
        total = Counter()
        for weight, form in roots:
            check(weight > 0 and all(0 <= i <= 4*n+n*n for i, _ in form), "square")
            for (i, a), (j, b) in it.product(form, repeat=2):
                total[((1 << i)//2) | ((1 << j)//2)] += weight*a*b
        for i, j, row, lift, coeff in lifts:
            check(0 <= i < n and 0 <= j < n and 0 <= row < 6 and
                  0 <= lift <= (21 if n == 3 else 0), "lift")
            for mask, value in bit_row(n, i, j, row, lift):
                total[mask] += coeff*value
        check(total == Counter({0: -den*loss}), "dual", n)
    data = re.findall(r"(\[\[.*?\]\]) : List \(List ℤ\)", sources["Track89Simplex"], re.S)
    g, left = map(ast.literal_eval, data)
    weights = [18, 288, 864, 1, 3]+[114]*6
    for i, row in enumerate(left):
        for j, col in enumerate(zip(*g)):
            check(sum(map(math.prod, zip(row, col))) == 192*(i == j), "left inverse")
    table = {}
    for i, j in it.product(range(22), repeat=2):
        m = (1 << i)//2 | (1 << j)//2
        v = sum(a*b*w for a, b, w in zip(g[i], g[j], weights, strict=True))
        check(table.setdefault(m, v) == v, "Boolean Gram")
    check(table[0] == 18432, "normalization")
    for i, j, row in it.product(range(3), range(3), range(6)):
        check(sum(table[k]*s for k, s in bit_row(3, i, j, row, 0)) == 0, "simplex")
    print("Rank two    rank 11, 54 rows, exact losses -295/1024 and -7/576")

def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)

def calculus():
    for r in (2, 3):
        n = r+1
        size = 2*n*r
        ranks = []
        for d in range(r):
            index = {sum(1 << j for j in m): i
                     for i, m in enumerate(it.combinations(range(size), d+2))}
            rows = []
            for i, j in it.product(range(n), repeat=2):
                terms = [(1 << (r*i+k)) | (1 << (r*(j+n)+k)) for k in range(r)]
                for mask in it.combinations(range(size), d):
                    x = sum(1 << v for v in mask)
                    rows.append(sum(1 << index[t | x] for t in terms if not t & x))
            rank = binary_rank(rows)
            expect = n*n*math.comb(size, d)-(math.comb(n*n+1, 2) if d == 2 else 0)
            check(rank == expect, "PC", rank)
            ranks.append(rank)
        print(f"Binary PC   n={n}, r={r}, top ranks {ranks}, degree {r+2}")

def inverse_pd(matrix):
    n = len(matrix)
    rows = [[Q(v) for v in row]+[Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i, pivot in enumerate(rows):
        scale = pivot[i]
        check(scale > 0, "pivot")
        pivot[:] = [v/scale for v in pivot]
        for j, row in enumerate(rows):
            if j != i:
                row[:] = [v-row[i]*w for v, w in zip(row, pivot)]
    return [row[n:] for row in rows]

def signing():
    rng = Random(1503)
    n, p, grid = 7, Q(41, 125), 10000
    b0, b1, split = Q(11, 10), 2*p, Q(23, 100)
    slope, margin = Q(943, 100), Q(2189, 1000)
    for b in (b0, b1):
        c, k = 4*(p+b)**2, 3*(p+b)-1-margin
        for A, B, C in [(slope, k-c/b, Q(1)), (slope*b, k*b+slope*p-c, k*p)]:
            x = (min if b == b0 else max)(-B/(2*A), split)
            check(A > 0 and A*x*x+B*x+C > 0, "quadratic")
    check((slope+Q(1, grid))/(margin-Q(1, grid)) < Q(4309, 1000), "price")
    dim = range(n)

    def sample(count):
        slots = [rng.randrange(1, n) for _ in range(count)]
        vec = [int(count == 2)]+[0]*(n-1)
        for slot in slots:
            vec[slot] += rng.choice((-1, 1))
        return vec

    def matrix(f):
        return [[f(i, j) for j in dim] for i in dim]

    def charge(M, gate):
        u, v = gate
        return sum(M[i][j]*(u[i]*u[j]+p*v[i]*v[j]) for i in dim for j in dim)

    gates = [(sample(1), sample(2)) for _ in range(math.ceil(Q(4309*n, 1000)))]
    S = matrix(lambda i, j: Q(i == j, grid)+sum(u[i]*u[j]+p*v[i]*v[j] for u, v in gates))
    signs, branches, cost = [], [], 0
    for index, gate in enumerate(gates):
        u, v = gate
        M = inverse_pd(S)
        q = charge(M, gate)
        b = b0 if q <= split else b1
        branches.append(b)
        c = 4*(p+b)**2
        a = Q(math.ceil(grid*max(c/b-1/q, c*q/(p+b*q))), grid)
        common = 1+a-3*(p+b)
        check(all(common == 1+a+(p+b)*(t*t-4*t) for t in (1, 3)), "loss")
        check(common <= slope*q-margin+Q(1, grid), "rounding")
        rest = gates[index+1:]
        trials = []
        for s in (-1, 1):
            T = matrix(lambda i, j: S[i][j]+a*u[i]*u[j]+b*v[i]*v[j]
                       -2*s*(p+b)*(u[i]*v[j]+v[i]*u[j]))
            inv = inverse_pd(T)
            trials.append((sum(charge(inv, g) for g in rest), s, T))
        potential, sign, S = min(trials)
        check(potential <= sum(charge(M, g) for g in rest), "potential")
        cost += q
        signs.append(sign)
    check(cost <= n and len(gates) == 31, "cost")
    for x in it.product([-1, 1], repeat=n-1):
        check(any(s*math.sumprod((1,)+x, u)*math.sumprod((1,)+x, v) < 0
                  for (u, v), s in zip(gates, signs)), "avoid")
    print(f"Prices      31 signed gates, branches {branches.count(b0)}/{branches.count(b1)}, 0/64 hits")

def projective():
    def mul(x, y):
        polynomial = (y if x & 1 else 0) ^ (y << 1 if x & 2 else 0)
        return polynomial ^ (7 if polynomial & 4 else 0)

    pts = [v for v in it.product(range(4), repeat=3) if next(filter(bool, v), 0) == 1]
    flags = [(i, j+21) for i, a in enumerate(pts) for j, b in enumerate(pts)
             if mul(a[0], b[0]) ^ mul(a[1], b[1]) ^ mul(a[2], b[2]) == 0]
    adj = [{x ^ y ^ v for x, y in flags if v in (x, y)} for v in range(42)]
    check(len(flags) == 105 and all(len(s) == 5 for s in adj), "plane")
    check(all(len(adj[x] & adj[y]) == 1 for x, y in it.combinations(range(21), 2)), "plane")
    count, pins = 0, set()
    for a, b, c in it.combinations(range(21), 3):
        x, y, z = (min(adj[i] & adj[j]) for i, j in ((a, b), (b, c), (c, a)))
        if x == y:
            continue
        count += 1
        cycle = {a, b, c, x, y, z}
        check(all(len(adj[v] & cycle) <= 1 for v in set(range(42))-cycle), "girth")
        if not pins:
            pins.add((a, x))
            for v in cycle-{a, x}:
                pins.add(tuple(sorted((v, min(adj[v]-cycle)))))
    check(count == 1120 and len(pins) == 5, "hexagons")
    active = sorted(set().union(*pins))
    selected = [(active.index(a), active.index(b), (a, b) in pins)
                for a, b in flags if a in active and b in active]
    check(len(active) == 10, "support")
    for colors in it.product(range(3), repeat=10):
        check(any((colors[a] != colors[b]) != t for a, b, t in selected), "loop")
    labels = [1, 2, 3]
    for i, j in it.product(labels, repeat=2):
        check((i & ((j >> 1) | ((j & 1) << 1))).bit_count() % 2 == (i != j), "dot")
    hits = 0
    for w in range(3):
        for support in it.combinations(range(210), w):
            left, right = [sum(1 << (k//2) for k in support if k % 2 == b) for b in (0, 1)]
            delta = left ^ right
            rows = [set(flags[i]) for i in range(len(flags)) if delta >> i & 1]
            a, b = [sum(1 << i for i, (x, y) in enumerate(flags) if x in row and y in row)
                    for row in (rows+[set(), set()])[:2]]
            mask = b ^ right
            check(a ^ mask == left and b ^ mask == right, "replay")
            hits += 1
    print(f"Twin plane  1120 hexagons, {hits} replays, 0/59049 colorings, edges",
          sorted(flags.index(p) for p in pins))

def exact_rank(rows):
    basis = {}
    for raw in rows:
        row = list(map(Q, raw))
        for i, value in enumerate(row):
            if value:
                if i not in basis:
                    basis[i] = [v/value for v in row]
                    break
                row[:] = [v-value*w for v, w in zip(row, basis[i])]
    return len(basis)

def matched():
    for mux in (True, False):
        moments = {0: 1}
        gates = []
        for col in range(2):
            x, y, z = [1 << (3+3*col+j) for j in range(3)]
            moments[x ^ y if mux else x] = -1
            if not mux:
                moments[72] = 1
            for i in range(3):
                a, t = 1 << i, (-1)**(i == col+1)
                gates.append((a, x, y, z, t))
                moments[a ^ y ^ z] = -t if mux else t
                if mux:
                    moments[a ^ x ^ z] = t
                else:
                    for j in range(i):
                        moments[a ^ (1 << j) ^ x] = -2*t*(-1)**(j == col+1)

        def output(a, x, y, z):
            if mux:
                return z*(x if a == 1 else y)
            return y*z*(1+a+x-a*x)//2

        singles = [0]+[1 << i for i in range(9)]
        gram = [[moments.get(u ^ v, 0) for u in singles] for v in singles]
        check(exact_rank(gram) == 8, "rectangle rank")
        check(all(gram[i][i] == 1 and (not gram[i][j] or
                  all(a == gram[i][j]*b for a, b in zip(gram[i], gram[j])))
                  for i, j in it.product(range(10), repeat=2)), "rectangle PSD")
        lifted = 0
        for a, x, y, z, t in gates:
            if mux:
                rel = [{x: 1, z: -t, a ^ x: 1, a ^ z: -t},
                       {y: 1, z: -t, a ^ y: -1, a ^ z: t}, {x ^ z: 1, y ^ z: 1, 0: -t, x ^ y: -t}]
            else:
                rel = [{y: 1, z: -t, p ^ y: 1, p ^ z: -t} for p in (a, x)]
                rel.append({y ^ z: 2, 0: -t, a: -t, x: -t, a ^ x: t})
            for row, v in it.product(rel, singles):
                check(sum(c*moments.get(m ^ v, 0) for m, c in row.items()) == 0, "cubic")
                lifted += 1
            slots = (a, x, y, z)
            masks = [sum(s) for k in range(4) for s in it.combinations(slots, k)]
            fiber = [sum(s for s, u in zip(slots, bits) if u == -1)
                     for bits in it.product((1, -1), repeat=4) if output(*bits) == t]
            values = [[(-1)**((m & w).bit_count()) for m in masks] for w in fiber]
            check(len(fiber) == 8 and exact_rank([v[:11] for v in values]) == 8, "fiber")
            local = [[row.get(m ^ v, 0) for m in masks] for v in [0, *slots] for row in rel]
            check(exact_rank(local[:3]) == 3 and exact_rank(local) == 7, "ideal")
            check(not any(math.sumprod(v, r) for v in values for r in local), "relation")
        check(lifted == 180, "rectangle")
        for word in range(512):
            check(any(output(*(1-2*bool(word & k) for k in (a, x, y, z))) != t
                      for a, x, y, z, t in gates), "truth table")
    print("Matched     2 rank-eight witnesses, 360 lifts, local ranks 8/3/7, 0/1024 hits")

def hyperbola(n, r):
    # A spin is 1-2 times a conjunction of at most two independent input bits.
    probs, sources, trees, products = [], [], [], []

    def atom(p):
        probs.append(p)
        sources.append(frozenset([len(probs)-1]))
        return len(sources)-1

    u = [[atom(Q(2, 3)) for _ in range(r)] for _ in range(n)]
    v = [[atom(Q(3, 4)) for _ in range(r)] for _ in range(n)]
    for i, j in it.product(range(n), repeat=2):
        queue = []
        for a, b in zip(u[i], v[j]):
            products.append((a, b, len(sources)))
            queue.append(len(sources))
            sources.append(sources[a] | sources[b])
        while len(queue) > 3:
            c = atom(Q(1, 2))
            trees.append((queue[0], queue[1], c, 1))
            queue = [c]+queue[2:]
        trees.append((*queue, (-1)**(i == j)))

    @cache
    def moment(wires):
        if not wires:
            return 1
        return sum((-2)**len(mask)*math.prod(probs[i] for i in set().union(*(sources[w] for w in mask)))
                   for k in range(len(wires)+1) for mask in it.combinations(wires, k))

    def value(*w):
        return moment(tuple(sorted(k for k, count in Counter(w).items() if count % 2)))

    wires = range(len(sources))
    changes = {}
    for a, b, c, sign in trees:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            for w in wires:
                val = sign*value(k, w)
                if w in (i, j):
                    check(val == value(i, j, w), "repeat")
                    continue
                key = tuple(sorted((i, j, w)))
                check(changes.setdefault(key, val) == val, "consistency")
                if val:
                    check(value(i, w) == value(j, w) == value(i, j) == value(i) == value(j) == 0,
                          "Fourier support")
                    check(all(1+t*value(w)+x*y*t*val >= 0
                              for x, y, t in it.product((-1, 1), repeat=3)), "triple")
    for a, b, c in products:
        for x, y in it.combinations((a, b, c), 2):
            for z in wires:
                key = tuple(sorted((x, y, z)))
                if key in changes:
                    check(changes[key] == value(*key), "product")
    if r == 3:
        pairs = [value(products[k][2], products[r+k][2]) for k in range(3)]
        check(sum(pairs) == Q(3, 2) and 3+Q(9, 4)-5*sum(pairs) == Q(-9, 4), "opposite")
    print(f"Hyperbola   n={n}, r={r}, {len(wires)} wires, {len(changes)} prescribed triples")

def bits(x):
    while x:
        least = x & -x
        yield least.bit_length()-1
        x -= least

def combine(columns, x):
    result = 0
    for i in bits(x):
        result ^= columns[i]
    return result

def eliminate(columns, target=0):
    """Column elimination with preimages, dependencies and a particular solution."""
    pivots, dependencies = {}, []
    for j, col in enumerate(columns):
        word = 1 << j
        while col and (p := pivots.get(col.bit_length())) is not None:
            col ^= p[0]
            word ^= p[1]
        if col:
            pivots[col.bit_length()] = col, word
        else:
            dependencies.append(word)
    solution = 0
    while target:
        check(target.bit_length() in pivots, "span")
        c, t = pivots[target.bit_length()]
        solution ^= t
        target ^= c
    return [c for c, _ in pivots.values()], dependencies, solution

def recover_chart(n, r, diagonal, polar):
    d = 2*n*r
    block, width = n*n, d*d
    ids = range(d)
    mask = (1 << d)-1

    def pack(seq, size):
        return sum(x << (size*j) for j, x in enumerate(seq))

    def columns(a):
        return [(a >> (i*d)) & mask for i in ids]

    def compose(a, b):
        left = columns(a)
        return pack((combine(left, v) for v in columns(b)), d)

    def pol(u, v):
        return combine([combine(row, v) for row in polar], u)

    def commuting(space, basis, twist=False):
        rhs = [compose(b, b) if twist else b for b in basis]
        constraints = [pack((compose(a, b) ^ compose(c, a) for b, c in zip(basis, rhs)), width)
                       for a in space]
        return [combine(space, t) for t in eliminate(constraints)[1]]

    eq = [pack(row, block) << (block*d*i) for i in ids for row in polar]
    eq += [pack((polar[i][h] for i in ids), block*d) << (block*j) for j in ids for h in ids]
    pairs = eliminate(eq)[1]
    algebra = [p & ((1 << width)-1) for p in pairs]

    def partner(a):
        return combine(pairs, eliminate(algebra, a)[2]) >> width

    check(len(pairs) == binary_rank(algebra) == 2*r*r, "adjoint dimension")
    center = commuting(algebra, algebra)
    check(len(center) == 2, "center")
    identity = pack((1 << j for j in ids), d)
    side = next(c for c in center if c != identity)
    check(compose(side, side) == side and side ^ partner(side) == identity, "projection")
    e = side
    sizes = [binary_rank(columns(e))]

    def singular(space, unit, size):
        sub = [unit]
        while len(sub) <= len(space):
            bigger = commuting(space, sub)
            extra = next((a for a in bigger if binary_rank([*sub, a]) > len(sub)), None)
            check(extra is not None, "enlargement")
            sub.append(extra)
            while True:
                generated = eliminate([*sub, *(compose(x, y) for x in sub for y in sub)])[0]
                check(len(generated) <= len(space), "closure")
                if len(generated) == len(sub):
                    break
                sub = generated
            for k in (0, 1):
                for rel in eliminate([compose(x, x) ^ k*x for x in sub])[1]:
                    out = combine(sub, rel)
                    if out != unit:
                        return out
            twisted = commuting(space, sub, True)
            check(twisted, "Frobenius")
            x = twisted[0]
            if binary_rank(columns(x)) < size:
                return x
            power = unit
            for _ in sub:
                power = compose(x, power)
            if power == unit:
                return x ^ unit
            check(binary_rank([*sub, power]) > len(sub), "strict growth")
        raise Failure("corner", "dimension exceeded")

    while sizes[-1] > n:
        corner = eliminate([compose(compose(e, a), e) for a in algebra])[0]
        a = singular(corner, e, sizes[-1])
        h = combine(corner, eliminate([compose(compose(a, x), a) for x in corner], a)[2])
        e = compose(a, h)
        smaller = binary_rank(columns(e))
        check(0 < smaller < sizes[-1] and e == compose(e, e), "rank drop")
        sizes.append(smaller)
    left = eliminate(columns(e))[0]
    right = eliminate(columns(partner(e)))[0]
    basis = [pol(x, y) for x in left for y in right]
    check(len(left) == len(right) == n and binary_rank(basis) == block, "output chart")
    coeff = [[eliminate(basis, pol(x, y))[2] for y in columns(partner(side))]
             for x in columns(side)]
    check(all(combine(basis, coeff[i][i]) == diagonal[i] for i in ids), "diagonal")
    check(all(combine(basis, coeff[i][j] ^ coeff[j][i]) == polar[i][j]
              for i, j in it.product(ids, repeat=2)), "polar")
    check(binary_rank(pack(row, block) for row in polar) == d, "radical")
    rank = binary_rank(pack(((coeff[i][j] >> (a*n+b)) & 1 for b in range(n) for j in ids), 1)
                       for a in range(n) for i in ids)
    check(rank == r, "flattening")
    return combine(basis, sum(1 << (i*(n+1)) for i in range(n))), sizes

def white_box():
    rng = Random(1563)

    def permute(n):
        cols = [1 << i for i in range(n)]
        for _ in range(n*12):
            i, j = rng.sample(range(n), 2)
            cols[j] ^= cols[i]
        return cols

    for n, r in ((3, 2), (4, 3), (5, 4)):
        d = 2*n*r
        inside, outside = permute(d), permute(n*n)

        def evaluate(x):
            w = combine(inside, x)
            mask = (1 << r)-1
            output = sum(((((w >> (r*i)) & (w >> (r*(n+j))) & mask).bit_count()) & 1)
                         << (n*i+j) for i, j in it.product(range(n), repeat=2))
            return combine(outside, output)

        columns = [evaluate(1 << i) for i in range(d)]
        polar = [[evaluate((1 << i) ^ (1 << j)) ^ x ^ y for j, y in enumerate(columns)]
                 for i, x in enumerate(columns)]
        word, sizes = recover_chart(n, r, columns, polar)
        raw = eliminate(outside, word)[2]
        check(binary_rank((raw >> (i*n)) & ((1 << n)-1) for i in range(n)) == n, "decoded")
        if n == 3:
            reject("diagonal", recover_chart, n, r, [columns[0] ^ 1]+columns[1:], polar)
            check(all(evaluate(x) != word for x in range(1 << d)), "missing")
            hist = Counter(binary_rank(sum(((u & z).bit_count() & 1) << i for i, z in enumerate(row))
                                       for row in polar) for u in range(1, 1 << (n*n)))
            check(hist == {4: 49, 8: 294, 12: 168}, "polar ranks")
        print(f"Recovery    n={n}, r={r}, corner ranks {sizes}, word {word:#x}, decoded rank {n}")
    for x in range(256):
        gates = [((x & m).bit_count() & 1) ^ int((x & 192) == 192) for m in (7, 25, 42, 52)]
        check(sum(gates) % 2 == 0, "P5")

def row_radius():
    for n, r, w in ((4, 1, 1), (4, 1, 2), (5, 1, 2), (6, 2, 2), (7, 2, 2)):
        blocks = [((1 << w)-1) << (i*w) for i in range(r+1)]
        radius = n
        for rows in it.combinations(range(1, 1 << n), r):
            span = [combine(rows, mask) for mask in range(1 << r)]
            dist = max(min((a ^ b).bit_count() for b in span) for a in blocks)
            radius = min(radius, dist)
        check(radius == w, "radius")
    print("Row errors  radii 1 and 2 for (4,1) at widths 1 and 2, radius 2 for (5,1), (6,2), (7,2)")

def verify_docs(items):
    public = [d.full for d in items if d.kind in PROOFS and "private" not in d.mods and d.file != TOP]
    for name in ("BRIEF.md", "PROOF_DRAFT.md"):
        raw = (HERE/name).read_text()
        sigs = re.findall(r"(?m)^@?(RhoFloor\.Track89\.[\w']+)\s*:", raw)
        check(sigs == public, "signatures", name)
        sections = re.findall(r"(?ms)^\x60{3}text\n(.*?)^\x60{3}$", raw)
        check(digest("".join(sections).encode()) ==
              "05978a0665c66f66b0bfc24ffe8cf2bf1b62da05cf3c9628eec398ce819c423f",
              "signatures", name+" printed type drift")
        check("⋯" not in raw and "…" not in raw, "truncated", name)
    for path in HERE.rglob("*"):
        if path.is_file() and path.suffix in {".md", ".py", ".lean"}:
            raw = path.read_bytes()
            check(len(raw.splitlines()) < 1500, "length", path.name)
            check(URI.encode() not in raw.lower(), "uri", path.name)

def main():
    check(sys.version_info >= (3, 14), "python version")
    frozen({name: (BLUE/name).read_bytes() for name in FROZEN})
    sources = {p.stem: p.read_bytes().decode() for p in FRONT.glob(TOP+"*.lean")}
    audit = (HERE/"Audit.lean").read_bytes().decode()
    items = inspect_sources(sources, audit)
    sealed(sources, audit)
    count = python_inventory(Path(__file__).read_text())
    positive = python_controls()
    controls(sources, audit)
    verify_docs(items)
    proofs = sum(d.kind in PROOFS and "private" not in d.mods and d.file != TOP for d in items)
    defs = sum(d.kind in DEFS for d in items)
    print(f"Source      {len(sources)} modules, {proofs} leaves, {defs} definitions, {count} Python functions")
    print("SHA-256     frozen 3/3, source", LEAN_HASH)
    print("SHA-256     audit", AUDIT_HASH)
    rank_two(sources)
    hyperbola(4, 3)
    hyperbola(3, 4)
    calculus()
    white_box()
    row_radius()
    signing()
    projective()
    matched()
    print(f"Controls    {positive} positive Python scopes, {REJECT.total()} expected rejections")
    print("Rejections ", ", ".join(f"{k}={v}" for k, v in sorted(REJECT.items())))
    print("PASS Track 89 independent verification")

if __name__ == "__main__":
    main()
