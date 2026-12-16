#!/usr/bin/env python3
"""Track 95 source inventory, mutation tests and independent finite replays."""
import ast
import dis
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
BLUE = ROOT / "sketches/blueprints/seam_17b_williams_6n_codesign"
FROZEN = {
    "SEAM_REPORT.md": "6b794b2c1cf45560f96bbb6ba95c3821bce2d998203138d96748e82cd5b1d109",
    "probe_seam17b.py": "84aea176715f330db4af1862a920cca30a96d427bf54c4ffd5b6af11bc7e5388",
}
DENY = ("sor"+"ry", "ad"+"mit", "ax"+"iom", "native_"+"decide", "un"+"safe",
        "implemented"+"_by", "ex"+"tern", "max"+"heartbeats", "maxrec"+"depth", "lin"+"ter.")
URI = "file" + "://"
CAP = "track95_master_capstone"
NS = "RhoFloor.Track95"
MOD = "RhoFloor.Frontier."
TOP = "Track95"
PINS = {
    "Track95.lean": "168235d26c22a457cf1a9204300a008326cc91cb4da10d514e943cf10c1a0dad",
    "Track95Addition.lean": "c0f4100f9f49ca9eca9a2017a38a240061ac0397f860704fa2dfeb20ba2f0db1",
    "Track95Boundary.lean": "e190559084d608bde5e5c8ba64e193ef1aef6e88002e38874d08536b06885aef",
    "Track95Bucket.lean": "51e812b377670d461dc06777c4841c5eb700de8f8b5490156c31c87cff458bf1",
    "Track95Capacity.lean": "f0ff9deeec995bb4edd5cc735044ecb3b79bc40de0c6ef7b789726f43e1f7cbe",
    "Track95Choice.lean": "e6627f543d995e00a0b1d2600b2d6177a29fe9d69ccfa7f0c32b0514c461d7f5",
    "Track95Circuit.lean": "992aa61a0efb6f87bf844e7b3491b8b22eb5eb087b259050a2c4c9443da651d1",
    "Track95Coefficient.lean": "36b750b5af478d96880317d285f9dc71f3ad16087ee0c8b08d1cb45b46ec584a",
    "Track95Compiler.lean": "a8a0eb2da08769549b82b0a4d99ad1910ed7aabca07f169fb3ffc352f21aa396",
    "Track95Counts.lean": "359e4f2ba5be91f3a795e416285954f845b0f496a4233a4f5357d86b97fbba5e",
    "Track95Cover.lean": "1f315a69fc68d58c956f51a79fe94f4e9e38e539b99547a12fe1221980cdf9aa",
    "Track95Distance.lean": "33100627f962ac3a45c035055278fe105e2a28ff461f08fe1f9c77cd8597d713",
    "Track95Embedding.lean": "3743908cee1c0d02e25f1027e0e4262226ef29d506922df0c006f39d56e942aa",
    "Track95Exponents.lean": "b1220533f81d8878e490c57b768a433d5b1db8fe4dceb59a0c5d66aa61941871",
    "Track95Heap.lean": "e81e2e4a186a6d3ae7c64a8ccf2e80157cda05f81e40665fa5a4d52c52cf4de1",
    "Track95Influence.lean": "9d1396f84b94890e95d51de95397ccf0cc461a3a47331154f7c9cef983e2556b",
    "Track95Moments.lean": "9b265f472fd5147f31ab55ae1b3168c9cd8f35eb8ee10d90387d4e2171d125ed",
    "Track95Penalty.lean": "1c370f8bfdfc55d699f9b93513b44125a44a80bdfb0ed9ab20ab7b08c96ee179",
    "Track95Phase.lean": "039938411c306f13187b87ba1b49bf792a47e747242dadba3cd141f6d322a8a2",
    "Track95Pivots.lean": "b37fa780b755644ee3fdecbd2e4b2f680f2afc44b608bd5d42f4efa2fa9b0583",
    "Track95Route.lean": "dc92642557580ecc252943117771c52b53aee3a3f2acb0332a6e10d202e25cd5",
    "Track95Slices.lean": "8746a1071a0f24ef76e8f1ca3cb85379f7f201d4e5d6a13178f40ed8cda5b3f8",
    "Track95Solver.lean": "0f7d0b774d7978198c811491eb721fec5fc86312b1c5f6137eba5c5445947b6f",
    "Track95Threshold.lean": "06dda53c1cd320ab9aca6d0c0892f24ab53ab7e136b87c419b28ef105936246b",
    "Track95Translate.lean": "cccd1605dfcd2ee7979ef1bd203b8de48ff3f6ce3051c4cec6c2ccf5dd040d21",
    "Track95Vector.lean": "8f9a4825c3a75e93ce564ef5d8d3943583c90553bcba12e2d6be39b2897a368e",
    "Track95Walk.lean": "c0624a9268ded98f7dec8ea75a751613f06321ea3a60ce985a061eb369d155ae",
    "Audit.lean": "a292ddb0e0acc224d1edc3b4fe1b12f6fde5a83aee10ecdef62de58ba6d5aae2",
    "BRIEF.md": "abd1e9cddc6760dd652ea23ccf96c7788b3885aadac6877b16048bed67ae44a3",
    "PROOF_DRAFT.md": "85bc84a553918ade3ac2dcb139ee01c6fd496e15ed6c3003a0d4ed2e9aebeaa4",
}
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
    rf"(?P<kind>theorem|lemma|def|abbrev|opaque|inductive|structure)\s+(?P<id>{NAME})")
COMMAND = re.compile(r"\b(?:theorem|lemma|def|abbrev|opaque|inductive|structure)\b")
SCOPE = re.compile(rf"(?m)^[ \t]*(?:(?:noncomputable|public)[ \t]+)?"
                   rf"(namespace|section|end|open|variable)\b(?:[ \t]+({NAME}))?[^\n]*")
IMPORT = re.compile(rf"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+({NAME})")
TOKEN = re.compile(rf"(?<![\w'!?])\.?{NAME}")
TYPES = {"inductive", "structure"}
PROOFS = {"theorem", "lemma"}
DEFS = {"def", "abbrev", "opaque"}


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
    check(not re.search(r"(?m)^\s*(?:macro|elab|syntax|alias|instance|class|example|run_cmd|#)\b",
                        normalized), "inventory", "unrecognized command")
    check(len(COMMAND.findall(normalized)) == len(found), "inventory", file)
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
            if bracket_depth(head[:g.start()]):
                continue
            for b in re.findall(ID, g[1]):
                record_binding(base + start + g.start(), b, None, end)
        if text[sig_stop:sig_stop+2] == ":=":
            bare = re.sub(r"[\(\{⦃\[][^()\{\}⦃⦄\[\]]*[\)\}⦄\]]", " ", head)
            for b in re.findall(ID, bare):
                record_binding(base + start, b, None, end)

    # Only file-level variables and outer declaration parameters live for the whole body.
    for m in re.finditer(rf"[\(\{{⦃\[]\s*({ID}(?:\s+{ID})*)\s*:(?!=)\s*({NAME})?", combined):
        ty = canonical(m[2]) if m[2] else None
        end = len(combined) if m.start() < decl_sig_end else subblock_end(combined, m.start())
        for b in re.findall(ID, m[1]):
            record_binding(m.start(), b, ty, end)

    scan_untyped_header(body, vlen, 0)
    for m in re.finditer(rf"\b(?:have|let)\s+(?:rec\s+)?(?!some\b){ID}\b", body):
        scan_untyped_header(body, vlen, m.end(), subblock_end(combined, vlen + m.start()))

    for m in re.finditer(rf"\b(?:let|have)\s+(?:rec\s+)?({ID})\s*:(?!=)\s*({NAME})", combined):
        end = subblock_end(combined, m.start(), strict_less=True)
        record_binding(m.start(), m[1], canonical(m[2]), end)

    # Scan complete binder headers. Indentation delimits tactics, but balanced
    # groups can span dedented lines. A branch ends sooner than a tactic local.
    for m in re.finditer(r"\b(?:fun|case|next|intros?|rintro|rcases|rename_i|obtain|have|let)\b|\|", combined):
        kind, pos = m[0], m.start()
        stop = subblock_end(combined, pos, kind in ("fun", "|", "let", "have"))
        header = combined[m.end():stop]
        if kind in ("fun", "case", "next", "|"):
            arrow = header_end(header, 0, ("=>", "↦", "|"))
            if not header.startswith(("=>", "↦"), arrow):
                continue
            rhs = m.end()+arrow+(1 if header[arrow] == "↦" else 2)
            header = header[:arrow]
            if kind == "case":
                header = re.sub(rf"^\s*\.?{NAME}", "", header)
            if kind == "|":
                bar = combined.find("|", rhs, stop)
                if bar >= 0:
                    stop = bar
            if kind == "fun" and not combined[rhs:].lstrip().startswith("?_"):
                start = len(combined)-len(combined[rhs:].lstrip())
                stop = min(stop, subblock_end(combined, start))
        else:
            if kind == "rcases":
                parts = re.split(r"\bwith\b", header, maxsplit=1)
                if len(parts) != 2:
                    continue
                header = parts[1]
                pos = stop-len(header)
            if kind in ("have", "let"):
                if re.search(r"\bif\s*$", combined[:pos]) or not re.match(r"\s*(?:[⟨(.]|some\b)", header):
                    continue
            header = header[:header_end(header, 0, (":=", "←", "<;", "<|", ";"))]
            stop = subblock_end(combined, m.start(), True)
        end_pat = m.end()+len(header)
        if kind in ("let", "|"):
            header = re.sub(rf"\.{NAME}|\b(?:some|none)\b", " ", header)
        # The typed events above carry the receiver type and take precedence.
        header = re.sub(r":[^,)}⦄\]⟩]*", " ", header)
        for b in re.findall(ID, header):
            if kind == "let":
                record_binding(pos, b, None, end_pat)
                record_binding(subblock_end(combined, end_pat), b, None, stop)
            else:
                record_binding(pos, b, None, stop)

    for m in re.finditer(r"(?:∀|∃!?)\s*(?=⟨)", combined):
        end = header_end(combined, m.end(), (",", "→"))
        for b in re.findall(ID, combined[m.end():end]):
            record_binding(m.end(), b, None, subblock_end(combined, m.start(), True))

    # Pattern matches introduce locals only on their successful branch.
    for m in re.finditer(r"\bif\s+let\s+", combined):
        start = m.end()
        stop = subblock_end(combined, m.start(), True)
        pat = combined[start:header_end(combined, start, (":=", "←"))]
        then = re.search(r"\bthen\b", combined[start:stop])
        if not then:
            continue
        scope_start = start + then.end()
        other = re.search(r"\belse\b", combined[scope_start:stop])
        scope_end = scope_start + other.start() if other else stop
        for name in re.findall(ID, re.sub(rf"\.{NAME}|\b(?:some|none)\b", " ", pat)):
            record_binding(start, name, None, start+len(pat))
            record_binding(scope_start, name, None, scope_end)
    # Quantifier headers may extend across several lines.
    for m in re.finditer(r"(?:∀|∃!?)\s*("+ID+r"(?:\s+"+ID+r")*)\s*(?=:|,|∈|→)", combined):
        for name in re.findall(ID, m[1]):
            record_binding(m.start(), name, None, subblock_end(combined, m.start(), True))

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
        rf"(?m)^[ \t]+(?!(?:let|if)\b){ID}((?:[ \t]+{ID})+)[ \t]*:=",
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


def references(items, closure, root=None):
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
    return edges


def check_defs(items, closure, root=None):
    edges = references(items, closure, root)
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
               "getUsedConstants", "isDefEq actual wanted", ".opaqueInfo", "ppExpr ci.type",
               "IO.FS.readFile", "signatures", "hash ci.type", "witness.isConstOf n",
               "dependencies env names", "sourceCompThms.size == expected.size",
               "umbrellaSourceThms == #[capstoneName]", "setExporting false",
               "unless count == "+str(len(sources)), "propext", "Classical.choice", "Quot.sound")
    clean = blank(audit)
    for marker in markers:
        check(marker in clean, "audit", marker)
    roster = clean.partition("let expected : Array Name := #[")[2].partition("]")[0]
    check(re.findall(r"\x60([\w.]+)", roster) == components, "audit", "list")
    roster = clean.partition("let definitions : Array Name := #[")[2].partition("]")[0]
    check_defs(items, closure)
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
    for marker in (".opaqueInfo", "env.checked.get.constants.map₂", "#[`main]", "ci.getUsedConstantsAsSet",
                   "for (n, ci) in locals", "if seen.contains n then reached", "else throwError",
                   "todo := todo.push dep", "(← getFileMap).source", "Parser.parseCommand", "withRef cmd",
                   "(← getRef).getTailPos?", "Parser.whitespace.run", "input.atEnd rest.pos"):
        check(marker in guard, "audit", marker)
    check_defs(declarations("Audit", audit[:len(prefix)]), {"Audit": set()}, "main")


def python_inventory(text):
    """Static, source-ordered may-reach analysis. Never execute the inspected source.

    Each binding has an owner and a set of possible values. A store replaces
    that set. Joins happen separately for normal, exceptional and loop exits.
    Attribute owners distinguish a class from every constructor call.
    """
    tree = ast.parse(text)
    compile(tree, "<inventory>", "exec")
    kinds = (ast.FunctionDef, ast.AsyncFunctionDef)
    functions = {n for n in ast.walk(tree) if isinstance(n, kinds)}
    unknown = frozenset([None])
    tables, closures, classes, instances, methods = {}, {}, {}, {}, {}
    active, used, visited, pending = set(), set(), set(), []
    todo = [symtable.symtable(text, "<inventory>", "exec")]
    while todo:
        table = todo.pop()
        todo.extend(table.get_children())
        if table.get_type() == "function":
            tables[table.get_lineno(), table.get_name()] = table

    def frame(parent, kind, owner=None, local=(), glob=(), outer=()):
        return dict(parent=parent, kind=kind, owner=owner or object(),
                    local=set(local), glob=set(glob), outer=set(outer))

    root = frame(None, "module")

    def nested(env):
        while env["kind"] == "class":
            env = env["parent"]
        return env

    def address(env, name, store=False):
        while env is not root:
            if name in env["glob"]:
                break
            if name not in env["outer"] and (store or name in env["local"]):
                if store:
                    env["local"].add(name)
                return env["owner"], name
            env, store = env["parent"], False
        return root["owner"], name

    def bind(env, state, name, values=unknown):
        if name:
            key = address(env, name, True)
            if values == unknown and env["kind"] != "class":
                state.pop(key, None)
            else:
                state[key] = values

    def reach(values):
        for v in values:
            if v in closures and v not in used:
                used.add(v)
                pending.append(v)
        return values

    def lookup(state, obj, name, special=False):
        cls = instances.get(obj, obj)
        if obj in instances and (obj, name) in state and not special:
            return reach(state[obj, name])
        values = reach(next((state[c, name] for c in (cls, *classes.get(cls, ()))
                             if (c, name) in state), unknown))
        if obj not in instances:
            return values
        result = set()
        for v in values:
            if v in closures:
                token = object()
                methods[token] = v, obj
                result.add(token)
            else:
                result.add(v)
        return frozenset(result)

    def join(states):
        states = list(states)
        if len(states) == 1:
            return states[0]
        out = states[0].copy() if states else {}
        for state in states[1:]:
            for key, values in state.items():
                if out.get(key) is not values:
                    out[key] = out.get(key, frozenset()) | values
        return out

    def replace(state, other):
        if state is not other:
            state.clear()
            state.update(other)

    def visit(fn, state, supplied=(), keywords=None):
        if fn in methods:
            fn, obj = methods[fn]
            supplied = (frozenset([obj]), *supplied)
        if fn not in closures or fn in active:
            return unknown
        active.add(fn)
        visited.add(fn)
        parent, table, receiver, defaults = closures[fn]
        env = frame(parent, "function", local=table.get_locals(), glob=table.get_globals(),
                    outer=table.get_nonlocals())
        params = fn.args.posonlyargs + fn.args.args
        if not supplied and receiver:
            supplied = (frozenset([receiver]),)
        named = dict(keywords or {})
        for i, p in enumerate(params + fn.args.kwonlyargs):
            arg = supplied[i] if i < min(len(supplied), len(params)) else named.pop(p.arg, defaults.get(p.arg, unknown))
            bind(env, state, p.arg, arg)
        if fn.args.vararg:
            bind(env, state, fn.args.vararg.arg, frozenset([supplied[len(params):]]))
        if fn.args.kwarg:
            bind(env, state, fn.args.kwarg.arg, frozenset([frozenset(named.items())]))
        if isinstance(fn, ast.Lambda):
            result = expr(fn.body, env, state)
        else:
            outcomes = block(fn.body, env, state)
            replace(state, join(outcomes.values()))
            result = state.pop((env["owner"], None), unknown)
        if not any(parent is env for parent, *_ in closures.values()):
            for name in env["local"]:
                state.pop((env["owner"], name), None)
        active.remove(fn)
        return result

    def assign(node, values, env, state):
        if isinstance(node, ast.Name):
            bind(env, state, node.id, values)
        elif isinstance(node, ast.Attribute):
            for obj in expr(node.value, env, state):
                if obj in classes or obj in instances:
                    if isinstance(node.ctx, ast.Del):
                        state.pop((obj, node.attr), None)
                    else:
                        state[obj, node.attr] = values
        elif isinstance(node, (ast.List, ast.Tuple)):
            # Evaluate the RHS once before assigning even the first component.
            width = len(node.elts)
            star = next((i for i, x in enumerate(node.elts) if isinstance(x, ast.Starred)), None)
            rows = []
            for v in values:
                if not isinstance(v, tuple):
                    continue
                if star is not None and len(v) >= width-1:
                    end = star+len(v)-width+1
                    v = (*v[:star], frozenset([v[star:end]]), *v[end:])
                if len(v) == width:
                    rows.append(v)
            for j, item in enumerate(node.elts):
                assign(item, frozenset().union(*(r[j] for r in rows)) or unknown, env, state)
        elif isinstance(node, ast.Starred):
            assign(node.value, values, env, state)
        else:
            for child in ast.iter_child_nodes(node):
                expr(child, env, state)

    def constant(n):
        # Ask the compiler whether arithmetic folded. Never run source or assume division is safe.
        if isinstance(n, ast.Constant):
            return n.value
        if isinstance(n, (ast.UnaryOp, ast.BinOp)) and all(
                isinstance(x, (ast.Constant, ast.UnaryOp, ast.BinOp)) for x in ast.walk(n) if isinstance(x, ast.expr)):
            ops = list(dis.get_instructions(compile(ast.Expression(n), "<constant>", "eval")))
            if len(ops) == 3 and ops[1].opname in ("LOAD_CONST", "LOAD_SMALL_INT"):
                return ops[1].argval
            if len(ops) == 2 and ops[1].opname == "RETURN_CONST":
                return ops[1].argval
        return None

    def truth(n):
        value = constant(n)
        if isinstance(n, ast.Constant) or value is not None:
            return bool(value)
        if isinstance(n, ast.NamedExpr):
            return truth(n.value)
        if isinstance(n, (ast.Tuple, ast.List, ast.Set)):
            return bool(n.elts)
        if isinstance(n, ast.Dict):
            return bool(n.keys)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "range":
            if len(n.args) == 1 and isinstance(n.args[0], ast.Constant) and isinstance(n.args[0].value, int):
                return n.args[0].value > 0
        return None

    def generics(node, env, state):
        if getattr(node, "type_params", ()):
            env = frame(env, "type", local=[p.name for p in node.type_params])
            for param in node.type_params:
                expr(param, env, state)
        return env

    def positional(nodes, env, state):
        result = []
        for x in nodes:
            if isinstance(x, ast.Starred):
                rows = [v for v in expr(x.value, env, state) if isinstance(v, tuple)] or [(unknown,)]
                result.extend(frozenset().union(*col) for col in it.zip_longest(*rows, fillvalue=unknown))
            else:
                result.append(expr(x, env, state))
        return tuple(result)

    def mapping(items, env, state):
        result = {}
        for key, node in items:
            if key is None:
                for v in expr(node, env, state):
                    if isinstance(v, frozenset):
                        result.update(v)
            else:
                if isinstance(key, ast.expr):
                    expr(key, env, state)
                    key = constant(key)
                result[key] = expr(node, env, state)
        return result

    def expr(n, env, state):
        if n is None:
            return unknown
        if isinstance(n, ast.Name):
            return reach(state.get(address(env, n.id), unknown))
        if isinstance(n, ast.Attribute):
            return frozenset().union(*(lookup(state, obj, n.attr) for obj in expr(n.value, env, state)))
        if isinstance(n, (ast.Tuple, ast.List)):
            return frozenset([positional(n.elts, env, state)])
        if isinstance(n, ast.Dict):
            return frozenset([frozenset(mapping(zip(n.keys, n.values), env, state).items())])
        if isinstance(n, ast.Subscript):
            values = expr(n.value, env, state)
            expr(n.slice, env, state)
            k, result = constant(n.slice), set()
            for v in values:
                if isinstance(v, tuple) and isinstance(k, int) and -len(v) <= k < len(v):
                    result.update(v[k])
                if isinstance(v, frozenset):
                    result.update(dict(v).get(k, ()))
            return frozenset(result) or unknown
        if isinstance(n, ast.Await):
            return expr(n.value, env, state)
        if isinstance(n, ast.Call):
            callees = expr(n.func, env, state)
            args = positional(n.args, env, state)
            kw = mapping(((k.arg, k.value) for k in n.keywords), env, state)
            returns = set()
            for f in callees:
                if f in classes:
                    obj = object()
                    instances[obj] = f
                    for init in lookup(state, obj, "__init__", True):
                        visit(init, state, args, kw)
                    returns.add(obj)
                elif f in instances:
                    for call in lookup(state, f, "__call__", True):
                        returns.update(visit(call, state, args, kw))
                else:
                    returns.update(visit(f, state, args, kw))
            return frozenset(returns) or unknown
        if isinstance(n, ast.NamedExpr):
            rhs = expr(n.value, env, state)
            while env["kind"] == "comp":
                env = env["parent"]
            assign(n.target, rhs, env, state)
            return rhs
        if isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            inner = frame(nested(env), "comp")
            exits = []
            for j, gen in enumerate(n.generators):
                expr(gen.iter, env if j == 0 else inner, state)
                if isinstance(n, ast.GeneratorExp) or truth(gen.iter) is not True:
                    exits.append(state.copy())
                if truth(gen.iter) is False:
                    replace(state, join(exits))
                    return unknown
                assign(gen.target, unknown, inner, state)
                facts = {truth(x) for x in getattr(gen.iter, "elts", ())}
                for cond in gen.ifs:
                    expr(cond, inner, state)
                    test = truth(cond)
                    if (isinstance(cond, ast.Name) and isinstance(gen.target, ast.Name)
                            and cond.id == gen.target.id and len(facts) == 1):
                        test = next(iter(facts))
                    if test is not True:
                        exits.append(state.copy())
                    if test is False:
                        replace(state, join(exits))
                        return unknown
            if isinstance(n, ast.DictComp):
                expr(n.key, inner, state)
                expr(n.value, inner, state)
            else:
                expr(n.elt, inner, state)
            replace(state, join(exits + [state]))
            return unknown
        if isinstance(n, kinds + (ast.Lambda,)):
            named = isinstance(n, kinds)
            decorators = [expr(d, env, state) for d in n.decorator_list] if named else []
            args = n.args
            pos = args.posonlyargs + args.args
            defaults = {p.arg: expr(d, env, state) for p, d in
                        zip(pos[len(pos)-len(args.defaults):]+args.kwonlyargs, args.defaults+args.kw_defaults)}
            params = generics(n, env, state)
            for p in [*args.posonlyargs, *args.args, args.vararg, *args.kwonlyargs, args.kwarg]:
                if p:
                    expr(p.annotation, params, state)
            if named:
                expr(n.returns, params, state)
            table = tables[n.lineno, n.name if named else "lambda"]
            receiver = env["owner"] if env["kind"] == "class" else None
            closures[n] = nested(params), table, receiver, defaults
            if not named:
                return reach(frozenset([n]))
            value = frozenset([n])
            for group in reversed(decorators):
                value = frozenset().union(*(visit(d, state, (value,)) if d in closures else value for d in group))
            bind(env, state, n.name, value)
            if any(isinstance(d, ast.Name) and d.id == "property" for d in n.decorator_list):
                reach([n])
            return unknown
        if isinstance(n, ast.IfExp):
            expr(n.test, env, state)
            if truth(n.test) is not None:
                return expr(n.body if truth(n.test) else n.orelse, env, state)
            yes = state.copy()
            a, b = expr(n.body, env, yes), expr(n.orelse, env, state)
            replace(state, join([yes, state]))
            return a | b
        if isinstance(n, ast.BoolOp):
            exits = []
            for x in n.values:
                expr(x, env, state)
                if truth(x) is None:
                    exits.append(state.copy())
                elif truth(x) == isinstance(n.op, ast.Or):
                    break
            replace(state, join(exits+[state]))
            return unknown
        for child in ast.iter_child_nodes(n):
            expr(child, env, state)
        return unknown

    def merge(*flows):
        keys = set().union(*(flow.keys() for flow in flows))
        return {key: join(f[key] for f in flows if key in f) for key in keys}

    def pattern(pat, env, state):
        if isinstance(pat, (ast.MatchAs, ast.MatchStar, ast.MatchMapping)):
            bind(env, state, pat.rest if isinstance(pat, ast.MatchMapping) else pat.name)
        for child in ast.iter_child_nodes(pat):
            if isinstance(child, ast.pattern):
                pattern(child, env, state)
            else:
                expr(child, env, state)

    def irrefutable(pat):
        if isinstance(pat, ast.MatchOr):
            return any(irrefutable(p) for p in pat.patterns)
        return isinstance(pat, ast.MatchAs) and (pat.pattern is None or irrefutable(pat.pattern))

    def block(stmts, env, state, catch=False):
        flow = {"ok": state}
        for n in stmts:
            if "ok" not in flow:
                break
            now = flow.pop("ok")
            # Keep stores in a non-throwing prefix when routing to a handler.
            if catch and not isinstance(n, (ast.Raise, ast.Return, ast.Break, ast.Continue)):
                if any(isinstance(x, (ast.Call, ast.Subscript, ast.Await)) or
                       isinstance(x, ast.BinOp) and constant(x) is None for x in ast.walk(n)):
                    flow = merge(flow, {"raise": now.copy()})
            flow = merge(flow, stmt(n, env, now))
        return flow

    def stmt(n, env, state):
        if isinstance(n, ast.If):
            expr(n.test, env, state)
            return merge(*(block(branch, env, state.copy()) for branch, take in
                           [(n.body, True), (n.orelse, False)] if truth(n.test) is not (not take)))
        if isinstance(n, ast.Match):
            expr(n.subject, env, state)
            done = {}
            for case in n.cases:
                matched = state.copy()
                pattern(case.pattern, env, matched)
                expr(case.guard, env, matched)
                if truth(case.guard) is not False:
                    done = merge(done, block(case.body, env, matched.copy()))
                if irrefutable(case.pattern):
                    if case.guard is None or truth(case.guard) is True:
                        return done
                    state = matched  # Bindings survive even a failed guard.
                else:
                    state = join([state, matched])
            return merge(done, {"ok": state})
        if isinstance(n, (ast.Try, ast.TryStar)):
            flow = block(n.body, env, state, bool(n.handlers))
            if "ok" in flow:
                flow = merge(flow, block(n.orelse, env, flow.pop("ok")))
            if "raise" in flow and n.handlers:
                err = flow.pop("raise")
                for handler in n.handlers:
                    caught = err.copy()
                    expr(handler.type, env, caught)
                    bind(env, caught, handler.name)
                    out = block(handler.body, env, caught)
                    for values in out.values():
                        bind(env, values, handler.name)
                    flow = merge(flow, out)
            if not n.finalbody:
                return flow
            done = {}
            for key, values in flow.items():
                exit_flow = block(n.finalbody, env, values)
                if "ok" in exit_flow:
                    done = merge(done, {key: exit_flow.pop("ok")})
                done = merge(done, exit_flow)
            return done
        if isinstance(n, (ast.For, ast.AsyncFor, ast.While)):
            test = n.test if isinstance(n, ast.While) else n.iter
            expr(test, env, state)
            skip = {} if truth(test) is True else {"ok": state.copy()}
            if not isinstance(n, ast.While):
                assign(n.target, unknown, env, state)
            run = block(n.body, env, state) if truth(test) is not False else {}
            if "continue" in run:
                run = merge(run, {"ok": run.pop("continue")})
            if isinstance(n, ast.While) and truth(test) is True:
                run.pop("ok", None)
            run = merge(run, skip)
            if "ok" in run:
                run = merge(run, block(n.orelse, env, run.pop("ok")))
            if "break" in run:
                run = merge(run, {"ok": run.pop("break")})
            return run
        if isinstance(n, (ast.With, ast.AsyncWith)):
            for item in n.items:
                expr(item.context_expr, env, state)
                if item.optional_vars:
                    assign(item.optional_vars, unknown, env, state)
            return block(n.body, env, state)
        if isinstance(n, ast.Return):
            state[env["owner"], None] = expr(n.value, env, state)
            return {"return": state}
        if isinstance(n, (ast.Raise, ast.Break, ast.Continue)):
            expr(n, env, state)
            return {type(n).__name__.lower(): state}
        if isinstance(n, ast.ClassDef):
            params = generics(n, env, state)
            for d in n.decorator_list:
                expr(d, params, state)
            bases = [v for b in n.bases for v in expr(b, params, state) if v in classes]
            classes[n] = tuple(dict.fromkeys(c for b in bases for c in (b, *classes[b])))
            for k in n.keywords:
                expr(k.value, params, state)
            replace(state, join(block(n.body, frame(params, "class", n), state).values()))
            bind(env, state, n.name, frozenset([n]))
        elif isinstance(n, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Delete)):
            if isinstance(n, ast.AugAssign):
                expr(n.target, env, state)
            if isinstance(n, ast.AnnAssign):
                expr(n.annotation, env, state)
            rhs = expr(getattr(n, "value", None), env, state)
            if not isinstance(n, ast.AnnAssign) or n.value is not None:
                for target in n.targets if hasattr(n, "targets") else [n.target]:
                    assign(target, rhs, env, state)
        elif isinstance(n, (ast.Global, ast.Nonlocal)):
            env["glob" if isinstance(n, ast.Global) else "outer"].update(n.names)
        elif isinstance(n, (ast.Import, ast.ImportFrom)):
            for item in n.names:
                bind(env, state, item.asname or item.name.split(".")[0])
        elif isinstance(n, getattr(ast, "TypeAlias", ())):
            expr(n.value, generics(n, env, state), state)
            assign(n.name, unknown, env, state)
        else:
            expr(n, env, state)
        return {"ok": state}

    state = join(block(tree.body, root, {}).values())
    for f in pending:
        if f not in visited:
            visit(f, state.copy())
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
                 "match 0:\n case dead: pass", "try: raise E\nexcept E as dead: pass",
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


def flow_controls():
    dead = "def lost(): return 0\n"
    method = "class C:\n def lost(self): return 0\n"
    live = "class C:\n def live(self): return 0\n"
    for src in (
        "[x for x in [1] if x if (lost:=0)]", "[x for x in [1] if True if (lost:=0)]",
        "try:\n lost = 1 + 1\n raise ValueError()\nexcept ValueError: pass",
        "[lost := 1 for i in (0,)]", "[i for i in [1] if (lost := 0)]",
        "{i: (lost := 1) for i in range(1)}",
        "match 1:\n case lost if False: pass\n case _: pass",
        "match 1:\n case _ if (lost := False): pass",
        "for x in [1]:\n try: break\n finally: lost = 3",
        "for x in [1]:\n try: continue\n finally: lost = 3",
        "def f():\n global lost\n try: return 0\n finally: lost = 1\nf()",
        "try:\n lost = 1\n raise ValueError\nexcept ValueError: pass",
        "if cond: lost = 1\nelse: lost = 2",
        "def reset():\n global lost\n lost=0\nreset()",
        "def reset():\n global lost\n lost=0\nreset()\na=reset\na()",
    ):
        reject("python", python_inventory, dead+src+"\n_ = lost\n")
    for src in ("1 if True else lost()", "lost() if False else 1", "False and lost()", "True or lost()",
                "try:\n lost=1+1\n raise E\nexcept E: lost()", "if False: lost()", "while False: lost()",
                "def f():\n return\n lost()\nf()", "raise E\nlost()",
                "for x in [1]:\n break\n lost()", "for x in [1]:\n continue\n lost()", "while True: continue\nlost()",
                "def f():\n try: pass\n finally: raise E\n lost()\nf()", "try: raise E\nfinally: pass\nlost()"):
        reject("python", python_inventory, dead+src)
    for pat in ("D,*_ = (C,)", "*_,D = (C,)", "(D,*_),*t = ((C,),)", "*t,[*_,D] = ((C,),)"):
        reject("python", python_inventory, method+pat+"\nD.lost=0; C.lost")
        alias = pat.replace("C", "reset")
        reject("python", python_inventory, dead+"def reset():\n global lost\n lost=0\n"+alias+"\nD(); lost")
        reject("python", python_inventory, "def f():\n def lost(): pass\n def reset():\n  nonlocal lost\n  lost=0\n "
               +alias+"\n D(); return lost\nf()")
    for src in ("C()", "class B(C):\n def lost(self): pass\nB().lost()", "def f(x=C()): pass\nf()",
                "def f(x=C()): x.lost()\nf(object())", "def f(*xs): xs[0].lost()\nf(object(),C())"):
        reject("python", python_inventory, method+src)
    for src in ("obj=C(); C.lost=1; obj.lost()", "C.lost=1; C().lost()",
                "obj=C(); obj.lost=1; obj.lost()", "D,=(C,); D.lost=0; C.lost",
                "[[D]]=[[C]]; D.lost=0; C.lost",
                "D=C; E=0; E,D=D,E; E.lost=0; C.lost",
                "def hide(): C.lost=0\nh=hide; h(); C.lost",
                "try:\n D,=(C,)\n D.lost=0\n raise E\nexcept E: C.lost",
                "if cond: C.lost=1\nelse: del C.lost\nC().lost()"):
        reject("python", python_inventory, method+src)
    for src in ("def f(x=C()): x.live()\nf()", "def f(x): x.live()\nf(C())", "def f(x): x.live()\nf(x=C())",
                "def f(x): x.live()\nf(*(C(),))", "def f(*args): args[0].live()\nf(C())",
                "def f(x): x.live()\nf(**{'x': C()})", "def f(**kw): kw['x'].live()\nf(x=C())",
                "class B(C): pass\nB().live()", "def g(): return C()\ng().live()",
                "async def g(): return C()\nasync def f(): (await g()).live()\nf()",
                "def dec(f): f()\n@dec\ndef f(): C().live()",
                "C().live()", "obj=C(); obj.live()", "obj=C(); obj.live=1; _=C.live",
                "obj=C(); obj.live=1; C().live()", "obj=C(); g=obj.live; C.live=1; g()",
                " def __init__(self): self.live()\nC()",
                " def __call__(self): self.live()\nx=C(); x()",
                " def outer(self): self.live()\nC().outer()"):
        python_inventory(live+src)
    for src in ("[i for i in [0] if i if (lost:=0)]", "try:\n lost=1/0\nexcept ZeroDivisionError: pass",
                "[lost := 0 for i in []]", "[lost := 0 for i in items]",
                "[lost := 0 for i in [1] if False]", "if cond: lost = 1",
                "def reset():\n global lost\n lost=0\na=reset",
                "match 0:\n case 1: lost = 3", "try: pass\nexcept Exception: lost=0"):
        python_inventory(dead+src+"\nlost()")
    for reset in ("r()", "reset()"):
        reject("python", python_inventory,
               "def outer():\n def lost(): pass\n def reset():\n  nonlocal lost\n  lost=1\n r=reset\n "
               +reset+"\n return lost\nouter()")
    reject("python", python_inventory, dead+"def f():\n try: return 1\n finally: pass\n lost()\nf()")


def lean_controls(sources, audit):
    def scan(text):
        check_defs(declarations("A", text), {"A": set()})

    for kind in ("abbrev", "def", "opaque"):
        base = kind+" «ghost» : Nat := 7\n"
        for body in ("theorem t : True := by trivial", "theorem t (ghost : Nat) : ghost = ghost := rfl",
                     "theorem t : ∀\n    ghost : Nat, ghost = ghost := by intro; rfl",
                     "theorem t : ∃!\n    ghost : Nat, ghost = 7 := by simp",
                     "theorem t : ((fun ghost ↦ ghost) 1) = 1 := rfl",
                     "theorem t : ((fun\n    ghost => ghost) 1) = 1 := rfl",
                     "theorem t : True := by\n  let x := \"ghost\"\n  trivial",
                     "theorem t : True := by\n  let x := '\\n'\n  trivial",
                     "theorem t : True := by /- /- ghost -/ ghost -/ trivial"):
            reject("unused", scan, base+body)
        for term in ("if let .some ghost := some 1\n then ghost\n else 0",
                     "match some 1 with\n | .some ghost =>\n   ghost\n | none => 0",
                     "let .some ghost := some 1 | 0\n ghost", "let ⟨ghost, x⟩ := (1,2)\n ghost",
                     "(fun\n ghost\n ↦ ghost) 1", "(fun ghost ↦\n ghost) 1"):
            reject("unused", scan, base+"theorem t : (\n "+term+") = 1 := rfl")
        scan(base+"theorem t : (if let .some ghost := some 1\n then ghost\n else ghost) = 1 := rfl")
        scan(base+"theorem t : 7 = 7 := by\n  let f := fun ghost ↦ ghost\n  exact Eq.refl ghost")
        scan(base+"theorem t : (let some ghost := some 1 | ghost\n ghost) = 1 := rfl")
        scan(base+"theorem t : «ghost» = 7 := rfl")
        reject("unused", inspect_audit, audit.replace("def main", base+"def main"))
    owner = "structure S where\n  x : Nat\ndef S.f (s : S) := s.x\n"
    scan(owner+"theorem t (s : S) : s.f = s.x := rfl")
    reject("unused", scan, owner+"theorem t (s : S) : True := by\n"
           "  if let some s := option then\n    exact s.f\n  else trivial")
    for term in ("if let .some s := some 1\n then s.f\n else 0", "(fun s ↦\n s.f) 1",
                 "match some 1 with\n | .some s =>\n   s.f\n | none => 0", "let s := 1\n s.f"):
        reject("unused", scan, owner+"theorem t (s : S) : (\n "+term+") = 1 := rfl")
    for ending in ("#check main", "def hidden := 42", "'a'", '"trailing"'):
        reject("audit", inspect_audit, audit+ending)
    for token in DENY:
        reject("token", hygiene, "control", "/- "+token.upper()+" -/")
    reject("uri", hygiene, "control", URI)
    reject("length", hygiene, "control", "\n"*1500)
    for edit in ("theorem «extra» : True := by trivial", "public lemma extra : True := by trivial"):
        broken = dict(sources)
        file = TOP+"Heap"
        broken[file] = broken[file].replace("end "+NS, edit+"\nend "+NS)
        reject("coverage", inspect_sources, broken, audit)
    reject("coverage", inspect_sources, {**sources, TOP: sources[TOP].replace("@ripple_chain", "@ripple_eval")}, audit)
    reject("audit", inspect_sources, sources, audit.replace("isDefEq actual wanted", "pure true"))
    reject("audit", inspect_sources, sources, audit.replace(".opaqueInfo", ".defnInfo"))


def sealed(files):
    actual = {name: digest(data) for name, data in files.items()}
    check(actual == PINS, "pin", sorted(name for name in set(PINS) | set(actual)
                                        if actual.get(name) != PINS.get(name)))


def check_pins(data, files):
    frozen(data)
    sealed(files)
    for name in data:
        reject("frozen", frozen, {**data, name: data[name]+b" "})
    for name in files:
        reject("pin", sealed, {**files, name: files[name]+b" "})


def score_replay():
    count = 0
    for u, v, w, z in it.product(range(2), repeat=4):
        e = u*v-2*(u+v)*z+3*z+z*w
        check(e >= u*v*w and (z != u*v or e == u*v*w), "clause")
        check(2*e == -u-v+w+3*z-(u^v)+2*(u^z)+2*(v^z)-(z^w), "signed")
    for m, a, b, c, d in it.product(range(2), repeat=5):
        x, y, p, q = a^b, c^d, a^c, b^d
        total = 2*(p+q)
        for signs in ((1,m,1,0), (0,0,0,0)):
            u, v, w, z = (x^t for t in signs)
            total += -u-v+w+3*z
            for i, j, k in ((0,1,-1), (0,3,2), (1,3,2), (3,2,-1)):
                total += k*(signs[i]^signs[j]^p)+abs(k)*(p+2*q)
        bad = ((1^y)&(m^y)&(1^y)) | y
        check(total == 2*(m+(2+m)*x+(9-3*m)*p+13*q) >= 2*bad >= 2*m, "model")
        if not (a or b or c or d):
            check(total == 2*bad == 2*m, "zero word")
    print("PASS both signed decoders on all 16 words, including zero")
    for values in it.product(range(4), repeat=5):
        for sign, price, pos in it.product(range(2), (-2, -1, 1, 2), range(4)):
            total = 0
            for j, (x, y) in enumerate(it.pairwise(values)):
                a, b = (price, sign) if j == pos else (abs(price), 0)
                total += a*(b ^ ((x^y)&1))+abs(a)*((x^y)>>1)
            delta = values[0]^values[-1]
            check(total >= price*(sign ^ (delta&1) ^ (delta>>1)), "walk")
            count += 1
    print(f"PASS 16 penalty rows and {count} signed two-rail walks")


def bucket_replay():
    rng = random.Random(9517)
    calls = 0
    for d, k in it.product(range(1, 11), range(4)):
        for _ in range(4):
            def table():
                return [(rng.randrange(-1, 2), rng.randrange(2**d)) for _ in range(2**k)]

            a, b = table(), table()
            direct = sum(x*y*(-1)**((i & j).bit_count()) for x, i in a for y, j in b)
            modulus = 2**(2*k+2)
            agg = 0
            for s in range(2**d):
                if s.bit_count() < 2*k+2:
                    left = sum(x for x, i in a if i & s == s)
                    right = sum(y for y, j in b if j & s == s)
                    agg += (-2)**s.bit_count()*left*right
            centered = (agg+modulus//2) % modulus-modulus//2
            check(centered == direct and abs(direct) <= 4**k, "bucket")
            calls += 1
    for k in (128, 256, 512, 1024, 2048, 4096, 8192):
        b = k//128
        bill = sum(math.comb(2*k, i) for i in range(2*b+2))
        check(bill <= 2**(17*b+7) and bill**1000 <= 2**(172*(k-b)), "binomial", k)
    print(f"PASS {calls} signed integer buckets and 7 exact binomial bills")


def masks_replay():
    def phase(mask, indices):
        return (-1)**sum((mask >> i) & 1 for i in indices)

    trials = 0
    for m, j in it.product(range(1, 7), range(1, 4)):
        pairs = math.prod(range(1, 2*j, 2))
        moment = Q(sum((m-2*x.bit_count())**(2*j) for x in range(1 << m)), 1 << m)
        check(moment <= pairs*m**j, "moment")
        for _ in range(2):
            words = [0, 1, 2**m-1, (2**m-1)//2][:3+_]
            eps = max(abs(Q(sum((-1)**((x & a).bit_count()) for x in words), len(words)))
                      for a in range(1, 2**m))
            z = Q(sum(sum(phase(x, [i]) for i in range(m))**(2*j) for x in words), len(words))
            check(z <= pairs*m**j+eps*m**(2*j), "biased moment")
            trials += 1
    rate = Q(52, 100)*Q(426, 100)*(1+Q(3, 8)**3)+Q(5, 8)
    check(rate == Q("2.9570171875") < 3, "density")
    rows = [(128, 10, 20, 727), (192, 10, 30, 1091), (256, 10, 38, 1395),
            (129, 43, 4, 644), (192, 64, 4, 959), (255, 85, 4, 1274)]
    for n, boxes, rounds, bill in rows:
        check(3*boxes*rounds+n-1 == bill and 3*n < 3*boxes*rounds < bill <= 6*n, "LowMC")
    print(f"PASS {trials} biased moments, rate {float(rate):.10f} and 6 schedules")


def main():
    source = Path(__file__).read_text()
    files = {p.name: p.read_bytes() for p in sorted(FRONT.glob(TOP+"*.lean"))}
    files.update({name: (HERE/name).read_bytes() for name in ("Audit.lean", "BRIEF.md", "PROOF_DRAFT.md")})
    data = {name: (BLUE/name).read_bytes() for name in FROZEN}
    check(len(source.splitlines()) <= 1450, "verifier size")
    for path in HERE.iterdir():
        if path.suffix in (".py", ".lean", ".md"):
            text = path.read_text()
            check(len(text.splitlines()) < 1500 and URI not in text.casefold(), "file", path.name)
    sources = {Path(n).stem: raw.decode() for n, raw in files.items() if n.startswith(TOP)}
    audit = files["Audit.lean"].decode()
    found = inspect_sources(sources, audit)
    count = sum(d.kind in DEFS for d in found)
    print(f"PASS {len(sources)} modules, {len(found)} Lean declarations, {count} definitions")
    scope_controls()
    flow_controls()
    lean_controls(sources, audit)
    total = python_inventory(source)
    print(f"PASS {total} reachable Python functions and methods")
    score_replay()
    bucket_replay()
    masks_replay()
    check_pins(data, files)
    print(f"PASS {len(data)}/2 frozen inputs and {len(files)}/{len(PINS)} implementation pins")
    print("PASS mutation rejections", dict(sorted(REJECT.items())))


if __name__ == "__main__":
    main()
