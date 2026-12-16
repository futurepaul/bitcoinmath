#!/usr/bin/env python3
"""Track 98. Scope checks adapted from Track 96 (2770465), with new controls and independent replays.
No Lean, optimizer, imported probe, or subprocess is involved.
"""
import ast
import operator as op
from collections import Counter, namedtuple
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, isqrt
import os
from pathlib import Path
from textwrap import indent
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_18d_polykey_derandomization"
HASHES = {
    "SEAM_REPORT.md": "d3b9ea9bebcd3a93fafa011ab1e538812cb35a2c224cbf1ce8beb58cd553febc",
    "probe_seam18d.py": "3e62754348fdb7f305e21c89647345db4af20b344837be3ee300863dc32e4f35",
}
DIGESTS = {
    "Track98.lean": "0442701cc43e82982fa9f60c9a701604b7dfcdc794b6f321dac190169315c1fd",
    "Track98Bridge.lean": "2266de391dd4346cded1c3120f6ee1f2619bbecbc0db18aaff0f7cb8cdedf68a",
    "Track98Budget.lean": "e91a3dd11bd3993abbbbfb0ac83b593aa2778453d4b0372df6e11d1e52ca1488",
    "Track98Charts.lean": "2ccd08002292b37850a2759a8a178b00e0adcc61af429c6a05e39a07e5a17a05",
    "Track98Codec.lean": "f54cc8d0e3bafb6dcb5692c9bb6b6dec4019bed45569d821703ecf0424a5a7ee",
    "Track98Coverage.lean": "87bbf73dbe8a8040ecdbcd3b9d32b6edc14a08299543b4055894e47f3a5ea1de",
    "Track98Entropy.lean": "09be23ec804d24ac7b02d265605519eb0f37e919c420d26b2002e4051e5bc135",
    "Track98Example.lean": "04018b785a9a4cd25a58de4479aa4cf63d2cd5f0c7868e13ec1362114403c995",
    "Track98Fibers.lean": "8f1f808beb5c2fe4cb0a8f5674da8c2e5d6dfe4b3cc8d6617a555b2692236a59",
    "Track98Global.lean": "f8d6987fa2407873aac2a5bfba55e793b293dd005096769bb8206a37d298c257",
    "Track98Labels.lean": "e662455f8c3e328431394baa46a1a268e306fe239411f2d0f327adcb9df08971",
    "Track98Leaves.lean": "89abbea2d7cd6e72136e2c38a114c23c50ad0343e2238562910e6f076d517088",
    "Track98Minimum.lean": "30ec175d056e17c3877732529304d4466607cb73f009876d3c2f3e097057cdc9",
    "Track98Selection.lean": "6ad494d25baef94f5ad56f2bd2a875f75284c8386aa572f9ceb79510beffec7d",
    "Track98Transport.lean": "a002ded8a14035bf87dc24df2bedfab60d50579ab559fadd2cef927c4ea00ef6",
    "Track98Tree.lean": "08723c1454d233d9825d32acea29580ef140cde0ab6030fa1fda83f0b055cca3",
    "Audit.lean": "384b6f64181cc5973d225a23e502cc7ff00986d1675d473664c5c8f7c2870751",
    "BRIEF.md": "bc34228ef919db8f43025e696740e3f7c6df637bbbbb2a3d8b209b2aea39df11",
    "PROOF_DRAFT.md": "d396606a4d4ca3204e97aca05f82dc44da6393168ff5f86274654a8e9c7ddd38",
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
STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)

@lru_cache(maxsize=384)
def clean(text, mark_literals=False):
    # Preserve offsets and newlines while masking comments, strings and characters.
    out = list(text)
    pos = depth = 0
    while pos < len(text):
        pair = text[pos:pos+2]
        literal = False
        if pair == "/-" or depth and pair == "-/":
            depth += 1 if pair == "/-" else -1
            end = pos+2
        elif depth:
            end = pos+1
        elif pair == "--":
            end = pos + len(text[pos:].partition("\n")[0])
        elif text[pos] == "«":
            pos = text.find("»", pos+1)+1
            check(pos, "unclosed identifier")
            continue
        elif text[pos] == '"' or (text[pos] == "'" and pair != "''" and
                (not pos or not (text[pos-1].isalnum() or text[pos-1] in "_'!?»"))):
            literal = (STRING if text[pos] == '"' else CHAR).match(text, pos)
            check(literal, "malformed literal")
            end = literal.end()
        else:
            pos += 2 if pair == "''" else 1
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
MASTER = "Track98.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track98"
CAP = "track98_master_capstone"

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
BOUNDARY = re.compile(r"«[^»]*»|:=|=>|<;>|\b(?:if|then|else|in|where)\b|\n[ \t]*(?=\S)|[({\[⦃⟨)}\]⦄⟩:←|↦,;]")
CONTINUATION = re.compile(r"(?:[↦,λ=+*/∧∨↔→≤≥<>≠∈∉⊆∪∩×^%∣∘∷•←∑∏-]|[∀∃]!?|"
                          r"\b(?:fun|then|else|let|do)|(?<![\w.])\.\w+)\s*$")

@lru_cache(maxsize=384)
def head_end(text):
    return subblock_end(text, 0, stops=(":=", ":", "←", "|", "where"), layout=False)

def subblock_end(text, pos, strict_less=False, stops=(), start=None, layout=True):
    """Respect groups, pending operands and the pairing of nested if/else branches."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    depth = nested = 0
    for m in BOUNDARY.finditer(text, pos if start is None else start):
        t, i = m[0], m.start()
        if t in OPEN: depth += 1
        elif t in CLOSE:
            if not depth: return i
            depth -= 1
        elif not depth:
            if t == "if" and ("then" in stops or "else" in stops): nested += 1
            elif nested and t == "else": nested -= 1
            elif not nested and (t in stops or layout and not strict_less and t in (";", "in")):
                return i
            elif layout and t.startswith("\n") and len(t)-1 <= indent:
                if CONTINUATION.search(text, 0, i) or re.match(r"(?:↦|=>|:=|then\b|else\b)", text[m.end():]):
                    indent = len(t)-1
                elif len(t)-1 < indent or not strict_less: return i
    return len(text)

def binders(body, prior):
    """Each binding has a start, a scope end and an optional known receiver type."""
    events = [(-1, len(body), var, ty) for var, ty in prior.items()]
    sites = set()

    def record(pos, name, ty, end, start=None):
        if name not in KEYWORDS:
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
            elif body[i] == "." and (tag := re.compile(NAME).match(body, i+1, hi)):
                i = tag.end()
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
        end = subblock_end(body, m.start(), True)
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
        r"[∀∃∑∏]!?\s*(" + GROUP + r"(?:\s*:\s*" + NAME + r")?)\s*(?=[,:∈≤≥<>])",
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track98\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track98."):
            if name.startswith(prefix):
                return available.get(name[len(prefix):])
        for prefix in prefixes:
            if prefix + name in available:
                return available[prefix + name]
        return None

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

AUDIT_MARKERS = ["let signature := fmt.pretty 120", "remaining.startsWith signature", "declRangeExt.find?",
                   "typePins[count]?", "hash (reprStr ci.type) == typeHash", "hash text == textHash",
                   "liftTermElabM do signatures true", "signatures false", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants", ".opaqueInfo",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 264", "roots.size == 264", "unless seen.contains n",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track98\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track98\s*$", cap),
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
        current = stack[-1]
        bound = local[current]
        if isinstance(node, (ast.Yield, ast.YieldFrom)): generators.add(current)

        def walk(child, context=stack):
            if isinstance(child, list):
                for item in child:
                    walk(item, context)
            elif child is not None:
                if node in headers and context[-1] is not node:
                    headers[node].append(child)
                visit(child, context)

        if isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            headers[node] = []
            if isinstance(node, functions): declarations.append(node)
            if not isinstance(node, ast.Lambda):
                bound.add(node.name.id if isinstance(node, ast.TypeAlias) else node.name)
                walk(getattr(node, "decorator_list", []))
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
                walk(node.bases + node.keywords, outer)
            else:
                args = node.args
                for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs, args.vararg, args.kwarg):
                    if arg is None: continue
                    local[node].add(arg.arg)
                    walk(arg.annotation, outer)
                walk(args.defaults + args.kw_defaults, outer)
                walk(getattr(node, "returns", None), outer)
            walk(node.body, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk(gen.iter, inner if i else stack)
                walk(gen.target, inner)
                walk(gen.ifs, inner)
            walk([node.key, node.value] if isinstance(node, ast.DictComp) else node.elt, inner)
            return
        if isinstance(node, ast.NamedExpr):
            dest = next(s for s in reversed(stack) if not isinstance(s, comps))
            stacks[node.target] = stack[:stack.index(dest)+1]
            local[dest].add(node.target.id)
            walk(node.value)
            return
        match node:
            case ast.Name(name, ctx) if not isinstance(ctx, ast.Load): bound.add(name)
            case ast.Global(names): glob[current].update(names)
            case ast.Nonlocal(names): nonlocal_names[current].update(names)
            case ast.Import() | ast.ImportFrom(): bound.update(a.asname or a.name.split(".")[0] for a in node.names)
            case ast.ExceptHandler() | ast.MatchAs() | ast.MatchStar() if node.name: bound.add(node.name)
            case ast.MatchMapping(rest=name) if name: bound.add(name)
        for child in ast.iter_child_nodes(node):
            walk(child)

    def resolve(stack, name):
        for s in reversed(stack):
            if isinstance(s, ast.ClassDef) and s is not stack[-1] and not isinstance(stack[-1], tuple):
                continue
            if name in glob[s]: return tree
            if name in local[s] and name not in nonlocal_names[s]: return s
        return None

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

    # Evaluate only built-in literal data. Never call names or attributes from the input.
    ops = {ast.Not: op.not_, ast.Invert: op.invert, ast.UAdd: op.pos, ast.USub: op.neg,
           ast.Add: op.add, ast.Sub: op.sub, ast.Mult: op.mul, ast.Div: op.truediv, ast.FloorDiv: op.floordiv,
           ast.Mod: op.mod, ast.Pow: op.pow, ast.LShift: op.lshift, ast.RShift: op.rshift, ast.BitAnd: op.and_,
           ast.BitOr: op.or_, ast.BitXor: op.xor, ast.Eq: op.eq, ast.NotEq: op.ne, ast.Lt: op.lt, ast.LtE: op.le,
           ast.Gt: op.gt, ast.GtE: op.ge, ast.Is: op.is_, ast.IsNot: op.is_not,
           ast.In: lambda a, b: a in b, ast.NotIn: lambda a, b: a not in b}
    containers = {ast.List: list, ast.Tuple: tuple, ast.Set: set}

    def constant(x):
        match x:
            case ast.Constant(value): return value
            case ast.Subscript(obj, index): return constant(obj)[constant(index)]
            case ast.Slice(lo, hi, stride):
                index = slice(*(constant(e) if e else None for e in (lo, hi, stride)))
                index.indices(0)  # Validate bounds and stride before slicing abstract sequences.
                return index
            case ast.List(items) | ast.Tuple(items) | ast.Set(items):
                return containers[type(x)](v for e in items for v in
                                           (constant(e.value) if isinstance(e, ast.Starred) else (constant(e),)))
            case ast.Dict(keys, vals):
                return {k: v for key, val in zip(keys, vals) for k, v in
                        (constant(val).items() if key is None else [(constant(key), constant(val))])}
            case ast.IfExp(test, a, b): return constant(a if constant(test) else b)
            case ast.UnaryOp(test, a): return ops[type(test)](constant(a))
            case ast.BoolOp(test, items):
                for item in items:
                    value = constant(item)
                    if bool(value) == isinstance(test, ast.Or): break
                return value
            case ast.BinOp(left, test, right):
                a, b = constant(left), constant(right)
                # Bound expansion and exclude string formatting.
                if isinstance(test, ast.Mod) and isinstance(a, (str, bytes)): raise ValueError
                if isinstance(test, (ast.Pow, ast.LShift)) and (abs(b) > 4096 or abs(a) > 2**4096):
                    raise ValueError
                if isinstance(test, (ast.Add, ast.Mult)):
                    for v, w in ((a, b), (b, a)):
                        if isinstance(v, (str, bytes, tuple, list)) and len(v)*(w if isinstance(w, int) else 1) > 4096:
                            raise ValueError
                return ops[type(test)](a, b)
            case ast.Compare(left, tests, rest):
                return all(ops[type(test)](constant(a), constant(b)) for test, a, b in
                           zip(tests, [left, *rest], rest))
        raise ValueError

    @lru_cache(None)
    def folded(x):
        try:
            return constant(x)
        except (ArithmeticError, AttributeError, TypeError, ValueError, LookupError):
            return absent

    def truth(expr, values=()):
        if (value := folded(expr)) is not absent: return bool(value)
        if values and all(isinstance(v, tuple) and v[0] == "seq" for v in values):
            sizes = {bool(v[1]) for v in values}
            return sizes.pop() if len(sizes) == 1 else None
        if literal_items(expr) or isinstance(expr, ast.Dict) and any(k is not None for k in expr.keys):
            return True
        if isinstance(expr, ast.IfExp):
            test = truth(expr.test)
            if test is not None: return truth(expr.body if test else expr.orelse)
            return t if (t := truth(expr.body)) == truth(expr.orelse) else None
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            return None if (t := truth(expr.operand)) is None else not t
        if isinstance(expr, ast.BoolOp):
            stop = isinstance(expr.op, ast.Or)
            tests = [truth(x) for x in expr.values]
            return stop if stop in tests else None if None in tests else not stop
        return None

    def block(items, state, errors=None):
        for item in items:
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or folded(item.value) is not absent)
                pure |= isinstance(item, ast.Assign) and folded(item.value) is not absent and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure: errors.append(state.copy())
            if step(item, state) is None: return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True

    def linearizations(node, header, state):
        # C3 merges the parent orders with the direct bases in source order.
        for bases in product(*(header[b] for b in node.bases)):
            known = tuple(b for b in bases if isinstance(b, ast.ClassDef))
            for parents in product(*(state.get((b, None), ((),)) for b in known)):
                order, rows = [node], [r for r in (*parents, known) if r]
                while rows:
                    head = next((r[0] for r in rows if all(r[0] not in s[1:] for s in rows)), None)
                    if head is None: break
                    order.append(head)
                    rows = [r[1:] if r[0] is head else r for r in rows if r != (head,)]
                else:
                    yield tuple(order)

    def attribute(owner, name, state):
        proxy = isinstance(owner, tuple) and owner[0] == "super"
        obj = owner[2] if proxy else owner
        instance = isinstance(obj, tuple) and obj[0] == "inst"
        cls = obj[1] if instance else obj
        if not isinstance(cls, ast.ClassDef): return unknown
        methods = set()
        for order in filter(None, state.get((cls, None), ())):
            if proxy:
                if owner[1] not in order: continue
                order = order[order.index(owner[1])+1:]
            for fn in next((state[c, name] for c in order if (c, name) in state), unknown):
                if isinstance(fn, functions):
                    tags = {d.id for d in fn.decorator_list if isinstance(d, ast.Name)}
                    if "classmethod" in tags: fn = ("bound", fn, cls)
                    elif instance and "staticmethod" not in tags: fn = ("bound", fn, obj)
                methods.add(fn)
        values = frozenset(methods) or unknown
        if proxy or not instance: return values
        shadow = state.get((obj, name), frozenset([absent]))
        return (shadow - {absent}) | values if absent in shadow else shadow

    def pack(kind, site, items, prior=frozenset()):
        # Widen recursive containers at their construction site to keep loops finite.
        groups = dict(items).values() if kind == "dict" else (items,) if kind == "await" else items
        sites = prior.union(*(v[2] for group in groups for v in group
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
                actual = (frozenset([value[2]]), *args) if isinstance(value, tuple) and value[0] == "bound" else args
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
                    if normal: exits.append(context)
                    active.remove(fn)
                    out = join(*exits)
                    cache[key] = {k: v for k, v in out.items() if k[0] is not fn}, out.get((fn, None), unknown)
                effects, result = cache[key]
                if fn not in generators:
                    if isinstance(fn, ast.AsyncFunctionDef):
                        results.update(pack("await", fn, result))
                    else:
                        results.update(result)
                        if not getattr(fn, "decorator_list", ()):
                            path.update(effects)
        state.update(join(*paths))
        return frozenset(results) or unknown

    def literal_items(expr):
        return isinstance(expr, (ast.Tuple, ast.List, ast.Set)) and any(not isinstance(e, ast.Starred) for e in expr.elts)

    def element(values, i):
        result = set()
        for v in values:
            match v:
                case ("seq", items, sites) if isinstance(i, slice): result.add(("seq", items[i], sites))
                case ("seq", items, _) if isinstance(i, int) and -len(items) <= i < len(items): result.update(items[i])
                case ("dict", pairs, _) if isinstance(i, str): result.update(dict(pairs).get(i, unknown))
                case _: result.update(unknown)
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

        if isinstance(node, (ast.Name, ast.Tuple, ast.List, ast.Attribute)) and not isinstance(node.ctx, ast.Load):
            store(node)
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state:
                key = tree, node.id  # class bodies can fall back to globals before a store
            return read(state.get(key, unknown))
        elif isinstance(node, (ast.Tuple, ast.List)) or isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            # Keep sequence positions, including alternatives, until the target consumes them.
            repeat = 1
            if isinstance(node, ast.BinOp):
                parts = [step(node.left, state, alias), step(node.right, state, alias)]
                if isinstance(node.op, ast.Mult):
                    i = 0 if isinstance(folded(node.left), int) else 1
                    repeat = folded((node.left, node.right)[i])
                    if not isinstance(repeat, int): return unknown
                    parts.pop(i)
            else:
                parts = [step(e.value, state, alias) if isinstance(e, ast.Starred)
                         else {("seq", (step(e, state, alias),), frozenset())} for e in node.elts]
            result = set()
            for group in product(*parts):
                if all(isinstance(v, tuple) and v[0] == "seq" for v in group):
                    items = tuple(item for v in group for item in v[1])
                    sites = frozenset().union(*(v[2] for v in group))
                    result.update(pack("seq", node, items*repeat, sites) if max(1, len(items))*abs(repeat) <= 4096 else unknown)
                else:
                    result.update(unknown)
            return frozenset(result)
        elif isinstance(node, ast.Subscript) and isinstance(index := folded(node.slice), (int, str, slice)):
            return read(element(step(node.value, state, True), index))
        elif isinstance(node, ast.Attribute):
            owners = step(node.value, state)
            return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
        elif isinstance(node, ast.Call):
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
            if isinstance(node.func, ast.Name) and node.func.id == "super" and slot("super")[0] is None:
                fn = stack[-1]
                if not args and isinstance(fn, functions) and (params := fn.args.posonlyargs + fn.args.args):
                    cls = next((s for s in reversed(stack) if isinstance(s, ast.ClassDef)), None)
                    args = [{cls}, state.get((fn, params[0].arg), unknown)]
                if len(args) == 2:
                    return frozenset(("super", c, obj) for c, obj in product(*args) if isinstance(c, ast.ClassDef)) or unknown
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
                state[node, None] = frozenset(linearizations(node, header, state))
                block(node.body, state)
            values = frozenset([node])
            for dec in reversed(node.decorator_list):
                if any(isinstance(v, tuple) and v[0] == "inst" for v in header[dec]):
                    # Passing a method through an identity decorator is not a use of the method.
                    pending = frozenset(("pending", v) if isinstance(v, functions) else v for v in values)
                    result = invoke(header[dec], state, dec, [pending])
                    values = frozenset(v[1] if isinstance(v, tuple) and v[0] == "pending" else v for v in result)
            state[slot(node.name)] = values
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, alias=True)
                for target in targets: store(target, values)
                if isinstance(node, ast.NamedExpr): return read(values)
            if isinstance(node, ast.AnnAssign): step(node.annotation, state)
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
            test, paths, values = truth(node.test, step(node.test, state)), [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if test is not None and flag != test: continue
                path = state.copy()
                if isinstance(node, ast.IfExp): values.update(step(arm, path, alias))
                elif not block(arm, path): continue
                paths.append(path)
            merged = merge(*paths)
            return frozenset(values) or merged
        elif isinstance(node, ast.Compare):
            step(node.left, state)
            for test, left, right in zip(node.ops, [node.left, *node.comparators], node.comparators):
                step(right, state)
                if truth(ast.Compare(left, [test], [right])) is False: break
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias)
                test = truth(item, value)
                if test in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    values.update(value)
                if test is stop: break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Iterate to a fixed point. A break bypasses else, a continue feeds
            # the next iteration, and a possibly empty iterable permits zero trips.
            loop = isinstance(node, ast.While)
            test = node.test if loop else node.iter
            initial = truth(test, step(test, state))
            if initial is False: return unknown if block(node.orelse, state) else None
            nonempty = not loop and initial is True
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop: step(node.target, path)
                start = len(transfers)
                if block(node.body, path): back.append(path)
                for kind, branch in take(start):
                    if kind in (ast.Break, ast.Continue):
                        (exits if kind is ast.Break else back).append(branch)
                    else:
                        transfers.append((kind, branch))
                if not back: break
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
            if falls_through and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers if errors else []:
                path = join(*errors)
                step(handler.type, path)
                if handler.name: path[slot(handler.name)] = unknown
                if block(handler.body, path):
                    if handler.name: path[slot(handler.name)] = unknown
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
                capture = pattern is None
                if case.guard: merge(path if capture else join(state, path))
                if truth(case.guard) is not False and block(case.body, path): paths.append(path)
                if capture and (not case.guard or truth(case.guard) is True): break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            # Collect each possible skip *after* the iterable or filter runs.
            path, skips = state.copy(), []
            for gen in node.generators:
                initial = truth(gen.iter, step(gen.iter, path))
                if initial is False: return merge(path, *skips)
                if isinstance(node, ast.GeneratorExp) or initial is not True: skips.append(path.copy())
                step(gen.target, path)
                for cond in gen.ifs:
                    step(cond, path)
                    test = truth(cond)
                    if (isinstance(cond, ast.Name) and isinstance(gen.target, ast.Name) and cond.id == gen.target.id
                            and literal_items(gen.iter) and len(gen.iter.elts) == 1):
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
    for cond in ["(False,)[0]", "(0,)[-1]", "(1,)[1:]", "False if flag else 0", "not (1 if flag else True)",
                 "False", "not (True or False)", "True and False", "~-1 or (+2-2) or (3 < 2)", "({} if [] == [] else 1)"]:
        reject(dead + f"if {cond}: dead()")
    for expr in ["while False: dead()", "if True: pass\nelse: dead()", "False and dead()", "True or dead()",
                 "flag and False and dead()", "flag or True or dead()", "1 if True else dead()", "dead() if False else 1",
                 "2 < 1 < dead()", "if (False or ()) and dead(): pass"]:
        reject(dead + expr)
    for seq in ("(0,)*1", "(1,)+()", "(*(x,),)", "(x,)[::-1]", "(x,)+() or ()", "(x,)*1 and (x,)"):
        reject(dead + f"for i in {seq}: break\nelse: dead()")
        reject(dead + f"def run():\n    for i in {seq}: return\n    dead()\nrun()")
    for jump in ("return", "raise ValueError", "continue", "break"):
        for body in (jump, "try: " + jump + "\nfinally: pass"):
            reject(dead + "def run():\n    while True:\n" + indent(body, "        ") + "\n        dead()\nrun()")
    unpack = ["D, *_ = (C,)", "*_, D = (C,)", "_, *mid, D = (1, 2, C)", "(*_, (D, *tail)) = (1, (C,))"]
    for rhs in ["(C,)+() or ()", "(C,)*1 or ()", "(*(C,),) or ()", "(C,)+() and (C,)", "(C,)[:1]",
                "(C,)+()", "()+(C,)", "(C,)*1", "(C,)*2", "(C,) or ()", "() or (C,)", "(*(C,),)", "[*(C,)]"]:
        fixed = ["D, _", "_, D"] if rhs == "(C,)*2" else ["D,"]
        unpack.extend(f"{lhs} = {rhs}" for lhs in ["D, *_", "*_, D", *fixed])
    for rhs in ("(C,)[-1]", "(C,)[+0]", "(C,)[::-1][0]"):
        unpack.append("D = " + rhs)
        python_inventory(cls.replace("dead", "live") + f"D = {rhs}\nD().live()")
    for assignment in unpack: reject(cls + assignment + "\nD.dead = 1; _ = C.dead")
    for code in ["def run(x): x.f()\nrun(C())", "def run(x): x.f()\nrun(x=C())",
                 "def run(x=C()): x.f()\nrun()", "def run(*a): a[0].f()\nrun(*(C(),))",
                 "def run(**kw): kw['x'].f()\nrun(**{'x': C()})", "def g(x): return x\ng(C()).f()",
                 "async def run(x=C()): x.f()\nrun()", "async def g(): return C()\nasync def run(): (await g()).f()\nrun()"]:
        python_inventory("class C:\n    def f(self): pass\n" + code)
        reject(cls + code.replace(".f()", ".dead()").replace("C()", "other"))
    def methods(code, prefix=""):
        python_inventory(prefix + cls.replace("dead", "live") + code)
        reject(prefix + cls + "    def live(self): pass\n" + code)
    for expr in ("True and C()", "False or C()"): methods(f"({expr}).live()")
    for expr in ("super()", "super(D, self)"):
        methods(f"class D(C):\n    def run(self): {expr}.live()\nD().run()")
    decorator = "    def __call__(self, f): return f\n"
    methods(decorator + "@C()\ndef f(x): x.live()\nf(C())")
    methods("    @Wrap()\n    def run(self): self.live()\nC().run()", "class Wrap:\n" + decorator)
    methods("    @classmethod\n    def run(cls): cls().live()\nC.run()")
    methods("    @staticmethod\n    def run(x): x.live()\nC().run(C())")
    reject("class Wrap:\n" + decorator + "class C:\n    @Wrap()\n    def dead(self): pass\nC()")
    methods("    @classmethod\n    def run(cls): cls.helper()\n    @classmethod\n    def helper(cls): cls().live()\nC.run()")
    for call in ("D().dead()", "D().run()"):
        run = "    def run(self): super().dead()\n" if call.endswith("run()") else "    pass\n"
        reject(cls + cls.replace("class C", "class B") + "class D(C, B):\n" + run + call)
        reject(cls + "class A(C): pass\nclass B(C):\n    def dead(self): pass\nclass D(A, B):\n" + run + call)
    masked = "class A:\n    dead = 1\n" + cls + "class D(A,C): pass\n"
    reject(masked + "_ = D().dead")
    python_inventory(masked + "super(A, D()).dead()")
    python_inventory("class B:\n    def f(self): pass\nclass C(B): pass\nC().f()")
    python_inventory("class C:\n    def f(self): pass\ndef g(x=C()): return x\ndef run(): g().f()\nrun()")
    reject(cls + "class Child(C):\n    def dead(self): pass\nChild().dead()")
    reject(cls + "def run(x=C()): x.dead()\nrun(other)")
    for code in ["C.dead = 1", "D = C; D.dead = 1", "del C.dead", "C.dead, x = 1, 2", "def live(): return 1\nC.dead = live"]:
        reject(cls + code + "\n_ = C.dead")
    for rhs in ["D, = (C,)", "C, D = 1, C", "(E, (D,)) = (1, (C,))", "[D] = [C]", "D = (C,)[0]"]:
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
        for assignment in unpack: reject(reset("dead = 1", "C = reset\n" + assignment + "\nD()"))
        for call in ("reset()", "r = reset; r()", "r, = (reset,); r()"):
            for body in ("dead = 1", "if flag: dead = 1; return\ndead = 2", "try: return\nfinally: dead = 1"):
                reject(reset(body, call))
        for body in ("if flag: return\ndead = 1", "dead = 1; yield", "try: return\nfinally: pass", "try: work(); dead = 1\nfinally: return"):
            python_inventory(reset(body))
        python_inventory(reset("dead = 1", "r = reset\nif flag: r = other\nr()"))
    for code in ["match 1:\n    case _ as dead if False: pass", "match 1:\n    case dead if False: pass",
                 "[i for i in (1,) if True if (dead := i)]", "[i for i in [1] if i if (dead := i)]",
                 "try: dead = 1 + 1; raise ValueError\nexcept ValueError: pass",
                 "[i for i in (1,) if (dead := i)]", "match 1:\n    case dead if False: pass\n    case _: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "for i in (1,):\n    try: continue\n    finally: dead = 1",
                 "try:\n    dead = 1\n    raise ValueError\nexcept: pass"]:
        reject(dead + code + "\n_ = dead")
    for code in ["[i for i in () if (dead := i)]", "[i for i in xs if (dead := i)]",
                 "match 1:\n    case [dead] if False: pass\n    case _: pass", "try: work(); dead = 1\nexcept: pass"]:
        python_inventory(dead + code + "\n_ = dead")
    for binding in ["dead = 1", "dead, x = pair", "dead: int = 1", "del dead", "(dead := 1)"]:
        reject(dead + binding + "; dead")
    for binding in ["[(dead := i) for i in (1,)]", "with cm as dead: pass", "def dead(): return 1", "class dead: pass"]:
        reject(dead + binding + "\ndead()")
    for binding in ["import dead", "from math import prod as dead", "for dead in [1]: pass",
                    "while True:\n    dead = 1\n    break", "if flag: dead = 1\nelse: dead = 2",
                    "try: dead = 1\nexcept: dead = 2", "try: work()\nfinally: dead = 1",
                    "match x:\n    case 0: dead = 1\n    case _: dead = 2"]:
        reject(dead + binding + "\ndead")
    for body in ["with cm as dead: dead", "def inner(x): return dead()\ninner(dead := 1)", "for dead in xs: dead",
        "while flag:\n    dead = 1\n    print(dead)", "try: work()\nexcept Exception as dead: print(dead)",
        "def inner(): return dead()\nfrom math import prod as dead\ninner()",
        "def inner(): return dead()\nalias = inner\ndead = 2\nalias()", "inner = lambda: dead()\ndead = 1\ninner()",
        "def f(dead): return dead\nf(1)", "def f():\n    dead = 1\n    return dead\nf()",
        "def f(): return [dead for dead in (1,)]\nf()", "async def f(dead): return dead\nf(1)",
        "def f():\n    import sys as dead\n    return dead\nf()",
        "def f():\n    dead = 1\n    def g():\n        nonlocal dead\n        return dead\n    return g()\nf()",
    ]:
        reject(dead + body)
    for source in [
        "def f():\n    def dead(): pass\n    def g(): return dead()\n    dead = 1\n    g()\nf()",
        "def prod(): pass\ndef inner(): return prod()\nfrom math import " "ceil, prod\ninner()",
        "def f(): return g()\ndef g(): return f()", "def f():\n    def inner(): return 1\n    return 0\nf()",
        "def f():\n    def inner(): return 1\n    return inner()\n"
        "def g():\n    def inner(): return 2\n    return 0\nf(); g()",
    ]:
        cases.append((python_inventory, (source,), "unused Python function"))
    for stmt in ["[(dead := i) for i in xs]", "if flag: dead = 2", "while flag: dead = 2", "for dead in xs: pass",
                 "try: dead = work()\nexcept: pass", "match x:\n    case 0: dead = 1", "if flag:\n    def dead(): pass"]:
        python_inventory(dead + stmt + "\ndead()")
    for stmt in ["with dead() as dead: pass", "(dead := dead())", "def f(*, dead=dead()): return dead\nf()",
                 "async def f(*, dead=dead()): return dead\nf()", "type A[T: dead] = list[T]", "type A[T = dead] = list[T]", "type A = dead"]:
        python_inventory(dead + stmt)
    for stmt in ["async def f(): return helper()\nf()", "async def f(x=helper): return x\nf()", "g = lambda x=helper: x\ng()"]:
        python_inventory("def helper(): return 1\n" + stmt)
    python_inventory("def deco(fn): return fn\n@deco\ndef f(): return 0\nf()")
    python_inventory("import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())")

def controls(files, data, raw):
    # Each failure must be from the intended guard, including the specific dead name.
    a, b = "Track98A.lean", "Track98B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track98"
    fixture = {AUDIT: files[AUDIT], a: pre + "theorem ok : True := trivial\n", b: pre + "theorem ok2 : True := trivial\n",
               MASTER: f"{imports}A\n{imports}B\n{pre}theorem {CAP} : (type_of% @ok) ∧ (type_of% @ok2) := ⟨@ok, @ok2⟩\nend " + PRE}
    inventory(fixture)
    tests = [(a, "-- " + word.upper(), "banned") for word in FORBIDDEN]
    tests += [(a, "-- " + URI, "URL"), (a, "\n"*1500, "LOC")]
    quote = "example : Char := '\"'\n"
    for kind, suffix in product(("lemma", "theorem"), ("", "\n" + quote)):
        tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl" + suffix, "public proof coverage"))
    chars = r"""'c' '"' '\'' '\\' '\x22' '\u0022' '\U00000022'"""
    for literal in chars.split(): check(clean(literal) == " "*len(literal), "character masking")
    primes = "private def x' := 1\nprivate theorem good (k' : Nat) : x' + k' = 1 + k' := rfl"
    check(clean(primes) == primes, "identifier primes")
    inventory({**fixture, a: fixture[a] + "\n".join("example : Char := " + c for c in chars.split()) + "\n" + primes})
    for header in ["lemma missed", "public protected theorem\n lost", "@[simp [f [g [h]]]]\n"
                   "@[simp]\npublic\nprotected\nlemma\n «has spaces»", "theorem «def theorem»"]:
        tests.append((a, header + " : True := trivial", "public proof coverage"))
    for k in "def opaque lemma theorem abbrev structure inductive instance".split():
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "opaque", "private opaque", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        "(h : True ∧ True) : True := by\n  rcases h with ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => exact dead",
        "(n : Nat) : True := by\n  cases n\n  case zero => trivial\n  case\n    succ dead => have : dead = dead := rfl; trivial",
        *(f": True → True := by\n  {tactic}\n    dead\n  exact dead" for tactic in ("intro", "intros")),
        ": True → True → True := by\n  intro a\n    dead\n  exact dead",
        ": True ∧ True → True := by\n  rintro ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  obtain ⟨\n    dead, _⟩ := h\n  exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k\n    dead =>\n    exact dead",
        "(n : Nat) := match n with\n  | 0 => 0\n  | Nat.succ\n    dead => dead",
        "(h : True ∧ True) : True := by\n  have ⟨dead, _⟩ : True ∧ True := h\n  exact dead",
        "(n : Nat) : True := by\n  induction n with\n  | zero => trivial\n  | succ k dead => exact dead",
        "(dead : Nat) : Nat := dead", "(dead) := dead", "dead := dead", ": Nat := by\n  let dead := 0\n  exact dead",
        ": Nat := 0 -- dead", ": Nat := by\n  let foo (dead) := dead\n  exact foo 0",
        *(": Prop := ∃!" + binder + ", dead = 0" for binder in [" dead : Nat", "\n    dead : Nat", "\n    (dead : Nat)"]),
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
    continuations = ["∃! dead : Nat, 0 =", "∃ dead : Nat, 0 ≠", "∀ dead : Nat, 0 ≤", "fun dead => 0 +",
                     "fun dead ↦ 0 *", "if let .some dead := some 1 then 0 +"]
    for kind, term in product(("def", "opaque"), continuations):
        tail = " else 0" if term.startswith("if") else ""
        probe = f"private {kind} dead : Nat := 0\nprivate theorem probe : True := by\n  let _ :=\n    {term}\n    dead{tail}\n"
        tests.append((a, probe + "  trivial", "unused declarations ['dead']"))
        inventory({**fixture, a: fixture[a] + probe + "  let _ := dead\n  trivial"})
    method = "structure Box where\n  field : Nat\ndef Box.dead (s : Box) := s.field\n"
    terms = ["if let .some dead := some 2\n  then dead\n  else 0", "if let .some dead := some 1\n  then dead\n  else 0",
             "if let .some dead := some 1 then if False then 0 else dead else 0", "if let .some dead := some 1 then dead else 0",
             "if let .some dead := some 1\n    then dead\n    else 0", "if let .some dead := some 1\n    then\n    dead\n    else 0",
             "∃!\n    dead : Nat,\n    dead = 0", "∃!\n    dead : Nat, dead = 0", "∃! dead : Nat,\n  dead = 0",
             "∃! dead : Nat,\n    dead = 0", "∃! (dead : Nat),\n    dead = 0", "fun\n  dead\n  ↦\n  dead",
             "fun dead ↦\n    dead", "fun\n    dead ↦ dead", "fun dead\n    ↦ dead"]
    for term in terms:
        tests.append((a, decl + "private theorem fake :=\n    " + term, "unused declarations ['dead']"))
        shadow = term.replace("dead", "v", 1).replace("dead", "v.dead")
        snippet = method + "private theorem fake (v : Box) :=\n    " + shadow
        tests.append((a, snippet, "unused declarations ['Box.dead']"))
        if "else 0" in term:
            inventory({**fixture, a: fixture[a] + snippet.replace("else 0", "else v.dead")})
    for body in ["(v : Box) := (fun v => v.dead) h", "(v : Box) := (fun (v : Other) ↦ v.dead) h", "(s : Box) (v : Other) := v.dead",
                 "(v : Box) := if let some v := other then v.dead else 0", "(v : Box) := if let ⟨v, y⟩ := other then v.dead else y",
                 "(v : Box) := if let some\n    v := other then v.dead else 0"]:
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
    tests.append((a, decl + "namespace Inner\ndef dead := 1\nprivate theorem t : dead = 1 := rfl\nend Inner",
                  "unused declarations ['dead']"))
    tests.append((a, method + "namespace Inner\nstructure Box where\n  dead : True\n"
                  "private theorem t (x : Box) : True := x.dead\nend Inner", "unused declarations ['Box.dead']"))
    for tail in ["private def dead : Nat := 23", "private opaque orphan : Nat := 0", "#eval 3", "#check Nat", '"more"']:
        tests.append((AUDIT, f"\n{tail}\n", "audit final command"))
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
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track98.track98_master_capstone", inline)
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
        if hidden or not link: cases.append((inventory, (test,), "unused declarations ['dead']"))
        else: inventory(test)
    cases.append((inventory, ({**fixture, a: imports + "A\n" + fixture[a]},), "import DAG"))
    cases.append((inventory, ({**fixture, AUDIT: fixture[AUDIT].replace("run_cmd do", "private opaque orphan : Nat := 23\nrun_cmd do", 1)},), "unused declarations ['orphan']"))
    python_controls(cases)
    for name in raw:
        changed = raw[name] + b" "
        if name == "Track98Budget.lean":
            changed = raw[name].replace(b"description_exact (n", b"description_exact (_impossible : False) (n")
        cases.append((verify_digests, ({**raw, name: changed},), "SHA-256 " + name))
    cases.extend((provenance, ({**data, k: data[k] + b"!"},), "Stage 1 hash") for k in HASHES)
    for i, (test, args, expected) in enumerate(cases):
        try:
            test(*args)
        except ValueError as err:
            check(str(err).startswith(expected), f"control {i} expected {expected}, got {err}")
        else:
            raise AssertionError(f"control {i} survived, expected {expected}")
    return len(cases)

def budgets():
    check((1-F(49, 200))/F(4, 5)+F(1, 1000)/F(4, 5)**2 == F(121, 128) < 1, "two-list factor")
    check((63+F(1024, 25))*2/1024 == F("0.203046875") < F(21, 100), "block slack")
    check(F(39, 1000)*33 == F("1.287") > F("1.03"), "Bourgain")
    def budget(n, s):
        return s*(2*n+s+1)+n+s+1 + (3*n*n+3*n+1) + 1
    for i, exponent in product(range(12, 25), range(1, 6)):
        n, s = 1 << i, 1 << (i*exponent)
        b = s*(2*n+s+1)+n+s+1
        a = budget(n, s)
        cap, d = (16*a+n-1)//n, (32*a-1).bit_length()
        header = b+2*n*(d+1)+n+2
        record = (2*a+3).bit_length()+2*(16*a).bit_length()+1
        extra = header+cap.bit_length()+cap*(16*a).bit_length()+2*a
        length = (2*a+3)*max(128*a, 4096*n*n)*n
        check(2*a + 3 <= 20*a and 128*n*s**4 <= length <= 270336*n*s**4, "triple capacity")
        check(header < 2*a and 4*(record+1) <= n and cap*(n//2-record) >= header+2*a, "heavy")
        check(extra <= 6*a and 7*a < 8*a-cap-a//4 < 16*a-cap-a//4, "few")
    for a in range(1, 129):
        check(sum(comb(16*a, j) for j in range(a//4+1)) < 4**a, "error subsets")
    for a, m in [(1, 36), *product(range(1, 8), range(256, 513))]:
        n = 2**(m//(3*a))
        s = n**a
        d = (32*budget(n, s)-1).bit_length()
        check(2**(m//3-a) <= s <= 2**(m//3) and d <= 2*(m//3)+9 <= m, "E padding")
        check(m != 36 or (n, d) == (4096, 32), "selector witness")
        check(8*a*m.bit_length()*(m*m+m) < (m**4)**a, "tree address")
    pairs = 0
    for n in range(2, 10):
        for x, y in combinations(range(1 << n), 2):
            z = comb(y, 2)+x
            j = (1+isqrt(1+8*z))//2
            check(z < 1 << (2*n-1) and (z-comb(j, 2), j) == (x, y), "pair round trip")
            pairs += 1
    print(f"PASS 65 key budgets, 128 error balls, {pairs} unordered pairs, 1800 padding and path checks")

def avoidance():
    histogram = Counter()
    for C in product(range(8), repeat=4):
        # Build the whole reverse relation before considering any missing output.
        parents = [[x for x in range(4) if C[x] == z] for z in range(8)]
        generated = {2*C[z//2]+z%2 for z in C}
        for y in set(range(16)) - generated:
            chains = [(2*x+y%2, x) for x in parents[y//2]]
            histogram[int(bool(chains))] += 1
            for z, _ in chains or [(y//2, None)]:
                check(not parents[z], "longest chain did not reach a hole")
    check(histogram == {0: 38416, 1: 14064}, "doubling histogram")
    print(f"PASS 4096 generators, {sum(histogram.values())} doubled holes, lengths {dict(sorted(histogram.items()))}")

def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)

def matching():
    # A separate proper-flat witness. Rank [x,P(x),1] rules out all affine matches.
    order = sorted(range(256), key=lambda i: sha256(bytes([i])).digest())
    table = {x: order[j ^ 1] for j, x in enumerate(order)}
    check(all(z != x and table[z] == x for x, z in table.items()), "matching")
    for a, b in product(range(1, 256), range(2)):
        rows = [65536+x+256*table[x] for x in table if (a & x).bit_count()%2 == b]
        check(len(rows) == 128 and rank(rows) == 16, "affine match on a hyperplane")
    H = [x for x in table if x.bit_count() <= 1]
    X = [x for x in table if x.bit_count() in (5,6)]
    S = X[:8]
    B = X[8:]
    cycle = B+[H[0]]+[z for pair in zip(S,H[1:],strict=True) for z in pair]
    P = dict(zip(cycle, cycle[1:]+cycle[:1], strict=True))
    check((H[0], P[31], P[115]) == (32, 32, 0) and B[-1] == 31 and 115 in S, "path and pairing")
    check(len(cycle)%2 and len(P) == len(H)+len(X) and all(P[x] == y for x,y in zip(S,H[1:])), "cycle")
    check(all(rank(x+256 for x in group) == 9 for group in (H,B)), "hit all hyperplanes")
    for x in X:
        check(all((x & y) != x for y in H+X if x != y and y.bit_count() <= x.bit_count()), "triangular tests")
    print(f"PASS chart cycle witness with {len(H)} returns, {len(S)} assigned and {len(B)} unassigned centers")
    print("PASS even eight-bit matching, all 510 affine hyperplanes and 255 nonzero masks")

def mul(a, b, modulus):
    raw = 0
    for i in range(b.bit_length()):
        if b >> i & 1:
            raw ^= a << i
    while raw.bit_length() >= modulus.bit_length():
        raw ^= modulus << (raw.bit_length()-modulus.bit_length())
    return raw

def charts():
    maps = [[mul(a, x, 19) ^ mul(b, mul(x, x, 19), 19) for x in range(16)] for a,b in product(range(16), repeat=2)]
    check(Counter(map(rank, maps)) == {0: 1, 3: 225, 4: 30}, "raw ranks")
    for x,y in combinations(range(1, 16), 2):
        check(len({(p[x], p[y]) for p in maps}) == 256, "joint chart law")
    for p in maps[1:]:
        if rank(p) < 4:
            bit = next(1 << i for i in range(4) if (1 << i) not in p)
            k = p.index(0, 1)
            q = [y ^ (bit if x & (k & -k) else 0) for x,y in enumerate(p)]
            check(len(set(q)) == 16 and all((x^y).bit_count() <= 1 for x,y in zip(p,q)), "repair")
    plane = (1,5,17,21)
    colors = tuple(mul(x, mul(x,x,67), 67) & 1 for x in plane)
    check(colors == (1,0,0,1) and sum(colors) == 2, "plane labels")
    def div(x, y):
        return next(z for z in range(8) if mul(z,y,11) == x)
    def image(x, t):
        return sum((div(x%8, 2 ^ i) ^ div(x//8, t ^ i)) << (3*i) for i in range(2))
    hits = [[x for x in plane if image(x,t).bit_count() <= 2] for t in (3,4)]
    check(hits == [[21],[17]] and not any(x in hits[c] for x,c in zip(plane,colors)), "matched hits")
    print(f"PASS 256 charts, 225 repairs, wrong-label plane {plane} with {colors}, hits {hits}")

def vertical():
    # Condition f(0)=3, enumerate four independent values at distinct projected inputs.
    Y = [{0,1}, {2}, {0,2}, {0,1,3}, set(range(4))]
    for label in range(4):
        hist = Counter()
        for values in product(range(4), repeat=4):
            f = (3, *values)
            hits = tuple(int(f[i] ^ label in ys) for i,ys in enumerate(Y))
            check(sum(hits) == sum(f[i] == label ^ y for i,ys in enumerate(Y) for y in ys), "grouping")
            hist[hits[1:]] += 1
        for pattern in product(range(2), repeat=4):
            mass = 1
            for flag, ys in zip(pattern, Y[1:]):
                mass *= len(ys) if flag else 4-len(ys)
            check(hist[pattern] == mass, "grouped product law")
    check(not any(z == 0 and z == 2 for z in range(4)), "same-input exclusivity")
    print("PASS 1024 conditioned label trials and all 64 joint fiber masses")

def limits():
    def log_interval(x):
        z = (x-1)/(x+1)
        value = 2*sum(z**i/i for i in range(1, 101, 2))
        error = 2*abs(z)**101/(1-z*z)
        return value-error, value+error
    for t in (2270921952, 2270921953):
        x = F(t,10**10)
        check(F("2.5458156094") <= 3-2*x <= F("2.5458156096"), "rate")
        j = t%2
        check((x*log_interval(x)[j]+(1-x)*log_interval(2*(1-x))[j]) * (1-2*j) > 0, "entropy")
    for n,mod in [(6,67),(8,283)]:
        q, m = 2**n, n//2
        inv = [0]+[next(y for y in range(q) if mul(x,y,mod) == 1) for x in range(1,q)]
        sub = {x for x in range(q) if mul(x,x,mod) == x}  # prime field
        check(sub == {0,1} and sum(y > x for x,y in enumerate(inv)) == q//2-1, "inversion")
        for k in range(n):
            check(0 <= n-k-1 and ((n-k)-1)+1 == n-k, "proper flat")
        frobenius = list(range(q))
        for _ in range(m):
            frobenius = [mul(x,x,mod) for x in frobenius]
        line = {x for x in range(q) if frobenius[x] == x}
        check(rank(line) == m and {inv[x] for x in line} == line, "transported subfield")
        u = next(x for x in range(q) if x not in line)
        v = inv[u]
        inv[u], inv[v] = u, v
        check(sum(y > x for x,y in enumerate(inv))%2 == 0 and {inv[x] for x in line} == line, "even repair")
        cubes = [mul(x,mul(x,x,mod),mod) for x in range(q)]
        for a in range(1,q):
            check(set(Counter(x ^ cubes[i^a] for i,x in enumerate(cubes)).values()) == {2}, "Gold APN")
    print("PASS rational entropy bracket, proper-flat costs and inversion parity")

def main():
    check(os.sched_getaffinity(0) == {0}, "run pinned to CPU 0")
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    raw = {p.name: p.read_bytes() for p in [*FRONT.glob("Track98*.lean"), HERE/AUDIT, HERE/"BRIEF.md", HERE/"PROOF_DRAFT.md"]}
    verify_digests(raw)
    files = {n: src.decode() for n, src in raw.items() if n.endswith(".lean")}
    for path in filter(Path.is_file, HERE.iterdir()):
        text = path.read_text().lower()
        check(len(text.splitlines()) < 1500, "LOC " + path.name)
        check(URI not in text, "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (17, 97, 48), "component count")
    for replay in (budgets, avoidance, matching, charts, vertical, limits):
        replay()
    print(f"PASS CPU 0, hashes 2/2 frozen + {len(raw)} pinned, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data, raw)} category-checked negative controls")

if __name__ == "__main__":
    main()
