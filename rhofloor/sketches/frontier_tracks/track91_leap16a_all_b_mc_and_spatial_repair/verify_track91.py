#!/usr/bin/env python3
"""Independent binary replays and a conservative source audit. No prover subprocess."""
import ast
from collections import Counter, namedtuple
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/leap_16a_return_fare"
HASHES = {
    "LEAP_REPORT.md": "1d93d8b7351cdd230284d4ca25e0dfae8f7e3ec697c81b6a838d864e221b1850",
    "probe_leap16a.py": "501078fe48c6badb114eb15737fa203f5a207909b8629271d583f0cbec029a99",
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
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|structure|inductive|instance)\b")
MASTER = "Track91.lean"
AUDIT = "Audit.lean"
PRE = "RhoFloor.Track91"
CAP = "track91_master_capstone"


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


def subblock_end(text, pos, strict_less=False, stops=(), start=None, arm=False):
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
            # A tactic arm includes its semicolon sequence and nested alternatives.
            # Dedentation handles separate lines. Inline siblings need their own arrow.
            if arm and c == "|" and text[i-1] != "<" and "\n" not in text[pos:i]:
                if header_arrow(text, i, i+1) is not None:
                    return i
            if text.startswith(stops, i) or (not arm and not strict_less and (c == ";" or text.startswith(" in ", i))):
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


def header_arrow(text, pos, start):
    arrow = subblock_end(text, pos, stops=("=>", "|", ":="), start=start)
    # In “first | exact fun x => ...” the arrow belongs to the lambda.
    if text.startswith("=>", arrow) and not re.search(r"\bfun\b|λ", text[start:arrow]):
        return arrow
    return None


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
        first = re.compile(IDENT).match(body, lo, hi)
        # In name@pattern the alias and every component enter scope together.
        if first and first[0] != "some" and m[1] != "obtain" and not body[first.end():hi].lstrip().startswith("@"):
            ty = re.match(r"\s*:(?!=)\s*(" + NAME + ")", body[first.end():rhs])
            record(lo, first[0], ty[1] if ty else None, end, rhs)
            pattern(first.end(), hi, rhs)
        else:
            pattern(lo, hi, end, rhs)

    # Scan complete headers, allowing line breaks inside groups and indented
    # continuations. A sibling tactic or arm must not become part of a pattern.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|(?<!<)\|(?!>))", body):
        arrow = header_arrow(body, m.start(), m.end())
        if arrow is not None:
            end = subblock_end(body, m.start(), start=arrow+2, arm=m[0] not in ("fun", "λ"))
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
        r"[∀∃∑∏]\s*(" + GROUP + r")\s*(?:,|:|∈|≤|≥|<|>)",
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
        text = re.sub(r"(?m)^attribute \[local instance\] Fin.instCommRing$", "", text)
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+RhoFloor\.Frontier\.(Track91\w*)\b", text))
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track91."):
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
        if dot and value and value.kind in ("def", "abbrev"):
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
        if kind in ("def", "abbrev") and (file, name) != (AUDIT, "main"):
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
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track91\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track91\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in ["declRangeExt.find?", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "ledger.contains", "distinctNames.size == 461", "roots.size == 461",
                   "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory"]:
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
    generators, returning, parameters = set(), {}, set()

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
                        parameters.add((node, arg.arg))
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
        if isinstance(node, (ast.Yield, ast.YieldFrom)):
            generators.add(current)
        elif isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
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
    # Each state maps lexical slots to sets of reaching function declarations.
    # Defer bodies until a reference can call them. Capture the lexical cells at
    # that use, not at def time, and memoize contexts to close recursive cycles.
    pending, reached, seen, loops = [], set(), set(), []
    empty = frozenset()

    def captured(fn, state):
        return {k: v for k, v in state.items() if k[0] in stacks[fn] or isinstance(k[0], ast.ClassDef)}

    def bind_self(fn, context, recv):
        if recv is not None and isinstance(fn, functions) and not fn.decorator_list:
            pos = (*fn.args.posonlyargs, *fn.args.args)
            if pos:
                context[fn, pos[0].arg] = frozenset([recv])

    def schedule(values, state):
        for item in values:
            fn, recv = (item[1], item[2]) if isinstance(item, tuple) and item[0] == "bound" else (item, None)
            if fn is None or isinstance(fn, (ast.ClassDef, tuple)):
                continue
            context = captured(fn, state)
            bind_self(fn, context, recv)
            key = fn, frozenset(context.items())
            if key not in seen:
                seen.add(key)
                pending.append((fn, context))

    def join(*paths):
        result = {}
        for path in paths:
            for key, values in path.items():
                # A possible unknown callee must not acquire a definite effect.
                if key in result and bool(result[key]) != bool(values):
                    values = values | {None}
                result[key] = result.get(key, empty) | values
        return result

    def global_effects(callee, state):
        # Summarize ordinary calls in their actual lexical context. A global's
        # old value dies only if absent from every explicit and implicit return.
        paths = []
        for item in callee:
            fn, recv = (item[1], item[2]) if isinstance(item, tuple) and item[0] == "bound" else (item, None)
            if (not isinstance(fn, ast.FunctionDef) or not glob[fn] or fn.decorator_list
                    or fn in generators or fn in returning):
                return
            context = captured(fn, state)
            bind_self(fn, context, recv)
            returning[fn] = []
            if block(fn.body, context):
                returning[fn].append(context)
            for exit_state in returning.pop(fn):
                path = state.copy()
                for name in glob[fn]:
                    if (tree, name) in exit_state:
                        path[tree, name] = exit_state[tree, name]
                paths.append(path)
        if paths:
            state.update(join(*paths))

    def literal_iter(node):
        return isinstance(node, (ast.Tuple, ast.List, ast.Set)) and any(
            not isinstance(x, ast.Starred) for x in node.elts)

    def irrefutable(pattern):
        if isinstance(pattern, ast.MatchOr):
            return any(irrefutable(p) for p in pattern.patterns)
        return isinstance(pattern, ast.MatchAs) and (pattern.pattern is None or irrefutable(pattern.pattern))

    def pure_value(node, state):
        if isinstance(node, ast.Name):
            key = resolve(stacks[node], node.id), node.id
            return key in state or key in parameters
        return isinstance(node, ast.Constant) or (
            isinstance(node, (ast.Tuple, ast.List)) and all(pure_value(x, state) for x in node.elts))

    def may_raise(item, state):
        if isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal)):
            return False
        if isinstance(item, ast.Return):
            return item.value is not None and not pure_value(item.value, state)
        if isinstance(item, ast.Assign) and all(isinstance(t, ast.Name) for t in item.targets):
            return not pure_value(item.value, state)
        return True

    def block(items, state, prefixes=None):
        for item in items:
            protected = prefixes is not None and may_raise(item, state)
            if protected:
                prefixes.append(state.copy())
            result = step(item, state)
            if protected:
                prefixes.append(state.copy())
            if isinstance(item, ast.Return) and stacks[item][-1] in returning:
                returning[stacks[item][-1]].append(state.copy())
            if isinstance(item, (ast.Break, ast.Continue)):
                loops[-1][type(item)].append(state.copy())
            if result is None or isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                return False
        return True

    def step(node, state, alias=False):
        if node is None:
            return empty
        stack = stacks[node]

        def slot(name):
            return resolve(stack, name), name

        def unpack(value):
            # Evaluate the entire RHS before any target store, including swaps.
            if isinstance(value, (ast.Tuple, ast.List)) and not any(isinstance(x, ast.Starred) for x in value.elts):
                return tuple(unpack(x) for x in value.elts)
            return step(value, state, alias=True)

        def store(target, values=empty):
            if isinstance(values, tuple):
                if isinstance(target, (ast.Tuple, ast.List)) and len(target.elts) == len(values):
                    for part, value in zip(target.elts, values):
                        store(part, value)
                    return
                values = empty
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, ast.Attribute):
                owners = [c for c in step(target.value, state) if isinstance(c, ast.ClassDef)]
                for cls in owners:
                    state[cls, target.attr] = values if len(owners) == 1 else state.get((cls, target.attr), empty) | values
            else:
                step(target, state)

        def merge(*paths):
            result = join(*paths)
            state.clear()
            state.update(result)
            return empty if paths else None

        def read(values):
            for item in values:
                reached.add(item[1] if isinstance(item, tuple) and item[0] == "bound" else item)
            if not alias:
                schedule(values, state)
            return values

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
                found = set()
                for owner in owners:
                    cls = owner[1] if isinstance(owner, tuple) and owner[0] == "inst" else owner
                    if isinstance(cls, ast.ClassDef):
                        for item in state.get((cls, node.attr), empty):
                            found.add(("bound", item, owner) if isinstance(owner, tuple) and isinstance(item, functions) else item)
                return read(frozenset(found))
            store(node)
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            block([*node.args, *node.keywords], state)
            schedule(callee, state)  # arguments may update a captured cell
            global_effects(callee, state)
            instances = []
            for item in callee:
                if isinstance(item, ast.ClassDef):
                    inst = ("inst", item)
                    instances.append(inst)
                    for ctor in ("__new__", "__init__"):
                        fns = state.get((item, ctor), empty)
                        reached.update(fns)
                        bound = frozenset(("bound", f, inst) if ctor == "__init__" and isinstance(f, functions) else f for f in fns)
                        schedule(bound, state)
                        global_effects(bound, state)
                elif isinstance(item, tuple) and item[0] == "inst":
                    fns = state.get((item[1], "__call__"), empty)
                    reached.update(fns)
                    bound = frozenset(("bound", f, item) if isinstance(f, functions) else f for f in fns)
                    schedule(bound, state)
                    global_effects(bound, state)
            if instances:
                return frozenset(instances)
        elif (isinstance(node, ast.Subscript) and isinstance(node.value, (ast.Tuple, ast.List))
              and isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int)
              and not any(isinstance(x, ast.Starred) for x in node.value.elts)):
            items = [step(x, state, alias=True) for x in node.value.elts]
            if 0 <= node.slice.value < len(items):
                return read(items[node.slice.value])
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
                if any(isinstance(t, (ast.Tuple, ast.List)) for t in targets):
                    values = unpack(node.value)
                else:
                    values = step(node.value, state, all(isinstance(t, (ast.Name, ast.Attribute)) for t in targets))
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
                for owner in owners:
                    cls = owner[1] if isinstance(owner, tuple) and owner[0] == "inst" else owner
                    if isinstance(cls, ast.ClassDef):
                        reached.update(state.get((cls, node.target.attr), empty))
            step(node.value, state)
            store(node.target)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                state[slot(item.asname or item.name.split(".")[0])] = empty
        elif isinstance(node, (ast.If, ast.IfExp)):
            step(node.test, state)
            paths = []
            for arm in (node.body, node.orelse):
                path = state.copy()
                if block(arm if isinstance(arm, list) else [arm], path):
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
            nonempty = not loop and literal_iter(node.iter)
            exits = []
            while True:
                path, back = state.copy(), []
                if not loop:
                    step(node.target, path)
                loops.append({ast.Break: exits, ast.Continue: back})
                if block(node.body, path):
                    back.append(path)
                loops.pop()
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
            infinite = loop and isinstance(node.test, ast.Constant) and node.test.value
            if not infinite and (back or not nonempty) and block(node.orelse, state):
                exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            # A handler cannot run before the first potentially raising operation.
            prefixes, normal, paths = [], state.copy(), []
            exits = returning.get(stack[-1], [])
            offset = len(exits)
            if block(node.body, normal, prefixes) and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers if prefixes else ():
                path = join(*prefixes)
                step(handler.type, path)
                if handler.name:
                    path[slot(handler.name)] = empty
                if block(handler.body, path):
                    if handler.name:
                        path[slot(handler.name)] = empty
                    paths.append(path)
            # A return does not leave the function until its finally suite runs.
            if node.finalbody and len(exits) > offset:
                deferred = exits[offset:]
                del exits[offset:]
                for path in deferred:
                    if block(node.finalbody, path):
                        exits.append(path)
            if not paths:
                block(node.finalbody, normal)
                return None
            merge(*paths)
            if not block(node.finalbody, state):
                return None
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths = []
            for case in node.cases:
                path = state.copy()
                step(case.pattern, path)
                step(case.guard, path)
                guard = case.guard
                known = guard is None or isinstance(guard, ast.Constant)
                succeeds = guard is None or not known or bool(guard.value)
                taken = path.copy()
                if succeeds and block(case.body, taken):
                    paths.append(taken)
                # Failed guards retain captures. Only a refutable pattern can
                # also reach the next arm without executing the guard.
                fallthrough = [] if irrefutable(case.pattern) else [state]
                if not known or not succeeds:
                    fallthrough.append(path)
                if not fallthrough:
                    break
                merge(*fallthrough)
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            step(node.generators[0].iter, state)
            path = state.copy()
            guaranteed = not isinstance(node, ast.GeneratorExp)
            for i, gen in enumerate(node.generators):
                guaranteed &= literal_iter(gen.iter) and all(
                    isinstance(cond, ast.Constant) and cond.value for cond in gen.ifs)
                if i:
                    step(gen.iter, path)
                step(gen.target, path)
                block(gen.ifs, path)
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
            if guaranteed:
                merge(path)
            else:
                merge(state, path)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                state[slot(node.name)] = empty
            if isinstance(node, ast.MatchMapping) and node.rest:
                state[slot(node.rest)] = empty
            if not block(ast.iter_child_nodes(node), state):
                return None
        return empty

    block(tree.body, {})
    while pending:
        fn, context = pending.pop()
        block([fn.body] if isinstance(fn, ast.Lambda) else fn.body, context)
    unused = [fn.name for fn in declarations if fn not in reached]
    check(not unused, f"unused Python function {unused}")


def python_controls(cases):
    source = Path(__file__).read_text()
    for name, site, indent in [("message", "def check(", ""), ("prod", "from math import " "comb, prod", ""),
                               ("n", "    n, d = " "inventory(files)", "    ")]:
        injected = source.replace(site, f"{indent}def {name}(): return 0\n" + site, 1)
        cases.append((python_inventory, (injected,), f"unused Python function ['{name}']"))
    dead = "def dead(): return 0\n"
    for body in [
        "dead = 1; dead", "dead, x = pair; dead", "dead: int = 1; dead", "del dead; dead",
        "def dead(): return 1\ndead()", "class dead: pass\ndead()", "import dead\ndead",
        "from math import prod as dead\ndead", "(dead := 1); dead", "with cm as dead: dead",
        "for dead in [1]: pass\ndead", "while True:\n    dead = 1\n    break\ndead",
        "def inner(x): return dead()\ninner(dead := 1)",
        "for dead in xs: dead", "while flag:\n    dead = 1\n    print(dead)",
        "if flag: dead = 1\nelse: dead = 2\ndead", "try: dead = 1\nexcept: dead = 2\ndead",
        "try: work()\nfinally: dead = 1\ndead", "try: work()\nexcept Exception as dead: print(dead)",
        "match x:\n    case 0: dead = 1\n    case _: dead = 2\ndead",
        "[(dead := i) for i in (0,)]\ndead", "{(dead := i) for i in [0] if True}\ndead",
        "{(dead := i): i for i in {0}}\ndead", "{i: (dead := i) for i in [*xs, 0]}\ndead",
        "match 0:\n    case dead if False: pass\n    case _: dead",
        "match 0:\n    case _ as dead if flag: pass\ndead",
        "match 0:\n    case (0 | _) as dead if False: pass\n    case _: dead",
        "try:\n    dead = 1\n    raise ValueError\nexcept ValueError:\n    dead",
        "x = 0\ntry:\n    dead = (x, [1])\n    work()\nexcept: dead",
        "def f(x):\n    global dead\n    try:\n        dead = x\n        raise ValueError\n    except: dead\nf(1)",
        "def reset():\n    global dead\n    dead = 0\nreset()\ndead",
        "def reset():\n    global dead\n    dead = 0\nr = reset\nr()\ndead",
        "def reset():\n    global dead\n    try: return\n    finally: dead = 0\nreset()\ndead",
        "def reset():\n    global dead\n    if flag: dead = 1; return\n    dead = 2\nr, = (reset,)\nr()\ndead",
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
    for assignment in ["D, = (C,)", "D, E = C, 1", "[D] = [C]", "(E, (D,)) = (1, (C,))",
                       "D = (C,)[0]", "C, D = 1, C"]:
        source = "class C:\n    def dead(self): pass\nold = C\n" + assignment + "\nD.dead = 1\nold.dead"
        cases.append((python_inventory, (source,), "unused Python function ['dead']"))
    for source in [
        "class C:\n    def dead(): pass\n    def dead(): pass\nC.dead()",
        "class C:\n    def dead(): pass\n    dead = 1\n    dead",
        "class C:\n    def dead(self): pass\nC.dead = 1\n_ = C.dead",
        "class C:\n    def dead(self): pass\nC.dead = 1\nC().dead()",
        "class C:\n    def dead(self): pass\nobj = C()\nC.dead = 1\nobj.dead()",
        "class C:\n    def dead(self): pass\nC()",
        "def dead(): pass\nclass C:\n    def reset(self):\n        global dead\n        dead = 0\nC().reset()\ndead",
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
        dead + "try:\n    work()\n    dead = 1\nexcept: dead()",
        dead + "[(dead := i) for i in ()]\ndead()", dead + "[(dead := i) for i in xs]\ndead()",
        dead + "[(dead := i) for i in (0,) if flag]\ndead()", dead + "((dead := i) for i in [0])\ndead()",
        dead + "[(dead := j) for i in [0] for j in xs]\ndead()",
        dead + "match x:\n    case [dead] if False: pass\n    case _: dead()",
        dead + "def reset():\n    global dead\n    if flag: return\n    dead = 0\nreset()\ndead()",
        dead + "def reset():\n    global dead\n    dead = 0\n    yield 1\nreset()\ndead()",
        dead + "def reset():\n    global dead\n    dead = 0\nr = reset\nif flag: r = other\nr()\ndead()",
        "class C:\n    def f(self): pass\nD, = (C,)\nD.f()",
        "class C:\n    def live(self): return 9\nC().live()",
        "class C:\n    def live(self): return 9\nobj = C()\nobj.live()",
        "class C:\n    def helper(self): return 1\n    def run(self): return self.helper()\nC().run()",
        "class C:\n    def __init__(self): self.helper()\n    def helper(self): return 1\nC()",
        "class C:\n    def live(self): return 9\nobj = C()\nobj.live = 1\n_ = C.live",
        "class C:\n    def __call__(self): return 9\nC()()",
        dead + "match x:\n    case 0: dead = 1\ndead()", dead + "with dead() as dead: pass",
        dead + "if flag:\n    def dead(): pass\ndead()", dead + "(dead := dead())",
        "import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())",
        "def helper(): return 1\nasync def f(x=helper): return x\nf()",
        "def helper(): return 1\nf = lambda x=helper: x\nf()",
        "def helper(): return 1\nasync def f(): return helper()\nf()",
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
    a, b = "Track91A.lean", "Track91B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track91"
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
        tests.append((a, quote + f"@[simp] public protected {kind} missing : 1 = 1 := rfl\n",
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
    for k in ["def", "lemma", "theorem", "abbrev", "structure", "inductive", "instance"]:
        tests.append((a, "unknown_mod " + k + " bad : Nat := 0", "unrecognized keyword"))
    for k in ["def", "private def", "@[inline] public\nnoncomputable def\n", "private abbrev"]:
        tests.append((a, k + " «dead» : Nat := dead", "unused declarations ['dead']"))
    decl = "private def dead := 0\n"
    for body in [
        "(h : True ∧ True) : True := by\n  rcases h with ⟨\n    dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => exact dead",
        "(h : True ∧ True) : True := by\n  cases h\n  case intro\n    dead _ => skip; exact dead",
        "(h : True ∧ True) : True := by\n  cases h with\n  | intro dead _ => skip; exact dead",
        "(h : True ∧ True) : True := by\n  cases h with\n  | intro dead _ => first | exact dead | trivial",
        "(h : True ∧ True) : True → True := by\n  cases h with\n  | intro dead _ => first | exact fun _ => dead",
        "(h : True ∧ True) : True := by\n  cases h with\n  | intro dead _ =>\n    first | exact dead | trivial",
        "(h : True ∧ True) : True := by\n  cases h with\n  | intro dead _ =>\n    trivial <|> exact dead",
        "(h : True ∧ True) : True := by\n  cases h with\n  | intro dead _ =>\n    try | exact dead",
        "(h : True ∧ True) : True := by\n  have h2@⟨dead, _⟩ := h\n  exact dead",
        "(h : True ∧ True) : True := by\n  let h2@⟨dead, _⟩ := h\n  exact dead",
        "(h : True ∧ True) : True := by\n  rcases h with h2@⟨dead, _⟩\n  exact dead",
        "(h : True ∧ True) : True := by\n  obtain h2@⟨dead, _⟩ := h\n  exact dead",
        "(h : True ∧ True) : True := match h with\n  | h2@⟨dead, _⟩ => dead",
        "(h : True ∧ True) : True := by\n  have dead@⟨_, _⟩ := h\n  exact dead.1",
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
        "(v : Box) := (fun v => v.dead) h",
        "(s : Box) (v : Other) := v.dead",
    ]:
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
                 "match x with | some dead => dead | none => dead",
                 "by\n  cases h with\n  | inl dead => first | exact dead | trivial\n  | inr h => exact dead",
                 "by\n  have h2@⟨dead, _⟩ := dead\n  exact dead",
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
    inventory({**fixture, AUDIT: fixture[AUDIT] + "/- nested /- comment -/ -/\n-- done"})
    inline = re.sub(r"private def cap := [^\n]*\n", "", fixture[AUDIT])
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track91.track91_master_capstone", inline)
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
                   "distinctNames.insert n", "env.checked.get.constants", "(← getRef).getTailPos?",
                   "(← getFileMap).source", "Parser.runParserCategory", "ledger.contains",
                   "distinctNames.size == 461", "roots.size == 461"]:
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
    for name in SIGNATURES:
        raw = (HERE / name).read_bytes()
        changed = raw.replace("p + q ≤ 71 *".encode(), "p + q ≤ 1 *".encode(), 1)
        cases.append((signature_blocks, (name, changed), "signature drift " + name))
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


def binary_rank(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def mask_checks():
    for r in range(65):
        ones = (1 << r) - 1
        rows = [ones ^ (1 << i) for i in range(r)]
        got = [0] * r
        for i in range(0, r-1, 2):
            tail = ones ^ ((1 << (i+2)) - 1)
            left, right = tail | 1 << i, tail | 1 << (i+1)
            for j in range(r):
                if left >> j & 1:
                    got[j] ^= right
                if right >> j & 1:
                    got[j] ^= left
        check(got == rows and binary_rank(rows) == 2*(r//2), "slot rank or decomposition")
    print("PASS mask matrices and GF(2) ranks through 64 slots")


def fmul(a, b):
    # Polynomial basis multiplication modulo X²+X+1.
    t = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return t ^ 7 if t & 4 else t


def spatial():
    # Each input wire carries the full 18-variable truth table as a bitset.
    all_lanes = (1 << (1 << 18)) - 1
    wires = [all_lanes ^ (all_lanes // (1 + (1 << (1 << i)))) for i in range(18)]
    sites = list(product(range(3), repeat=2))

    def index(u, v, t):
        return 6*u + 2*v + t

    def parity(items):
        v = 0
        for item in items:
            v ^= item
        return v

    def full(table):
        out = []
        for f, g in sites:
            coeff = [fmul(1 << t, 1 + (f*u + g*v) % 3)
                     for u, v in sites for t in (0, 1)]
            for bit in (1, 2):
                out.append(parity(x for x, c in zip(table, coeff, strict=True) if c & bit))
        return out

    # Build the exclusion products independently from the character computations.
    err = []
    for u, v in sites:
        for t in range(2):
            off = parity(wires[index(u, w, t)] for w in range(3) if w != v)
            up = parity(wires[index(w, v, t)] for w in range(3) if w != u)
            x = wires[index(u, v, t)]
            err.append((off & (up ^ x)) ^ (x & up))
    target, correction = full(wires), full(err)
    balls = [[sum(1 << i for i in s) for s in combinations(range(18), w)] for w in range(5)]
    for w, layer in enumerate(balls):
        for word in layer:
            check(sum(v >> word & 1 for v in err) <= w*(w-1), "error radius")
    # Above weight four the output has at most 18 bits.
    for radius, budget in [(2, 71), (3, 89)]:
        cost = [0, 0]

        def xor(*terms):
            cost[0] += max(len(terms)-1, 0)
            return parity(terms)

        def gate(a, b):
            cost[1] += 1
            return a & b

        def project(data):
            result = {}
            for axis, t in product(range(2), repeat=2):
                marginal = [xor(*(data[index(u, v, t)] for u, v in sites if (u, v)[axis] == i))
                            for i in range(3)]
                for f in range(3):
                    a, b = [xor(*(w for i, w in enumerate(marginal) if (1+i*f % 3) & mask))
                            for mask in (1, 2)]
                    result[axis, t, f] = (a, b, xor(a, b))
            return result

        def crossed(p, q):
            values = []
            for f, g in sites:
                pair = []
                for t in range(2):
                    a, b, c = [gate(u, v) for u, v in zip(p[0, t, f], q[1, t, g], strict=True)]
                    pair.extend([xor(a, b), xor(a, c)])
                values.extend([xor(pair[0], pair[3]), xor(*pair[1:])])
            return values

        base = project(wires)
        plant = crossed(base, base)
        check(all(u ^ v == w for u, v, w in zip(plant, correction, target, strict=True)),
              "spatial identity")
        left, right = [], []
        odd = unseen = all_lanes
        for x in wires:
            first = gate(x, unseen)
            unseen = xor(unseen, first)
            if radius == 2:
                left.append(first)
            else:
                left.append(gate(x, odd))
                right.append(xor(x, first))
                odd = xor(odd, x)
        a = project(left)
        b = project(right) if right else base
        out = [xor(*z) for z in zip(plant, crossed(a, b), crossed(b, a), strict=True)]
        bad = 0
        for x, y in zip(out, target, strict=True):
            bad |= x ^ y
        check(sum(cost) <= 9*budget, "charged budget")
        check(cost == ([363, 180] if radius == 2 else [459, 198]), "XOR/AND replay")
        check(all(not (bad >> i & 1) for layer in balls[:radius+1] for i in layer), "bit ball")
        witness = sum(1 << (2*i) for i in range(radius+1))
        check(bad >> witness & 1, "outside failure")
        count = sum(comb(18, w) for w in range(radius+1))
        print(f"PASS B{radius} all {count}, {cost[0]} XOR + {cost[1]} AND <= {budget}N, failure {witness:#x}")
    print("PASS N=9 spatial identity and radius all 262144 words")


def sampling():
    for k in range(1, 8):
        support = list(product((0, 1), repeat=k))
        check(len(support) == 2**k, "sharp support")
        for sign in (1, -1):
            for f in product(range(3), repeat=k):
                hit = 0
                for x in support:
                    hit ^= 1 + sign*sum(a*b for a, b in zip(x, f, strict=True)) % 3
                check(bool(hit) == all(f), "sampling threshold")
    print("PASS both Fourier signs, sharp witnesses in dimensions 1 through 7")


def copy_checks():
    for b in range(1, 65):
        for r, c in [(4, 5), (5, 6), (3, 4)]:
            check(sum(r+1 for _ in range(b)) == c*b, "copy lower")
            check(min((b-l)*c + l*(r+1) for l in range(b)) == c*b, "copy arithmetic")
        if b == 1:
            continue
        # Coordinate basis is the distinct cross monomials in the ANF.
        av = [(3 << (3*i)) | (2 << (3*((i+1) % b))) for i in range(b)]
        uz = [(4 << (3*i)) | (1 << (3*((i+1) % b))) for i in range(b)]
        names = {name: i for i, name in enumerate(av+uz)}
        history = []
        for u, v in zip(av, uz, strict=True):
            a, z = 1 << names[u], 1 << names[v]
            history.extend([a ^ z, z])
        check(binary_rank(history) == 2*b, "historical rank")
    for t, a, z, u, v in product(range(2), repeat=5):
        check(t ^ ((a ^ u) & (z ^ v)) ^ (a & v) ^ (u & (z ^ v)) == t ^ (a & z), "borrow")
    print("PASS 5b/6b/4b arithmetic through 64 copies, borrowing truth table and history ranks")


def packing():
    for word in range(65536):
        pos = [i for i in range(16) if word >> i & 1]
        for j in range(4):
            w = 1 << j
            dest = [(v & ~w) | (i & w) for i, v in enumerate(pos)]
            check(len(set(dest)) == len(pos), "rank switch")
            pos = dest
        check(pos == list(range(len(pos))), "compact")
    for D, K in [(8, 9), (12, 17), (20, 24)]:
        for s in range(1, K//4+1):
            for l in range(1, s+1):
                check((4*l)**(8*l)*K**(8*D-8*l) ==
                      prod(4*l if i < 8*l else K for i in range(8*D)), "trapping count")
    print("PASS rank routing all 65536 masks and labelled edge trap counts")


# Hash each fenced driver and output separately, including the final newline.
COMPONENTS = "c5294c52e78e79cfaf51bfb3baa2410c96dddacf508726246fd3fbe98b5dae02"
SIGNATURES = {
    "BRIEF.md": [
        "eb588e39d677df93c7b87cdc88b2fdc07036f45e4671d518c4178dceff3289e3",
        COMPONENTS,
        "2da38fbfae79dabfea63f929404622373e9b8cfadcfea599c734b904422261c3",
        "dcde93d686fe1cbdf2480e4286b5d9fd1449137ae37415462d7f7044150fa791",
    ],
    "PROOF_DRAFT.md": [COMPONENTS, "d80d571af8eb65b54e8c230b388464d6b19dd5a43c97cbbb0f82ba4599a999ab"],
}


def signature_blocks(name, raw):
    blocks = re.findall(rb"(?ms)^```(?:text|lean)\n(.*?)^```$", raw)
    check([sha256(b).hexdigest() for b in blocks] == SIGNATURES[name], "signature drift " + name)
    return raw.decode()


def signature_inventory(files):
    brief, draft = (signature_blocks(name, (HERE / name).read_bytes()) for name in SIGNATURES)
    leaves = re.findall(r"\(type_of%\s+@([\w.]+)\)", files[MASTER])
    calls = re.findall(r"(?m)^#check @RhoFloor\.Track91\.([\w.]+)$", brief)
    check(calls == leaves + [CAP], "signature commands")
    signature = r"(?m)^@?RhoFloor\.Track91\.([\w.]+) :"
    check(re.findall(signature, brief) == calls, "brief signature inventory")
    internals = [n for f in sorted(files) for n in
                 re.findall(r"(?m)^private theorem ([\w.]+)", clean(files[f]))]
    check(re.findall(signature, draft) == leaves + internals, "draft signature inventory")
    check("⋯" not in brief+draft and "[...]" not in brief+draft, "signature elision")
    print(f"PASS signatures {len(leaves)} public, {len(internals)} private, expanded capstone, 6/6 SHA-256 blocks")


def main():
    check(os.sched_getaffinity(0) == {0}, "run pinned to CPU 0")
    data = {name: (STAGE/name).read_bytes() for name in HASHES}
    provenance(data)
    files = {p.name: p.read_text() for p in [*FRONT.glob("Track91*.lean"), HERE/AUDIT]}
    for path in HERE.rglob("*"):
        if path.is_file():
            raw = path.read_text()
            check(len(raw.splitlines()) < 1500, "LOC " + path.name)
            check(URI not in raw.lower(), "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (20, 138, 103), "inventory totals")
    print(f"PASS CPU 0, hashes 2/2, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    signature_inventory(files)
    print(f"PASS {controls(files, data)} category-checked negative controls")
    spatial()
    mask_checks()
    sampling()
    copy_checks()
    packing()


if __name__ == "__main__":
    main()
