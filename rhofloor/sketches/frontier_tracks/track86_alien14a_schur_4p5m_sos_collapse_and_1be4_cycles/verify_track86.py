#!/usr/bin/env python3
"""Independent rational replays and a conservative source audit. No prover subprocess."""
import ast
from collections import Counter, namedtuple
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


def subblock_end(text, pos, strict_less=False, stops=(), start=None):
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
            if text.startswith(stops, i) or (not strict_less and (c == ";" or text.startswith(" in ", i))):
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
        if first and first[0] != "some" and m[1] != "obtain":
            ty = re.match(r"\s*:(?!=)\s*(" + NAME + ")", body[first.end():rhs])
            record(lo, first[0], ty[1] if ty else None, end, rhs)
            pattern(first.end(), hi, rhs)
        else:
            pattern(lo, hi, end, rhs)

    # Scan complete headers, allowing line breaks inside groups and indented
    # continuations. A sibling tactic or arm must not become part of a pattern.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        arrow = subblock_end(body, m.start(), stops=("=>", "|", ":="), start=m.end())
        if body.startswith("=>", arrow):
            end = subblock_end(body, m.start(), stops=("|",) if m[0] == "|" else (), start=arrow+2)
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
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track86."):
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
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track86\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track86\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in ["declRangeExt.find?", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected"]:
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
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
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

    def schedule(values, state):
        for fn in values:
            if isinstance(fn, ast.ClassDef):
                continue
            context = {k: v for k, v in state.items() if k[0] in stacks[fn] or isinstance(k[0], ast.ClassDef)}
            key = fn, frozenset(context.items())
            if key not in seen:
                seen.add(key)
                pending.append((fn, context))

    def join(*paths):
        result = {}
        for path in paths:
            for key, values in path.items():
                result[key] = result.get(key, empty) | values
        return result

    def block(items, state, prefixes=None):
        for item in items:
            result = step(item, state)
            if prefixes is not None:
                prefixes.update(join(prefixes, state))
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

        def store(target, values=empty):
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
            reached.update(values)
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
                return read(empty.union(*(state.get((cls, node.attr), empty) for cls in owners
                                          if isinstance(cls, ast.ClassDef))))
            store(node)
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            block([*node.args, *node.keywords], state)
            schedule(callee, state)  # arguments may update a captured cell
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
                reached.update(*(state.get((c, node.target.attr), empty) for c in owners if isinstance(c, ast.ClassDef)))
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
            nonempty = not loop and isinstance(node.iter, (ast.Tuple, ast.List, ast.Set)) and any(
                not isinstance(x, ast.Starred) for x in node.iter.elts)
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
            # Handlers may see bindings from any prefix of the protected block.
            prefixes, normal, paths = state.copy(), state.copy(), []
            if block(node.body, normal, prefixes) and block(node.orelse, normal):
                paths.append(normal)
            for handler in node.handlers:
                path = prefixes.copy()
                step(handler.type, path)
                if handler.name:
                    path[slot(handler.name)] = empty
                if block(handler.body, path):
                    if handler.name:
                        path[slot(handler.name)] = empty
                    paths.append(path)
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
                if block(case.body, path):
                    paths.append(path)
                if not case.guard and isinstance(case.pattern, ast.MatchAs) and not case.pattern.pattern:
                    break
            else:
                paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            step(node.generators[0].iter, state)
            path = state.copy()
            for i, gen in enumerate(node.generators):
                if i:
                    step(gen.iter, path)
                step(gen.target, path)
                block(gen.ifs, path)
            block([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], path)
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
    for name, site, indent in [("message", "def check(", ""), ("prod", "from math import " "ceil, prod", ""),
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
    for source in [
        "class C:\n    def dead(): pass\n    def dead(): pass\nC.dead()",
        "class C:\n    def dead(): pass\n    dead = 1\n    dead",
        "class C:\n    def dead(self): pass\nC.dead = 1\n_ = C.dead",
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
        dead + "match x:\n    case 0: dead = 1\ndead()", dead + "with dead() as dead: pass",
        dead + "if flag:\n    def dead(): pass\ndead()", dead + "(dead := dead())",
        "import asyncio\ndef dead(x=1): return x\n@dead\nasync def f(x=dead()): return x\nasyncio.run(f())",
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
    quote = "example : Char := '\"'\n"
    for kind in ("lemma", "theorem"):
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
    inline = re.sub(r"\bcap\b", "\x60RhoFloor.Track86.track86_master_capstone", inline)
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
                   "distinctNames.insert n", "env.checked.get.constants"]:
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
    for key in HASHES:
        cases.append((provenance, ({**data, key: data[key] + b"!"},), "Stage 1 hash"))
    for key, old, new, why in [
        ("Pairs", "9/50) (18/25", "9/50) (1/25", "cubic residual"),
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
    check([(i, t) for i, _, t, _, _ in specs] == [("3", "3"), ("4", "5"), ("4", "3"), ("5", "7"), ("6", "9")],
          "pair coverage")
    for i, aa, top, low, high in specs:
        a = F(aa)
        u, m, h = rates[i]
        check(min(a, u, h) > 0 and m < {"3": F(9, 2), "4": 8, "5": 12, "6": 18}[i]*u*h, "pair budget")
        if i == "6":
            check(m/(u*h) == F(500, 29), "five-tail ratio")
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
            check(len(path.read_text().splitlines()) < 1500, "LOC " + path.name)
            check(URI not in path.read_text().lower(), "URL " + path.name)
    python_inventory(Path(__file__).read_text())
    n, d = inventory(files)
    check((len(files), n, d) == (26, 107, 100), "inventory totals")
    print(f"PASS CPU 3, hashes 3/3, {len(files)-1} modules plus Audit, raw bans 0, unused Python functions 0")
    print(f"PASS {n} public components plus capstone, {d} non-entry definitions and abbreviations, unused 0")
    print(f"PASS {controls(files, data)} category-checked negative controls")
    schur(envelopes(files))
    print("PASS 16 endpoint cubics with and without mesh, Schur ranks 2/4/6, 3 exact signed passes")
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
