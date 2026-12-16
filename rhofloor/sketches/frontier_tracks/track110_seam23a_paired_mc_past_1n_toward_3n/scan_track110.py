"""Bounded lexical and AST checks for Track 110, adapted from Tracks 105–108.

Input is trusted project syntax, never executed for analysis. See BRIEF.md for limits.
"""
import ast
import builtins
import operator as op
import re
from collections import Counter, namedtuple
from functools import lru_cache, reduce
from itertools import product
from textwrap import indent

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
CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|[^xuU\n]))'")

@lru_cache(maxsize=384)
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
            elif pair == "''":  # Lean set image notation
                pos += 2
                continue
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
COMMAND = re.compile(r"\b(theorem|lemma|def|abbrev|opaque|structure|inductive|instance)\b")
LIB = "RhoFloor/Frontier/"
SKETCH = "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/"
MASTER, AUDIT = LIB + "Track110.lean", SKETCH + "Audit.lean"
PRE, CAP = "RhoFloor.Track110", "track110_master_capstone"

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

DELIMITER = re.compile(r"«[^»]*»|:=|=>|<;>|\|\|| in |\b(?:where|if|then|else|match)\b|[({\[⦃⟨)}\]⦄⟩:←|↦∀∃∑∏,;\n]")

@lru_cache(maxsize=384)
def head_end(text):
    return subblock_end(text, 0, head=True)
def subblock_end(text, pos, strict_less=False, stops=(), start=None, term=False, head=False, arm=False, separators=None):
    """Track brackets for all scopes, nested branches for terms and indentation for tactics."""
    line = text[text.rfind("\n", 0, pos)+1:pos]
    indent = len(line) - len(line.lstrip())
    if not strict_less and re.match(r"(?:let|have)\b", text[pos:]):
        indent = len(line)
    depth = nested = quantifiers = 0
    matches = []
    for token in DELIMITER.finditer(text, pos if start is None else start):
        i, c = token.start(), token[0]
        if c in OPEN: depth += 1
        elif c in CLOSE:
            if not depth: return i
            depth -= 1
        elif not depth:
            if head:
                if c in (":", ":=", "←", "|", "where"): return i
                continue
            if (term or arm) and c in ("if", "then", "else"):
                if not nested and c != "if": return i
                nested += (c == "if") - (c == "else")
            # A whole success arm runs up to its matching else regardless of layout.
            # Local declarations inside it still respect their own indentation.
            if nested or (arm and not strict_less): continue
            # Only a let/have introduced inside this arm can consume its semicolon.
            if c == ";" and separators is not None and separators.get(i, -1) < pos:
                return i
            # A nested match owns its first bar and subsequent bars at that
            # column. A dedent returns to the enclosing alternatives.
            if c == "match": matches.append(None)
            elif c == "|" and matches:
                prefix = text[text.rfind("\n", 0, i)+1:i]
                if matches[-1] is None: matches[-1] = len(prefix)
                elif not prefix.strip():
                    while matches and matches[-1] is not None and len(prefix) < matches[-1]:
                        matches.pop()
                if matches: continue
            quantifiers += term and c in "∀∃∑∏"
            if c == "," and quantifiers:
                quantifiers -= 1
                continue
            if c in stops or (term and c in (":=", "|")) or (not strict_less and c in (";", " in ")):
                return i
            if c == "\n":
                line = text[i+1:].split("\n", 1)[0]
                following = len(line) - len(line.lstrip())
                if re.search(r"(?:[=+*/∧∨↔→≤≥≠⊔⊓∈∉<>-]|&&|\|\|)\s*$", text[:i]) or re.match(
                        r"\s*(?:[=+*/∧∨↔→≤≥≠⊔⊓∈∉<>-]|&&|\|\|)", line):
                    continue
                if term:
                    if following <= indent and re.match(r"\s*(?:exact|have|apply|refine|return)\b", line):
                        return i
                elif line.strip() and following <= indent:
                    if following == indent and (strict_less or re.match(r"\s*(?:↦|=>|then\b|else\b)", line)
                            or re.search(r"(?:[↦,λ]|=>|:=|\b(?:fun|then|else|let))\s*$", text[:i])):
                        continue
                    return i
    return len(text)
def binders(body, prior):
    """Each binding has a start, a scope end and an optional known receiver type."""
    events = [(-1, len(body), var, ty) for var, ty in prior.items()]
    sites, arms, separators = set(), [], {}
    # A where block uses the first field's indentation at its own bracket depth.
    brackets = [(None, None)]
    for token in DELIMITER.finditer(body):
        c, i = token[0], token.start()
        opener, column = brackets[-1]
        if c in OPEN: brackets.append((c, None))
        elif c in CLOSE and opener: brackets.pop()
        elif c == "where":
            first = re.compile(r"where\s*").match(body, i).end()
            brackets[-1] = opener, first - body.rfind("\n", 0, first) - 1
        elif c == ":=" and (opener or column is not None):
            label = re.search(r"(?m)(^|[({,;]|\bwith|\bwhere)\s*(" + NAME + r")\s*\Z", body[:i])
            if not label: continue
            pos = label.start(2)
            field = column is not None and (label[1] in ("where", ",", ";") or
                    not label[1] and pos - body.rfind("\n", 0, pos) - 1 == column)
            if field or opener == "{" or label[1] == "(": sites.add(pos)
    def record(pos, name, ty, end, start=None):
        if name != "_" and name not in KEYWORDS:
            sites.add(pos)
            events.append((pos if start is None else start, end, name, ty))
    def pattern(lo, hi, end, start=None):
        # Types on pattern groups do not propagate to their components.
        i = lo
        if ctor := re.compile(r"\." + NAME).match(body, i, hi):
            i = ctor.end()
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
        if m[1] == "let" and re.search(r"\bif\s+$", body[:m.start()]):
            # A pattern binding scopes over the success branch alone.
            sep = subblock_end(body, lo, term=True)
            branch = subblock_end(body, sep+2, term=True)
            if body.startswith("then", branch):
                end = subblock_end(body, branch+4, arm=True)
                pattern(lo, sep, end, branch+4)
                continue
        end = subblock_end(body, m.start(), True, arm=True)
        rhs = subblock_end(body, m.start())
        if body.startswith(";", rhs): separators[rhs] = m.start()
        hi = lo + head_end(body[lo:rhs])
        first = re.compile(IDENT).match(body, lo, hi)
        if first and first[0] != "some" and m[1] != "obtain":
            ty = re.match(r"\s*:(?!=)\s*(" + NAME + ")", body[first.end():rhs])
            record(lo, first[0], ty[1] if ty else None, end, rhs)
            pattern(first.end(), hi, rhs)
        else:
            pattern(lo, hi, end, rhs)
    arrows = ("=>", "↦")
    # Stop at sibling tactics or arms, respecting nested headers.
    for m in re.finditer(r"(?:\bfun\b|λ|\bcase\s+\.?" + NAME + r"|\|)", body):
        term = m[0] in ("fun", "λ")
        arrow = subblock_end(body, m.start(), stops=(*arrows, "|", ":="), start=m.end(), term=term)
        if body.startswith(arrows, arrow):
            start = arrow + (1 if body[arrow] == "↦" else 2)
            end = subblock_end(body, m.start(), strict_less=m[0] == "|",
                               stops=("|", ",") if term else ("|",), start=start, term=term,
                               separators=separators if m[0] == "|" else None)
            if m[0] == "|": arms.append((start, end))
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
    ):
        for m in re.finditer(pat, body):
            pattern(m.start(1), m.end(1), subblock_end(body, m.start(), True))
    for m in re.finditer(r"[∀∃∑∏]!?\s*", body):
        comma = subblock_end(body, m.end(), stops=(",",), term=True)
        if body.startswith(",", comma):
            hi = re.compile(r"[∈≤≥<>]").search(body, m.end(), comma)
            end = subblock_end(body, m.start(), start=comma+1, stops=(",",), term=True)
            pattern(m.end(), hi.start() if hi else comma, end)
    # Locals introduced inside an alternative cannot escape to its sibling.
    for lo, hi in arms:
        events = [(start, min(end, hi) if lo <= start < hi else end, name, ty)
                  for start, end, name, ty in events]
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
        imports[file] = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track110\w*)\b", text))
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
            name = LIB + todo.pop() + ".lean"
            check(name in imports and name != file, "import DAG")
            if name not in seen:
                seen.add(name)
                todo.extend(imports[name])
        visible[file] = seen
    return entries, fields, visible

Binding = namedtuple("Binding", "index name kind signature")

def references(ns, kind, part, prior, available, fields):
    # Indented #live and #(…) can be cardinalities inside a declaration.
    body = re.split(r"(?m)^(?:#\w+|[ \t]*(?:variable|omit|section|end|namespace|run_cmd|"
                    r"#(?:check|eval|print|reduce|guard|guard_msgs|synth|check_failure|exit))\b)", part, maxsplit=1)[0]
    events, sites = binders(body, prior)
    parts = ns.split(".") if ns else []
    prefixes = [".".join(parts[:i]) + "." for i in range(len(parts), 0, -1)] + [""]
    def resolve(name):
        for prefix in ("_root_." + PRE + ".", PRE + ".", "Track110."):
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
        if pos in sites or left.endswith(("`", "+↓")) or re.match(r"\s*←", right):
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
    # Local declarations shadow imports. Search inner namespaces first.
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
                   "signatures true", "pp.explicit true", "hash raw == explicitHash", "signatures false", "Meta.isDefEq", "pf.isConstOf", "getProjectionFnInfo?",
                   "getUsedConstants", "importAll := true", "level := .private", "trustLevel := 0",
                   "todo.pop", "isPrivateName", "readDir", "usedDefinitions env distinctNames",
                   "usedDefinitions env (Std.HashSet.ofList locals)", "env.checked.get.constants", ".opaqueInfo",
                   "distinctNames.insert n", "declRangeExt.find? env n", "seen.contains n",
                   "dependencies env roots", "isGeneratedHelper", "leaves expected",
                   "moduleSizes.size", "row == (m,", "distinctNames.size == 500", "roots.size == 500", "unless seen.contains n",
                   "hash canonical == stamp", "afterMain.pos == pos", "(← getRef).getTailPos?", "(← getFileMap).source", "Parser.runParserCategory env"]

def inventory(files):
    entries, fields, visible = parse(files)
    public = [(file, name) for file, _, name, hidden, kind, _, _ in entries if kind in ("theorem", "lemma") and not hidden]
    names = [name for file, name in public if file != MASTER]
    check([name for file, name in public if file == MASTER] == [CAP], "capstone declaration")
    cap = flatten(strip_attrs(clean(files[MASTER])))
    modules = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track110\w+)", cap)
    check([LIB + m + ".lean" for m in modules] == sorted(set(files) - {MASTER, AUDIT}), "import coverage")
    check(names and len(names) == len(set(names)), "duplicate theorem")
    head = r"\btheorem\s+" + CAP + r"\s*:\s*"
    claims = r"\s*∧\s*".join(r"\(type_of%\s+@" + re.escape(n) + r"\)" for n in names)
    proofs = r"\s*,\s*".join("@" + re.escape(n) for n in names)
    check(re.search(head + claims + r"\s*:=\s*⟨\s*" + proofs + r"\s*⟩\s*end RhoFloor\.Track110\s*$", cap),
          "public proof coverage")
    audit = clean(files[AUDIT], mark_literals=True)
    for marker in AUDIT_MARKERS:
        check(marker in audit, "audit missing " + marker)
    tail = "usedDefinitions env (Std.HashSet.ofList locals) `main"
    check(audit.count("run_cmd do") == 1 and audit.count("Parser.parseCommand input") == 2
          and re.search(r"\{ env := env \}\s+run_cmd do", audit) and "input.atEnd state.pos" in audit
          and audit.count(tail) == 1 and tail + "\n  let mods ← moduleList" in audit
          and audit.rstrip().endswith("fileMap := default } { env := env }"), "audit final command")
    return len(names), check_defs(entries, fields, visible)

def python_inventory(source):
    """Determine lexical scopes first, then follow reaching definitions in evaluation order."""
    return analyze_tree(ast.parse(source))

def analyze_tree(tree):
    functions = (ast.FunctionDef, ast.AsyncFunctionDef)
    comps = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    local, glob, nonlocal_names = {}, {}, {}
    declarations, stacks, headers, generators = [], {}, {}, set()
    def scope(key, names=()):
        local[key], glob[key], nonlocal_names[key] = set(names), set(), set()
        return key
    def visit(node, stack):
        stacks[node], current, bound = stack, stack[-1], local[stack[-1]]
        if isinstance(node, (ast.Yield, ast.YieldFrom)): generators.add(current)
        def walk(items, context=stack):
            for child in filter(None, items):
                if node in headers and context[-1] is not node: headers[node].append(child)
                visit(child, context)
        if isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            headers[node] = []
            if isinstance(node, functions): declarations.append(node)
            if not isinstance(node, ast.Lambda):
                bound.add(node.name.id if isinstance(node, ast.TypeAlias) else node.name)
                walk(getattr(node, "decorator_list", ()))
            # PEP 695 names cover bounds, defaults, annotations and body, excluding decorators.
            outer = stack
            if params := getattr(node, "type_params", ()):
                outer += (scope(("type", node), (p.name for p in params)),)
                for param in params: walk(ast.iter_child_nodes(param), outer)
            if isinstance(node, ast.TypeAlias):
                walk([node.value], outer)
                return
            inner = outer + (scope(node),)
            if isinstance(node, ast.ClassDef):
                walk((*node.bases, *node.keywords), outer)
            else:
                args = node.args
                params = [p for p in ast.iter_child_nodes(args) if isinstance(p, ast.arg)]
                local[node].update(p.arg for p in params)
                walk((p.annotation for p in params), outer)
                walk((*args.defaults, *args.kw_defaults, getattr(node, "returns", None)), outer)
            walk([node.body] if isinstance(node, ast.Lambda) else node.body, inner)
            return
        if isinstance(node, comps):
            inner = stack + (scope(node),)
            for i, gen in enumerate(node.generators):
                walk([gen.iter], inner if i else stack)
                walk((gen.target, *gen.ifs), inner)
            walk([node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt], inner)
            return
        if isinstance(node, ast.NamedExpr):
            dest = next(s for s in reversed(stack) if not isinstance(s, comps))
            stacks[node.target] = stack[:stack.index(dest)+1]
            local[dest].add(node.target.id)
            walk([node.value])
            return
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
            bound.add(node.id)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            (glob if isinstance(node, ast.Global) else nonlocal_names)[current].update(node.names)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            bound.update(a.asname or a.name.split(".")[0] for a in node.names)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
            bound.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest: bound.add(node.rest)
        walk(ast.iter_child_nodes(node))
    def resolve(stack, name):
        for s in reversed(stack):
            if isinstance(s, ast.ClassDef) and s is not stack[-1] and not isinstance(stack[-1], tuple):
                continue
            if name in glob[s] or name in local[s] and name not in nonlocal_names[s]:
                return tree if name in glob[s] else s
        return None
    visit(tree, (scope(tree),))
    # Propagate each transfer through intervening finally blocks.
    reached, active, pending, binding = set(), set(), set(), {}
    cache, transfers = {}, []
    unknown, absent = frozenset([None]), object()
    descriptors = {k: frozenset([k]) for k in ("classmethod", "staticmethod")}
    builtin_values = {k: frozenset([("builtin", k)]) for k, v in vars(builtins).items() if callable(v)} | descriptors
    builtins_only = frozenset().union(*builtin_values.values())
    def join(*paths):
        return {key: frozenset().union(*(p.get(key, {absent} if isinstance(key[0], (tuple, ast.ClassDef)) else unknown) for p in paths))
                for key in set().union(*paths)}
    def take(start):
        result = transfers[start:]
        del transfers[start:]
        return result
    operators = {ast.Not: op.not_, ast.UAdd: op.pos, ast.USub: op.neg, ast.Invert: op.invert,
                 ast.Add: op.add, ast.Sub: op.sub, ast.Mult: op.mul, ast.Div: op.truediv, ast.FloorDiv: op.floordiv,
                 ast.Mod: op.mod, ast.Pow: op.pow, ast.LShift: op.lshift, ast.RShift: op.rshift, ast.BitOr: op.or_,
                 ast.BitAnd: op.and_, ast.BitXor: op.xor, ast.Eq: op.eq, ast.NotEq: op.ne, ast.Lt: op.lt,
                 ast.LtE: op.le, ast.Gt: op.gt, ast.GtE: op.ge, ast.Is: op.is_, ast.IsNot: op.is_not,
                 ast.In: lambda a, b: a in b, ast.NotIn: lambda a, b: a not in b}
    def binary(kind, a, b):
        if absent in (a, b) or isinstance(kind, ast.Mod) and isinstance(a, (str, bytes)): return absent
        if isinstance(kind, (ast.Pow, ast.LShift)) and b > 1024: return absent
        if isinstance(kind, ast.Add) and isinstance(a, (str, bytes, tuple, list)) and len(a)+len(b) > 4096: return absent
        if isinstance(kind, ast.Mult) and any(isinstance(v, (str, bytes, tuple, list)) for v in (a, b)):
            seq, n = (b, a) if isinstance(a, int) else (a, b)
            if not isinstance(n, int) or len(seq)*n > 4096: return absent
        value = operators[type(kind)](a, b)
        return absent if isinstance(value, int) and value.bit_length() > 65536 else value
    @lru_cache(None)
    def constant(x):
        # Only built-in literals and primitive operations. Never execute candidate code.
        try:
            if isinstance(x, ast.Constant): return x.value
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and not x.keywords:
                if x.func.id in ("range", "slice") and resolve(stacks[x], x.func.id) is None:
                    args = list(map(constant, x.args))
                    if all(a is None or isinstance(a, int) for a in args):
                        return (range if x.func.id == "range" else slice)(*args)
            if isinstance(x, ast.Slice):
                parts = [constant(p) if p else None for p in (x.lower, x.upper, x.step)]
                return slice(*parts) if all(p is None or isinstance(p, int) for p in parts) else absent
            if isinstance(x, ast.Subscript): return constant(x.value)[constant(x.slice)]
            if isinstance(x, ast.BoolOp):
                for part in x.values:
                    value = constant(part)
                    if value is absent or bool(value) == isinstance(x.op, ast.Or) or part is x.values[-1]:
                        return value
            if isinstance(x, ast.IfExp):
                if (test := truth(x.test)) is not None: return constant(x.body if test else x.orelse)
                a, b = constant(x.body), constant(x.orelse)
                return a if type(a) is type(b) and a == b else absent
            if isinstance(x, ast.UnaryOp) and (a := constant(x.operand)) is not absent:
                return operators[type(x.op)](a)
            if isinstance(x, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
                items = [constant(e) for e in ast.iter_child_nodes(x) if isinstance(e, ast.expr)]
                if absent in items: return absent
                if isinstance(x, ast.Dict):
                    return absent if None in x.keys else dict(zip(items[:len(x.keys)], items[len(x.keys):]))
                return {ast.Tuple: tuple, ast.List: list, ast.Set: set}[type(x)](items)
            if isinstance(x, ast.BinOp): return binary(x.op, constant(x.left), constant(x.right))
            if isinstance(x, ast.Compare):
                a = constant(x.left)
                for kind, part in zip(x.ops, x.comparators):
                    if a is absent or (b := constant(part)) is absent: return absent
                    if not operators[type(kind)](a, b): return False
                    a = b
                return True
        except (ArithmeticError, ValueError, TypeError, LookupError): pass
        return absent
    sequences = ("seq", "list")
    mutable_kinds = ("list", "set", "dict", "nonempty")
    containers = ("seq", "mutator", *mutable_kinds)
    truth_kinds = (*containers, "index", "truth", "bound", "closure", "decorated", "builtin")
    def truth(expr, values=unknown):
        if (value := constant(expr)) is not absent: return bool(value)
        if isinstance(expr, ast.BoolOp):
            stop = isinstance(expr.op, ast.Or)
            if any(truth(e) is stop for e in expr.values): return stop
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not) and (t := truth(expr.operand)) is not None:
            return not t
        if isinstance(expr, ast.IfExp) and (t := truth(expr.body)) is not None and t == truth(expr.orelse):
            return t
        if isinstance(expr, (ast.List, ast.Set, ast.Tuple)) and any(not isinstance(e, ast.Starred) for e in expr.elts):
            return True
        tests = {v if isinstance(v, bool) else True if isinstance(v, (*functions, ast.ClassDef, ast.Lambda))
                 else bool(v[1]) if isinstance(v, tuple) and v[0] in truth_kinds
                 else None for v in values}
        return tests.pop() if len(tests) == 1 else None
    def flag_key(stmt):
        test = stmt.test if isinstance(stmt, ast.If) else None
        while isinstance(test, (ast.UnaryOp, ast.BoolOp)):
            if isinstance(test, ast.UnaryOp):
                if not isinstance(test.op, ast.Not): return
                test = test.operand
            else:
                parts = [x for x in test.values if truth(x) is not isinstance(test.op, ast.And)]
                if len(parts) != 1: return
                test = parts[0]
        if isinstance(test, ast.Name): return resolve(stacks[test], test.id), test.id
    def block(items, state, errors=None):
        items = list(items)
        for i, item in enumerate(items):
            # Split a repeated flag before the first test. Normal stores invalidate the
            # assumption, and correlated writes stay together through the rest of the block.
            key = flag_key(item)
            flags = state.get(key, unknown)
            if key and flags <= {None, True, False} and truth(None, flags) is None and any(
                    flag_key(t) == key for t in items[i+1:]):
                paths = [state | {key: frozenset([("truth", b) if None in flags else b])} for b in (True, False)]
                paths = [p for p in paths if block(items[i:], p, errors)]
                state.update(join(*paths))
                return bool(paths)
            if errors is not None:
                pure = isinstance(item, (ast.Pass, ast.Global, ast.Nonlocal, ast.Break, ast.Continue))
                pure |= isinstance(item, ast.Return) and (item.value is None or constant(item.value) is not absent)
                pure |= isinstance(item, ast.Assign) and constant(item.value) is not absent and all(
                    isinstance(t, ast.Name) for t in item.targets)
                if not pure: errors.append(state.copy())
            if step(item, state) is None: return False
            if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                transfers.append((type(item), state.copy()))
                return False
        return True
    def linearizations(cls, header, state):
        # C3 merges the ordered parent MROs and the direct base list. Keep
        # alternatives distinct when a base expression has multiple possible values.
        for bases in product(*(header[b] for b in cls.bases)):
            for rows in product(*(state.get((b, None), ((b,),)) for b in bases)):
                order, tails = [cls], [*rows, bases]
                while any(tails):
                    head = next((r[0] for r in tails if r and all(r[0] not in t[1:] for t in tails if t)), absent)
                    if head is absent: break
                    order.append(head)
                    tails = [t[1:] if t[0] is head else t for t in tails if t]
                else: yield tuple(order)
    mutators = set(("append extend insert pop remove clear sort reverse add update discard setdefault popitem "
                    "difference_update intersection_update symmetric_difference_update __setitem__ __delitem__ "
                    "__iadd__ __imul__ __ior__ __iand__ __isub__ __ixor__").split())
    def attribute(owner, name, state):
        if isinstance(owner, tuple) and owner[0] in mutable_kinds and name in mutators:
            return frozenset([("mutator", owner, owner[2])])
        if owner == "builtins": return builtin_values.get(name, unknown)
        parent = isinstance(owner, tuple) and owner[0] == "super"
        receiver = owner[2] if parent else owner
        instance = isinstance(receiver, tuple) and receiver[0] == "inst"
        cls = receiver[1] if instance else receiver
        if not isinstance(cls, ast.ClassDef): return unknown
        methods = set()
        for order in state.get((cls, None), ()):
            if not order or parent and owner[1] not in order: continue
            start = order.index(owner[1])+1 if parent else 0
            values = set()
            for c in order[start:]:
                found = state.get((c, name), {absent})
                values.update(found - {absent})
                if absent not in found: break
            for fn in values:
                kind = binding.get(fn)
                target = cls if kind == "class" else receiver if instance and kind == "instance" else None
                methods.add(("bound", fn, target) if target else fn)
        shadow = state.get((owner, name), {absent}) if instance and not parent else {absent}
        return frozenset(shadow - {absent} | (methods if absent in shadow else set())) or unknown
    mutable_sites = set()
    def sites_of(values):
        return frozenset().union(*(v[2] for v in values if isinstance(v, tuple) and v[0] in (*containers, "await")))
    def forget(state, *groups):
        # Aliases and enclosing containers retain the allocation sites of their contents.
        changed = mutable_sites & sites_of(v for group in groups for v in group)
        if changed:
            for key, values in state.items():
                if changed.intersection(sites_of(values)): state[key] = unknown
    def pack(kind, site, items):
        # Widen recursive containers at their construction site to keep loops finite.
        groups = dict(items).values() if kind == "dict" else (items,) if kind == "await" else items
        sites = sites_of(v for group in groups for v in group)
        if kind in mutable_kinds: mutable_sites.add(site)
        return unknown if site in sites else frozenset([(kind, items, sites | {site})])
    def invoke(values, state, site=None, args=(), keywords=()):
        paths, results = [], set()
        for value in values:
            path = state.copy()
            paths.append(path)
            if isinstance(value, tuple) and value[0] == "mutator":
                forget(path, (value[1],))
            elif isinstance(value, ast.ClassDef):
                inst = ("inst", value, site)
                invoke(attribute(value, "__new__", path), path)
                invoke(attribute(inst, "__init__", path), path, site, args, keywords)
                results.add(inst)
            elif isinstance(value, tuple) and value[0] == "inst":
                results.update(invoke(attribute(value, "__call__", path), path, site, args, keywords))
            else:
                bound = isinstance(value, tuple) and value[0] == "bound"
                actual = (frozenset([value[2]]), *args) if bound else args
                fn = value[1] if bound else value
                if isinstance(fn, tuple) and fn[0] == "decorated":
                    # Reading the declared name uses it, but only its replacement runs.
                    reached.add(fn[1])
                    results.update(invoke(fn[2], path, site, actual, keywords))
                    continue
                captured = ()
                if isinstance(fn, tuple) and fn[0] == "closure":
                    _, fn, captured = fn
                if not isinstance(fn, (*functions, ast.Lambda)) or (fn, captured) in active: continue
                reached.add(fn)
                context = {k: v for k, v in state.items() if k[0] in stacks[fn] or isinstance(k[0], (ast.ClassDef, tuple))}
                context.update(captured)
                params, named = fn.args, dict(keywords)
                positional = params.posonlyargs + params.args
                for i, p in enumerate(positional + params.kwonlyargs):
                    default = state.get((("defaults", fn), p.arg), unknown)
                    context[fn, p.arg] = actual[i] if i < min(len(actual), len(positional)) else named.pop(p.arg, default)
                if params.vararg:
                    context[fn, params.vararg.arg] = pack("seq", params.vararg, tuple(actual[len(positional):]))
                if params.kwarg:
                    context[fn, params.kwarg.arg] = pack("dict", params.kwarg, tuple(named.items()))
                key = fn, frozenset(context.items()), bool(pending)
                if key not in cache:
                    active.add((fn, captured))
                    start = len(transfers)
                    if isinstance(fn, ast.Lambda): context[fn, None] = step(fn.body, context, alias=bool(pending))
                    normal = isinstance(fn, ast.Lambda) or block(fn.body, context)
                    exits = [p for kind, p in take(start) if kind is ast.Return]
                    if normal: exits.append(context)
                    active.remove((fn, captured))
                    out = join(*exits)
                    result = out.get((fn, None), unknown)
                    if pending:
                        # A returned wrapper may close over the previous callable.
                        # Delay its body until it survives the whole decorator chain.
                        cells = frozenset((k, v) for k, v in out.items() if k[0] is fn and k[1] is not None)
                        result = frozenset(("closure", v, cells) if isinstance(v, (*functions, ast.Lambda))
                                           and fn in stacks[v] else v for v in result)
                    effects = {k: v for k, v in out.items() if k[0] is not fn}
                    for k, _ in captured: effects.pop(k, None)
                    cache[key] = effects, result
                effects, result = cache[key]
                if fn not in generators:
                    asynchronous = isinstance(fn, ast.AsyncFunctionDef)
                    results.update(pack("await", fn, result) if asynchronous else result)
                    if not asynchronous and (fn in binding or isinstance(fn, ast.Lambda)): path.update(effects)
        state.update(join(*paths))
        return frozenset(results) or unknown
    def element(values, i):
        result = set()
        for v in values:
            if isinstance(v, tuple) and v[0] in sequences and isinstance(i, slice) and i.step != 0:
                result.add((v[0], v[1][i], v[2]))
            elif isinstance(v, tuple) and v[0] in sequences and isinstance(i, int) and -len(v[1]) <= i < len(v[1]):
                result.update(v[1][i])
            elif isinstance(v, tuple) and v[0] == "dict" and i is not absent:
                result.update(dict(v[1]).get(i, unknown))
            else: result.update(unknown)
        return frozenset(result)
    def matches(pat, value):
        if isinstance(pat, ast.MatchAs): return True if pat.pattern is None else matches(pat.pattern, value)
        if isinstance(pat, ast.MatchOr):
            options = {matches(p, value) for p in pat.patterns}
            return True if True in options else None if None in options else False
        if value is not absent:
            if isinstance(pat, ast.MatchSequence):
                if not isinstance(value, (tuple, list, range)): return False
                pats = pat.patterns
                star = next((i for i,p in enumerate(pats) if isinstance(p, ast.MatchStar)), None)
                gap = len(value) - len(pats)
                if gap < -1 or star is None and gap: return False
                parts = {matches(p, value[i if star is None or i < star else i+gap])
                         for i,p in enumerate(pats) if i != star}
                return False if False in parts else None if None in parts else True
            if isinstance(pat, ast.MatchSingleton): return value is pat.value
            if isinstance(pat, ast.MatchValue) and (literal := constant(pat.value)) is not absent:
                return value == literal
    def scalar(value):
        # A known truth value need not be a Boolean comparison operand.
        if isinstance(value, (bool, *functions, ast.ClassDef, ast.Lambda)): return frozenset([value])
        if value is None or type(value) in (int, float, slice, str, bytes): return frozenset([("index", value)])
        return frozenset([("truth", bool(value))])
    def atom(v):
        if isinstance(v, (bool, *functions, ast.ClassDef, ast.Lambda)): return v
        return v[1] if isinstance(v, tuple) and v[0] == "index" else absent
    def key_of(v):
        if isinstance(v, tuple) and v[0] == "seq":
            parts = tuple(key_of(next(iter(item))) if len(item) == 1 else absent for item in v[1])
            return absent if absent in parts else parts
        return atom(v)
    def collection(node, rows):
        # Keep iteration keys distinct from subscript values. Later equal keys
        # overwrite the value without changing the first key's position.
        mapping = isinstance(node, (ast.Dict, ast.DictComp))
        items = {}
        for keys, value in rows:
            key = key_of(next(iter(keys))) if len(keys) == 1 else absent
            if key is absent:
                if len(rows) == 1: return pack("set", node, (keys,))
                return pack("nonempty", node, (unknown,))
            items[key] = value
        if mapping: return pack("dict", node, tuple(items.items()))
        return pack("set", node, tuple(map(scalar, set(items))))
    def condition(expr, state):
        # Evaluate explicit calls, but testing a callable never runs its body.
        return truth(expr, step(expr, state, alias=True))
    def iteration_info(expr, state):
        """Return known nonemptiness, bounded elements, and a fallback element."""
        values = step(expr, state)
        v = next(iter(values)) if len(values) == 1 else None
        if isinstance(v, tuple) and v[0] in (*sequences, "set", "dict"):
            items = tuple(scalar(k) for k, _ in v[1]) if v[0] == "dict" else v[1]
            if len(items) <= 256: return bool(items), items, unknown
            return True, None, frozenset().union(*items)
        if isinstance(r := constant(expr), (range, str, bytes)) and not r[256:]:
            return bool(r), tuple(map(scalar, r)), unknown
        return truth(expr, values), None, unknown
    def step(node, state, alias=False):
        if node is None: return unknown
        stack = stacks[node]
        def slot(name): return resolve(stack, name), name
        def store(target, values=unknown, state=state):
            if isinstance(target, ast.Name):
                state[resolve(stacks[target], target.id), target.id] = values
            elif isinstance(target, (ast.Tuple, ast.List)):
                offset = 0
                for i, child in enumerate(target.elts):
                    if isinstance(child, ast.Starred):
                        offset = len(target.elts)
                        store(child.value, element(values, slice(i, i+1-offset or None)), state)
                    else: store(child, element(values, i-offset), state)
            elif isinstance(target, ast.Attribute):
                owners = step(target.value, state)
                if None in owners: forget(state, values)
                for obj in owners:
                    if isinstance(obj, ast.ClassDef) or isinstance(obj, tuple) and obj[0] == "inst":
                        key = obj, target.attr
                        if isinstance(target.ctx, ast.Del): values = frozenset([absent])
                        state[key] = values if len(owners) == 1 else state.get(key, frozenset([absent])) | values
            else:
                step(target, state)
                forget(state, values)
        def merge(*paths):
            if paths:
                state.update(join(*paths))
                return unknown
        def read(values):
            # Returning a decorator argument alone does not call the decorated function.
            uses = values - pending
            for v in uses:
                if isinstance(v, tuple) and v[0] == "bound": v = v[1]
                reached.add(v[1] if isinstance(v, tuple) and v[0] in ("closure", "decorated") else v)
            if not alias:
                invoke([v for v in uses if isinstance(v, (*functions, ast.Lambda))
                        or isinstance(v, tuple) and v[0] in ("bound", "closure", "decorated")], state.copy())
            return values
        if isinstance(node, (ast.Name, ast.Attribute, ast.Tuple, ast.List)) and not isinstance(node.ctx, ast.Load):
            store(node)
        elif isinstance(node, ast.Constant): return scalar(node.value)
        elif isinstance(node, (ast.UnaryOp, ast.BinOp, ast.Slice, ast.Call)) and type(v := constant(node)) in (int, slice, str, bytes):
            # Fold primitive results only after visiting any side effects in their operands.
            block(ast.iter_child_nodes(node), state)
            return scalar(v)
        elif isinstance(node, ast.Slice):
            bounds = [step(part,state) if part else {("index",None)} for part in (node.lower,node.upper,node.step)]
            if all(isinstance(v,tuple) and v[0]=="index" and not isinstance(v[1],slice) for b in bounds for v in b):
                return frozenset(("index",slice(*(v[1] for v in args))) for args in product(*bounds))
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            test = condition(node.operand, state)
            return unknown if test is None else frozenset([not test])
        elif isinstance(node, ast.Name):
            key = slot(node.id)
            if isinstance(key[0], ast.ClassDef) and key not in state:
                key = tree, node.id  # class bodies can fall back to globals before a store
            return read(state.get(key, builtin_values.get(node.id, unknown) if key[0] is None else unknown))
        elif isinstance(node, (ast.Tuple, ast.List)):
            # Expand starred subexpressions in order, including computed sequences.
            paths = [()]
            for item in node.elts:
                if isinstance(item, ast.Starred):
                    values = step(item.value, state, alias)
                    tails = [v[1] for v in values if isinstance(v, tuple) and v[0] in sequences]
                    if len(tails) < len(values): tails.extend([(), (unknown,)])
                else: tails = [(step(item, state, alias),)]
                paths = [p + t for p in paths for t in tails]
            kind = "list" if isinstance(node, ast.List) else "seq"
            return frozenset().union(*(pack(kind, node, p) for p in paths)) or unknown
        elif isinstance(node, ast.UnaryOp):
            values = [atom(v) for v in step(node.operand, state)]
            if all(isinstance(v, int) for v in values):
                return frozenset().union(*(scalar(operators[type(node.op)](v)) for v in values))
        elif isinstance(node, ast.BinOp):
            left, right = step(node.left, state, alias), step(node.right, state, alias)
            if len(left)*len(right) > 256: return unknown
            result = set()
            for a, b in product(left, right):
                if isinstance(node.op, ast.Mult) and isinstance(atom(a), int): a, b = b, a
                seq = isinstance(a, tuple) and a[0] in sequences
                x, y = a[1] if seq else atom(a), atom(b)
                if seq and isinstance(node.op, ast.Add) and isinstance(b, tuple) and b[0] == a[0]: y = b[1]
                if seq and node in sites_of((a, b)): return unknown
                try: value = binary(node.op, x, y)
                except (ArithmeticError, ValueError, TypeError, KeyError): value = absent
                if seq and isinstance(value, tuple): result.update(pack(a[0], node, value))
                else: result.update(scalar(value) if value is not absent else unknown)
            return frozenset(result) or unknown
        elif isinstance(node, ast.Subscript):
            values = step(node.value, state, True)
            indices = step(node.slice, state)
            if not isinstance(node.ctx, ast.Load):
                forget(state, values)
                return unknown
            return read(frozenset().union(*(element(values, key_of(i)) for i in indices)))
        elif isinstance(node, ast.Attribute):
            owners = step(node.value, state)
            return read(frozenset().union(*(attribute(obj, node.attr, state) for obj in owners)))
        elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "bool"
              and slot("bool")[0] is None and len(node.args) == 1 and not node.keywords
              and not isinstance(node.args[0], ast.Starred)):
            test = condition(node.args[0], state)
            return unknown if test is None else frozenset([test])
        elif isinstance(node, ast.Call):
            callee = step(node.func, state, alias=True)
            args, named = [], {}
            for arg in node.args:
                if isinstance(arg, ast.Starred):
                    for v in step(arg.value, state):
                        args.extend(v[1] if isinstance(v, tuple) and v[0] in sequences else [unknown])
                else: args.append(step(arg, state))
            for kw in node.keywords:
                value = step(kw.value, state)
                if kw.arg is not None:
                    named[kw.arg] = value
                else:
                    named.update(pair for v in value if isinstance(v, tuple) and v[0] == "dict" for pair in v[1])
            if isinstance(node.func, ast.Name) and node.func.id == "super" and resolve(stack, "super") is None:
                if not args and isinstance(fn := stack[-1], functions):
                    cls = next((s for s in reversed(stack) if isinstance(s, ast.ClassDef)), None)
                    if params := fn.args.posonlyargs + fn.args.args:
                        args = [[cls], state.get((fn, params[0].arg), unknown)]
                if len(args) == 2: return frozenset(("super", base, obj) for base, obj in product(*args))
            if isinstance(node.func, ast.Name) and node.func.id == "range" and resolve(stack, "range") is None:
                indexes = [atom(next(iter(v))) if len(v) == 1 else absent for v in args]
                if all(isinstance(i, int) for i in indexes):
                    try:
                        bounded = range(*indexes)
                        if not bounded[256:]: return pack("seq", node, tuple(map(scalar, bounded)))
                    except (TypeError, ValueError, OverflowError): pass
            result = invoke(callee, state, node, args, named)
            if callee - builtins_only: forget(state, *args, *named.values())
            return result
        elif isinstance(node, ast.Dict) and None not in node.keys:
            return collection(node, [(step(k, state, alias), step(v, state, alias)) for k, v in zip(node.keys, node.values)])
        elif isinstance(node, ast.Set) and not any(isinstance(k, ast.Starred) for k in node.elts):
            return collection(node, [(step(k, state, alias), unknown) for k in node.elts])
        elif isinstance(node, ast.Await):
            return frozenset().union(*(v[1] for v in step(node.value, state) if isinstance(v, tuple) and v[0] == "await")) or unknown
        elif isinstance(node, ast.Return): state[stack[-1], None] = step(node.value, state, alias=bool(pending))
        elif isinstance(node, (*functions, ast.Lambda, ast.ClassDef, ast.TypeAlias)):
            # Defaults, decorators and bases are evaluated in the defining scope.
            header = {item: step(item, state, alias=item in getattr(node, "decorator_list", ())) for item in headers[node]}
            if isinstance(node, ast.TypeAlias):
                state[slot(node.name.id)] = unknown
                return unknown
            if isinstance(node, (*functions, ast.Lambda)):
                a = node.args
                params = a.posonlyargs + a.args
                for p, default in zip(params[len(params)-len(a.defaults):] + a.kwonlyargs, a.defaults + a.kw_defaults):
                    if default is not None: state[("defaults", node), p.arg] = header[default]
                if isinstance(node, ast.Lambda): return read(frozenset([node]))
            else:
                state[node, None] = frozenset(linearizations(node, header, state))
                block(node.body, state)
            decorated = frozenset([node])
            for dec in reversed(node.decorator_list):
                for name, marker in descriptors.items():
                    if header[dec] == marker: binding[node] = name.removesuffix("method")
                if any(isinstance(v, (*functions, ast.Lambda)) or isinstance(v, tuple)
                       and v[0] in ("inst", "bound", "decorated", "closure") for v in header[dec]):
                    # The decorator can call its argument before the name is bound.
                    binding.setdefault(node, "instance")
                    pending.add(node)
                    result = invoke(header[dec], state, dec, (decorated,))
                    pending.remove(node)
                    decorated = result | decorated if None in result or None in header[dec] else result
            if not node.decorator_list: binding[node] = "instance"
            if isinstance(node, functions) and decorated != {node}:
                proxy = ("decorated", node, decorated)
                binding[proxy] = binding.get(node, "instance")
                decorated = frozenset([proxy])
            state[slot(node.name)] = decorated
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if node.value is not None:
                values = step(node.value, state, alias=True)
                for target in targets: store(target, values)
                if isinstance(node, ast.NamedExpr): return read(values)
            if isinstance(node, ast.AnnAssign): step(node.annotation, state)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                previous = state.get(slot(node.target.id), unknown)
                reached.update(previous)
                forget(state, previous)
            elif isinstance(node.target, ast.Attribute):
                owners = step(node.target.value, state)
                reached.update(*(state.get((c, node.target.attr), unknown) for c in owners if isinstance(c, ast.ClassDef)))
            step(node.value, state)
            store(node.target)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for item in node.names:
                value = unknown
                if isinstance(node, ast.Import) and item.name == "builtins": value = frozenset(["builtins"])
                if isinstance(node, ast.ImportFrom) and node.module == "builtins" and not node.level:
                    value = builtin_values.get(item.name, unknown)
                state[slot(item.asname or item.name.split(".")[0])] = value
        elif isinstance(node, (ast.If, ast.IfExp)):
            test, paths, values = condition(node.test, state), [], set()
            for flag, arm in ((True, node.body), (False, node.orelse)):
                if test is not None and flag != test: continue
                path = state.copy()
                if isinstance(node, ast.IfExp): values.update(step(arm, path, alias))
                elif not block(arm, path): continue
                paths.append(path)
            merged = merge(*paths)
            return frozenset(values) or merged
        elif isinstance(node, ast.Compare):
            # Evaluate shared operands once. Only passing right-hand values can
            # reach the next link, and skipped paths retain their earlier stores.
            def operand(expr, value, kind):
                if isinstance(value, bool): return value
                if isinstance(value, tuple) and value[0] == "index" and not isinstance(kind, (ast.Is, ast.IsNot)):
                    return value[1]
                return constant(expr)
            prev, left, stopped = node.left, step(node.left, state), []
            for kind, part in zip(node.ops, node.comparators):
                right = step(part, state)
                passing, can_stop = set(), False
                for a, b in product(left, right):
                    x, y = operand(prev, a, kind), operand(part, b, kind)
                    test = None
                    if x is not absent and y is not absent:
                        try: test = operators[type(kind)](x, y)
                        except (ArithmeticError, ValueError, TypeError, LookupError): pass
                    if test is not False: passing.add(b)
                    if test is not True: can_stop = True
                if can_stop: stopped.append(state.copy())
                if not passing:
                    merge(*stopped)
                    return frozenset([False])
                prev, left = part, frozenset(passing)
            if stopped: merge(state, *stopped)
            return frozenset([True, False] if stopped else [True])
        elif isinstance(node, ast.BoolOp):
            stop, paths, values = isinstance(node.op, ast.Or), [], set()
            for item in node.values:
                value = step(item, state, alias or item is not node.values[-1])
                test = truth(item, value)
                if test in (None, stop) or item is node.values[-1]:
                    paths.append(state.copy())
                    # A short-circuit result necessarily has the stopping truth value.
                    if test is None and item is not node.values[-1]:
                        value = (("truth", stop) if v is None else v for v in value
                                 if truth(None, (v,)) in (None, stop))
                    values.update(value)
                if test is stop: break
            merge(*paths)
            return frozenset(values)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
            # Unroll small known sequences. Use a fixed point for larger or unknown loops.
            loop = isinstance(node, ast.While)
            expr = node.test if loop else node.iter
            if isinstance(node, ast.For): initial, sequence, target = iteration_info(expr, state)
            else: initial, sequence, target = truth(expr, step(expr, state, alias=loop)), None, unknown
            if initial is False: return unknown if block(node.orelse, state) else None
            nonempty, exits, iteration = initial is True, [], 0
            while True:
                path, back = state.copy(), []
                if not loop: store(node.target, target if sequence is None else sequence[iteration], path)
                start = len(transfers)
                if block(node.body, path): back.append(path)
                for kind, branch in take(start):
                    if kind in (ast.Break, ast.Continue):
                        (exits if kind is ast.Break else back).append(branch)
                    else: transfers.append((kind, branch))
                if not back: break
                path = join(*back)
                if sequence is not None:
                    iteration += 1
                    if iteration == len(sequence): break
                    merge(path)
                    continue
                if loop and condition(expr, path) is False: break
                combined = join(state, path)
                if combined == state: break
                merge(combined)
            if nonempty: merge(*back)
            infinite = loop and truth(expr) is True
            if not infinite and (back or not nonempty) and block(node.orelse, state): exits.append(state)
            return merge(*exits)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            start, errors, normal, paths = len(transfers), [], state.copy(), []
            falls_through = block(node.body, normal, errors)
            if any(h.type is None for h in node.handlers):
                transfers[start:] = [exit for exit in transfers[start:] if exit[0] is not ast.Raise]
            elif errors and node.finalbody: transfers.append((ast.Raise, join(*errors)))
            if falls_through and block(node.orelse, normal): paths.append(normal)
            for handler in node.handlers if errors else []:
                path = join(*errors)
                step(handler.type, path)
                if handler.name: path[slot(handler.name)] = unknown
                if block(handler.body, path):
                    if handler.name: path[slot(handler.name)] = unknown
                    paths.append(path)
            if node.finalbody:
                for kind, path in take(start):
                    if block(node.finalbody, path): transfers.append((kind, path))
                paths = [p for p in paths if block(node.finalbody, p)]
            return merge(*paths)
        elif isinstance(node, ast.Match):
            step(node.subject, state)
            paths, subject = [], constant(node.subject)
            for case in node.cases:
                hit = matches(case.pattern, subject)
                if hit is False: continue
                path = state.copy()
                step(case.pattern, path)
                guard = condition(case.guard, path) if case.guard else True
                if case.guard: merge(path if hit else join(state, path))
                if guard is not False and block(case.body, path): paths.append(path)
                if hit and guard is True: break
            else: paths.append(state)
            return merge(*paths)
        elif isinstance(node, comps):
            rows, exact = [], not isinstance(node, ast.GeneratorExp)
            def generate(depth):
                nonlocal exact
                gen = node.generators[depth]
                populated, sequence, target = iteration_info(gen.iter, state)
                if populated is False: return
                if sequence is None or gen.is_async: exact = False
                optional = state.copy() if populated is None or isinstance(node, ast.GeneratorExp) else None
                for item in (sequence if sequence is not None else (target,)):
                    store(gen.target, item)
                    # Rejoin skipped paths before the next element, preserving filter effects.
                    skips = []
                    for cond in gen.ifs:
                        test = condition(cond, state)
                        if test is None:
                            exact = False
                            skips.append(state.copy())
                        if test is False: break
                    else:
                        if depth+1 < len(node.generators): generate(depth+1)
                        else:
                            if isinstance(node, ast.DictComp):
                                row = step(node.key, state, alias), step(node.value, state, alias)
                            else: row = step(node.elt, state, alias), unknown
                            if len(rows) == 256: exact = False
                            if exact: rows.append(row)
                    if skips: merge(state, *skips)
                if optional is not None: merge(state, optional)
            generate(0)
            if not exact: return unknown
            if isinstance(node, ast.ListComp): return pack("list", node, tuple(k for k, _ in rows))
            return collection(node, rows)
        else:
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name: state[slot(node.name)] = unknown
            if isinstance(node, ast.MatchMapping) and node.rest: state[slot(node.rest)] = unknown
            return unknown if block(ast.iter_child_nodes(node), state) else None
        return unknown
    block(tree.body, {})
    unused = [fn.name for fn in declarations if fn not in reached]
    check(not unused, f"unused Python function {unused}")
    return len(declarations)

def controls(files):
    dead = "def dead(): return 0\n"
    cls = "class C:\n    def dead(self): pass\n"
    cases = []
    def reject(text): cases.append((python_inventory, text, "unused Python function ['dead']"))
    for test in ["not (False or True)", "flag and False", "0 if x else []", "not (1 if x else 2)",
                 "[1,0][-1]", "not [0,1][1:]", "(1,2)[1:1]", "not (True or unknown)", "1 > 2", "2-2",
                 "not (False or flag or True)", "not ((0,) + ())", "not (*[1],)", "not [1,2][::-1]"]:
        reject(dead + f"if {test}: dead()")
        python_inventory(dead + f"if {test}: pass\nelse: dead()")
    for code in ("(False and True) or (False and dead())", "False if ([0,1][-1]) else dead()",
                 "True or dead()", "False and dead()", "while False: dead()", "dead() if False else 1",
                 "for x in [1][1:]: dead()", "[dead() for _ in ()]", "[dead() for _ in (1,) if False]"):
        reject(dead + code)
    for args in ("1-1", "2, 2", "-1, +2, -1", "(3*4)//2 % 3"):
        reject(dead + f"for item in range({args}): dead()")
        python_inventory(dead + f"for dead in range({args}): pass\n_ = dead")
    for args in ("1", "0, 1", "+3, -2, -1", "1+2*3//2%2"):
        reject(dead + f"for dead in range({args}): pass\n_ = dead")
        python_inventory(dead + f"for item in range({args}): dead()")
    for test in ("0 < i < dead()", "lo < i <= dead()", "0 < i < 2 and dead()", "0.0 < i < dead()",
                 "i in (1,) == dead()", "(i == 1) == True == dead()", "(i == 1) is True != dead()",
                 "False != (i == 1) == dead()", "True is (not (i == 0)) is dead()", "bool(i) != False == dead()"):
        src = dead + "lo = 0\nfor i in range({}):\n    if " + test + ": pass"
        reject(src.format(1))
        python_inventory(src.format(2))
    python_inventory(dead + "if 'x' != True == dead(): pass")
    python_inventory(dead + "if None != False == dead(): pass")
    python_inventory(dead + "for i in range(1):\n    if 0 <= i < dead(): pass")
    reject(dead + "for i in range(1):\n    if -1 < i < 0 < dead(): pass")
    python_inventory(dead + "for i in range(1):\n    if -1 < i <= 0 < dead(): pass")
    reject(dead + "i = 0 if flag else 1\nif 0 < i < 1 < dead(): pass")
    python_inventory(dead + "i = 0 if flag else 1\nif 0 < i <= 1 < dead(): pass")
    python_inventory(dead + "def range(n): return [1]\nfor item in range(0): dead()")
    reject(dead + "def range(n): return []\nfor item in range(1): dead()")
    for jump in ("continue", "break", "raise ValueError", "return"):
        reject(dead + f"def run():\n    while True:\n        try: {jump}\n        finally: pass\n        dead()\nrun()")
    for code in ("match x:\n    case _ as dead if False: pass", "match x:\n    case dead if False: pass",
                 "[i for i in (1,) if True if (dead := i)]", "[i for i in [1] if i if (dead := i)]",
                 "try: dead = 1+1; raise ValueError\nexcept ValueError: pass",
                 "try:\n    dead = (1,)[-1]\n    raise ValueError\nexcept: pass",
                 "while True:\n    try: break\n    finally: dead = 1", "if flag: dead=2\nelse: dead=1",
                 "del dead", "dead, *_ = [1]", "from math import sin as dead", "def f(dead): return dead\nf(2); dead=1"):
        reject(dead + code + "\n_ = dead")
    for code in ("if flag: dead=1", "try: dead = f()\nexcept: pass", "for i in xs: dead=1", "for i in [*xs]: dead=1",
                 "[i for i in () if (dead := i)]", "[i for i in (1,) if False if (dead := i)]",
                 "match 1:\n    case [dead] if False: pass"):
        python_inventory(dead + code + "\n_ = dead")
    assignments = ["i=-1; D=(0,C)[i]", "sl=slice(-1,None); D,=(0,C)[sl]", "i=-1; D,=(0,C)[i:]",
                   "i=0; D=(C,)[i+0]", "n=2; D=((n-1)*(C,))[n-2]", "D=[x for x in [C]][0]",
                   "D={i:C for i in range(1)}[0]", "D={'xy':C}['x'+'y']", "x='a'; D={'aa':C}[2*x]",
                   "x='a'; D={(x,)*2:C}[(x,)+('a',)]"]
    for seq in ("(C,)+()", "()+(C,)", "(C,)*1", "2*(C,)", "[] or [C]", "(C,) or ()", "(1,) and (C,)",
                "((C,) if flag else ()) or (C,)", "(((C,) if flag else ()) and ()) or (C,)",
                "(*(C,),)", "[*([]+[C])]", "(0,C)[-1:]", "(C,0)[:-1]", "(0,C)[::-1][:1]", "((C,) or ()) + ()"):
        reject(dead + f"for dead in {seq.replace('C','1')}: pass\n_ = dead")
        assignments.extend((f"D, *_ = {seq}", f"D = ({seq})[-1]", f"S = {seq}\nD, *_ = S or ()"))
    calls = ["fn = [reset][-1] or (lambda: 0)\nfn()", "for fn, in [(reset,)]: fn()",
             "for [_, (*fs, _)] in [(0, (reset, 1))]: fs[0]()"]
    for assignment in assignments:
        reject(cls + assignment + "\nD.dead = 1\n_ = C.dead")
        python_inventory(cls + assignment + "\nD().dead()")
        calls.append("C = reset\n" + assignment + "\nD()")
    for call in calls:
        for kw in ("global", "nonlocal"):
            code = dead + f"def reset():\n    {kw} dead\n    dead = 1\n{call}\n_ = dead"
            reject(code if kw == "global" else "def outer():\n" + indent(code, "    ") + "\nouter()")
    reject(dead + "class C: pass\n(C,)[0] or dead()")
    python_inventory(cls + "for C_, in [(C,)]: C_().dead()")
    python_inventory(cls + "D = (C,)[0] or None\nD().dead()")
    for proxy in ("super()", "super(D, self)"):
        python_inventory(cls + f"class D(C):\n    def run(self): {proxy}.dead()\nD().run()")
    bases = cls.replace("class C", "class A") + cls.replace("class C", "class B")
    for body in (" pass\nD.dead(D())", " pass\nD().dead()", "\n    def run(self): super().dead()\nD().run()"):
        reject(bases + "class D(A,B):" + body)
        python_inventory("class A: dead = 1\ndel A.dead\n" + cls + "class D(A,C):" + body)
    python_inventory("class A:\n    def run(self): super().dead()\n" + cls + "class D(A,C): pass\nD().run()")
    reject(cls + "class A(C): pass\nclass B(C):\n    def dead(self): pass\nclass D(A,B): pass\nD().dead()")
    for call, method in [("cls().live()", "def live(self): pass"), ("cls.live()", "@classmethod\n    def live(cls): pass")]:
        base = f"class A:\n    @classmethod\n    def run(cls): {call}\n"
        for name in ("A", "S"):
            src = base + ("class S(A):\n" if name == "S" else "") + "    " + method + "\n"
            python_inventory(src + name + ".run()")
            reject(src + "    def dead(self): pass\n" + name + ".run()")
    reject(cls + "    @staticmethod\n    def run(cls=None): cls().dead()\nC.run()")
    for setup, dec in (("cm=classmethod", "cm"), ("from builtins import classmethod as cm", "cm"), ("import builtins", "builtins.classmethod")):
        src = setup + "\n" + cls + f"    @{dec}\n    def run(cls=None): cls().dead()\nC.run()"
        python_inventory(src)
        reject(src.replace("classmethod", "staticmethod"))
    decorator = "class C:\n    def __call__(self, f): return f\n"
    python_inventory("def deco(f): return f\nclass A:\n    @deco\n    def f(self): self.g()\n    def g(self): pass\nA().f()")
    python_inventory(decorator + "class A:\n    @C()\n    def f(self): self.g()\n    def g(self): pass\nA().f()")
    reject(decorator + "@C()\n" + dead)
    python_inventory(decorator + "@C()\n" + dead + "dead()")
    call = "def check(): return dead()\ncheck()"
    replace = "def replace(f): return lambda: 0\n"
    for name in ("int bool str float bytes list tuple dict set frozenset object range len abs sum min max "
                 "sorted reversed enumerate zip map filter any all repr hash id type print").split():
        reject(dead + f"def replace(f): return {name}\n@replace\n" + call)
    python_inventory(dead + "def replace(int): return int\n@replace\n" + call)
    python_inventory(dead + "def int(): return dead()\ndef replace(f): return int\n@replace\ndef run(): pass\nrun()")
    reject(dead + replace + "@replace\n" + call)
    reject(dead + "def other(): return 0\ndef replace(f): return other\n@replace\n" + call)
    python_inventory(dead + "def other(): return dead()\ndef replace(f): return other\n@replace\n" +
                     "def check(): return 0\ncheck()")
    for body in ("return f", "return lambda: f()", "def inner(): return f()\nreturn inner"):
        wrap = "def wrap(f):\n" + indent(body, "    ") + "\n"
        for chain in ("@wrap\n@replace\n", "@replace\n@wrap\n"):
            reject(dead + replace + wrap + chain + call)
        python_inventory(dead + wrap + "@wrap\n" + call)
        python_inventory(dead + wrap + "@wrap\n@wrap\n" + call)
    python_inventory(dead + "def run(f): f(); return lambda: 0\n@run\n" + call)
    init = (dead + "flag = {}\ndef run(f): f(); return lambda: 0\n@run\ndef init():\n"
            "    global flag\n    flag = {}\ninit()\nif flag: dead()")
    reject(init.format(True, False))
    python_inventory(init.format(False, True))
    wrapped = dead + "def replace(f): {}\ndef wrap(f): return lambda: f()\n@replace\n@wrap\n" + call
    for test in ("f", "bool(f)", "f and True", "f or False", "not not f"):
        reject(wrapped.format(f"return (lambda: 0) if {test} else f"))
        python_inventory(wrapped.format(f"return f if {test} else (lambda: 0)"))
    python_inventory(wrapped.format("f(); return lambda: 0"))
    for fn in ("helper", "(lambda: dead())"):
        src = dead + ("def helper(): return dead()\n" if fn == "helper" else "")
        reject(src + f"if {fn}: pass")
        python_inventory(src + f"if {fn}(): pass")
    reset = "def reset():\n    global dead\n    dead = 0\nreset()\n_ = dead"
    reject(dead + "def wrap(f): return lambda: f()\n@wrap\n" + reset)
    python_inventory(dead + replace + "@replace\n" + reset)
    python_inventory("class B:\n    def f(self): pass\nclass C(B): pass\nC().f()")
    python_inventory("class C:\n    def f(self): pass\ndef g(x=C()): return x\ndef run(): g().f()\nrun()")
    for guard in ("not flag","not flag and True","False or not flag","not not not flag"):
        reject(dead + f"if flag: dead=1\nif {guard}: dead=2\n_ = dead")
    reject(dead+"match (0,):\n    case (0,*rest): dead=1\n_ = dead")
    python_inventory(dead+"match (0,):\n    case (1,*rest): dead=1\n_ = dead")
    for once, twice in (("(0,)", "range(2)"), ("range(1)", "range(2)"), ("range(4,5)", "range(2)"),
                        ("{0}", "{0, 1}"), ("{0, 0}", "{0, 1}"), ("{0: 1, 0: 2}", "{0: 1, 1: 2}")):
        loop = dead + "flag = False\nfor i in {}:\n    if flag: dead()\n    flag = True"
        reject(loop.format(once))
        python_inventory(loop.format(twice))
    for zero, live in (("{0}", "{1}"), ("{0: 1}", "{1: 0}"), ("range(1)", "range(2)"), ("[0]", "[0, 1]")):
        for code in ("for i in {}:\n    if i: dead()", "[dead() for i in {} if i]",
                     "[i for i in {} if i if dead()]", "[dead() if i else 0 for i in {}]",
                     "[dead() for i in {} for j in [i] if j]"):
            reject(dead + code.format(zero))
            python_inventory(dead + code.format(live))
    for start in ("r = range(0)", "k = 0\nr = range(k)", "r = range(3,3)", "r = range(1)[1:]",
                  "n=1; r=range(n-1)", "n=1; r=[1]*(n-1)"):
        for body in ("for i in r: dead()", "[dead() for i in r]", "{i:dead() for i in r}",
                     "any(dead() for i in r)", "if r: dead()"):
            reject(dead + start + "\n" + body)
            python_inventory(dead + "r = range(1)\n" + body)
    for expr in ("n-1 > 0", "[i for i in range(n-1)]", "{i for i in range(n) if i}", "{i:i for i in range(n-1)}"):
        reject(dead + f"n=1\nif {expr}: dead()")
        python_inventory(dead + f"n=2\nif {expr}: dead()")
    for expr in ("{0}", "{0:1}", "[i for i in range(1)]", "{i for i in range(1)}", "{i:1 for i in range(1)}"):
        body = "\n[dead() for i in xs if i]"
        reject(dead + "xs=" + expr + body)
        python_inventory(dead + "xs=" + expr.replace("0", "1").replace("range(1)", "range(2)") + body)
    for change in ("xs=[i for i in range(0)]; xs.append(1)", "xs={i for i in range(0)}; xs.add(1)",
                   "xs={}; k=1; xs[k]=1", "xs=[]; alias=xs; alias.extend([1])", "xs=[]; change(xs)",
                   "xs=[]; xs += [1]", "xs={}; xs |= {1:0}", "xs={0}; xs.update({1})"):
        python_inventory(dead + change + "\nif xs: dead()")
        python_inventory(dead + change + "\n[dead() for i in xs if i]")
    python_inventory(dead + "xs=[0]; xs[0]=1\nif xs[0]: dead()")
    python_inventory(dead + "xs={1:0}; del xs[1]\nif not xs: dead()")
    reject(dead + "if [i for i in range(0)]: dead()")
    python_inventory(dead + "if [i for i in source if flag]: dead()")
    python_inventory(cls + "xs={C, C}\nfor D in xs: D().dead()")
    python_inventory(cls + "xs={C:0}\nfor D in xs: D().dead()")
    for body in ("for i in r:\n    if i: dead()", "[dead() for i in r if i]", "[i and dead() for i in r]"):
        reject(dead + "k=1\nr=range(k)\n" + body)
        python_inventory(dead + "k=2\nr=range(k)\n" + body)
    for test in ("False and dead()", "True or dead()", "0 if True else dead()"):
        reject(dead + "@(lambda f: f)\ndef g(): return " + test + "\ng()")
        python_inventory(dead + "@(lambda f: f)\ndef g(): return dead()\ng()")
    a, b = LIB + "Track110A.lean", LIB + "Track110B.lean"
    pre = "namespace " + PRE + "\n"
    imports = "public import RhoFloor.Frontier.Track110"
    fixture = {AUDIT: files[AUDIT], MASTER: imports+"A\n"+imports+"B\n"+pre+
               "theorem "+CAP+" : (type_of% @ok) ∧ (type_of% @ok2) := ⟨@ok, @ok2⟩\nend "+PRE,
               a: pre+"theorem ok : True := trivial\n", b: pre+"theorem ok2 : True := trivial\n"}
    inventory(fixture)
    swapped = fixture[MASTER].replace(imports+"A\n"+imports+"B", imports+"B\n"+imports+"A")
    cases.append((inventory, {**fixture, MASTER: swapped}, "import coverage"))
    def lean_case(files): check_defs(*parse(files))
    def mutation(extra, why="unused declarations ['dead']"):
        cases.append((lean_case, {a: fixture[a]+extra}, why))
    for word in FORBIDDEN: mutation("-- "+word.upper(), "banned")
    mutation(" "+URI, "URL")
    mutation("\n"*1500, "LOC")
    for literal in r"""'c' '"' '\'' '\\' '\x22' '\u0022' '\U00000022'""".split():
        check(clean(literal) == " "*len(literal), "char")
        mutation("example : Char := "+literal+"\nprivate opaque dead : Nat := 3")
    for kind in ("def","opaque","private opaque","private def","@[inline] public\nnoncomputable def","private abbrev"):
        mutation(kind+" «dead» : Nat := dead")
    decl = "private def dead := 0\n"
    lean_case({a: pre + decl + "theorem t : 0 = dead := rfl"})
    lean_case({a: pre + decl + "def f : Nat := dead\ntheorem t : 0 = f := rfl"})
    mutation(decl + "structure Box where\n  dead : Nat\ntheorem t : ({ dead := 0 } : Box) = ⟨0⟩ := rfl")
    mutation("structure Box where dead : Nat\n" + decl + "def b : Box where\n  dead := 1\ntheorem t : b = b := rfl")
    box = decl + "structure Box where\n  f : Nat\n  dead : Nat\ndef b : Box where\n  f := "
    used = "\ntheorem t : b = b := rfl"
    for sep in (", ", "; ", "\n  "):
        mutation(box + "0" + sep + "dead := 1" + used)
    lean_case({a: pre + box + "dead\n  dead := 1" + used})
    arm = "match some 1 with | none => 0 | some dead => dead"
    lean_case({a: pre + decl + f"theorem t : (let x := {arm}; x + dead) = 1 := rfl"})
    lean_case({a: pre + decl + f"theorem t : ({arm}) + dead = 1 := rfl"})
    mutation(decl + "theorem t : (match some 1 with | some dead => let x := 1; dead | none => 0) = 1 := rfl")
    nested = ("match some 1 with\n    | some dead =>\n      match some 2 with\n"
              "      | some i => dead + i\n      | none => dead\n    | none => ")
    for term in (nested, " ".join(nested.split()) + " "):
        mutation(decl + "theorem t : (" + term + "0) = 3 := rfl")
    lean_case({a: pre + decl + "theorem t : (" + nested + "dead) = 3 := rfl"})
    for binder in ("let", "have"):
        for sep in ("; ", "\n      "):
            term = f"theorem t : (match some 1 with\n    | some x =>\n      {binder} dead := x{sep}dead\n    | none => "
            mutation(decl + term + "0) = 1 := rfl")
            lean_case({a: pre + decl + term + "dead) = 1 := rfl"})
        lean_case({a: pre + decl + f"theorem t : (match none with | some x => {binder} dead := x; dead | none => dead) = 0 := rfl"})
    for tail in ("#check dead", "#eval dead", "#print dead", "#reduce dead", "#guard dead = 0",
                 "#guard_msgs in\n#check dead", "#synth Inhabited (Fin dead)", "  #check dead"):
        mutation(decl + "theorem ok3 : True := trivial\n" + tail)
        lean_case({a: pre + decl + "theorem ok3 : dead = 0 := rfl\n" + tail})
    lean_case({a: pre + "def live : Finset Nat := ∅\ntheorem ok3 :\n  #live = 0 := rfl"})
    for binder in ("let", "have"):
        for kind in ("def", "opaque"):
            header = f"private {kind} dead : Nat := 42\nprivate theorem checkIt :\n    "
            mutation(header + f"(if let some dead := some 1 then {binder} a := dead; a else 0) = 1 := rfl")
            mutation(header + f"(if let some dead := some 1 then {binder} a := 1; dead else 0) = 1 := rfl")
        live = ("private def dead : Nat := 1\nprivate theorem checkIt (b : Bool) :\n    "
                f"(if b then {binder} dead := 1; dead else dead) = 1 := by\n  cases b <;> rfl")
        lean_case({a: pre + live + "\nend " + PRE})
    method = "structure Box where\n  field : Nat\ndef Box.dead (x : Box) := x.field\n"
    terms = ["if let .some dead := some 1 then if p then 0 else dead else 0",
             "if let .some dead := some 1 then if p then if q then dead else 0 else 0 else 0",
             "if let .some dead := some 1\nthen\n dead\nelse 0",
             "if p then if let .some dead := some 1 then dead else 0 else 0"]
    for spaces in ("", "    ", "        "):
        for binder, sep in (("∃!", ","), ("∃", ","), ("∀", ","), ("fun", " =>"), ("fun", " ↦")):
            for op in ("=", "+", "∧", "∨", "≤", "→", "||", "&&", "≠"):
                terms.append(f"{binder}\n{spaces}dead{sep}\n{spaces}0 {op}\n{spaces}dead")
    for term in terms:
        mutation(decl+"private theorem checkIt :=\n    "+term)
        shadow = term.replace("dead", "v", 1).replace("dead", "v.dead")
        mutation(method+"private theorem checkIt (v : Box) :=\n    "+shadow, "unused declarations ['Box.dead']")
    for live in ("(fun dead => dead) dead", "let dead := dead; dead", "if let .some dead := q then dead else dead",
                 "by\n  have h := by\n    intro dead\n    exact dead\n  exact dead"):
        inventory({**fixture, a: fixture[a]+decl+"private theorem ok3 := "+live})
    inventory({**fixture, a: fixture[a]+method+"private theorem ok3 (v : Box) := ((fun v => v.dead) p,v.dead)"})
    for binder in ("let","have"):
        for sep in ("; ", "\n    "):
            mutation(decl + "theorem t : ("+binder+" dead := 1"+sep+"dead) = 1 := rfl")
            lean_case({a: pre+decl+"theorem t : ("+binder+" x := 1"+sep+"dead) = 0 := rfl"})
        for head in ("theorem f\n    (dead : Nat)\n    : dead = dead := rfl",
                     "theorem f (x : Option Nat) :\n    (match x with\n    | some dead => dead\n    | none => 0) = 0 := by grind",
                     "theorem f : (let x := ("+binder+" dead := 1; dead); x) = 1 := rfl"):
            mutation(decl+head)
            lean_case({a:pre+decl+head.replace("dead","bound",1)})
    for marker in AUDIT_MARKERS:
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT].replace(marker,"missing")},"audit missing"))
    for suffix in ("private def tail := 1", "private opaque tail : Nat := 1", "#eval 1"):
        cases.append((inventory,{**fixture,AUDIT:fixture[AUDIT]+"\n"+suffix},"audit final command"))
    for cmd in ("#eval 23", "private theorem spare : True := trivial"):
        cases.append((inventory, {**fixture, AUDIT:fixture[AUDIT].replace("run_cmd do",cmd+"\nrun_cmd do")}, "audit final command"))
    for old, new in (("@ok,","@ok2,"), ("@ok)", "@ok2)"), ("@ok,","(by exact @ok),")):
        cases.append((inventory,{**fixture,MASTER:fixture[MASTER].replace(old,new)},"public proof coverage"))
    for i, (test, arg, expected) in enumerate(cases):
        try: test(arg)
        except ValueError as err:
            check(str(err).startswith(expected), f"control {i}: {expected} vs {err}")
        else:
            raise AssertionError(f"control {i} survived: {str(arg if test == python_inventory else arg[a])[:350]}")
    return len(cases)
