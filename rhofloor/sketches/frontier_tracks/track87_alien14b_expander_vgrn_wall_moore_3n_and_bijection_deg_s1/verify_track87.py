#!/usr/bin/env python3
"""Independent, offline source and finite-certificate replay. Standard library only."""
import ast
import hashlib
import itertools as it
import math
import random
import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / 'RhoFloor/Frontier'
BASE = 'RhoFloor.Track87'
MASTER = 'track87_master_capstone'
SOURCE_SHA = '43422ed1bcd282f537fbf23409433b21476f7c9e5b6aa48822afed2795f13e03'
HASHES = {
    'ALIEN_HUNT_14B.md': 'f75fa6981511a3a0ef99f8e79e14bd7e3a7c52a244d437988be5b4ce353af637',
    'EXPANDER_TWOEND_PROOFS_14B.md': '9f3e60b9f95d398d9c36653a99ebc7e072f075b9a5aec5b4d131ec7336de3f3b',
    'probe_alien14b.py': '8201f72cae4ed93b0f683bb0727c77fd311e7aa1d97cdf111581e2ab5359a1b9',
}
BANNED = ('so' + 'rry', 'ad' + 'mit', 'ax' + 'iom', 'na' + 'tive_decide', 'un' + 'safe', 'im' + 'plemented_by',
          'ex' + 'tern', 'ma' + 'xheartbeats', 'ma' + 'xrecdepth', 'li' + 'nter.')


class Failure(ValueError):
    pass


def check(ok, category, detail=''):
    if not ok:
        raise Failure(f'{category}: {detail}')


def hygiene(name, txt):
    check(len(txt.splitlines()) < 1500, 'length', name)
    check('file:' + '//' not in txt.lower(), 'url', name)
    if name.endswith('.lean'):
        for bad in BANNED:
            check(bad not in txt.lower(), 'token', (name, bad))


def python_inventory(text):
    """Collect lexical bindings, then replay reads and writes in evaluation order.

    This counts static references, including passing a function as a value.
    It does not execute user code or try to predict which branches run.
    """
    tree = ast.parse(text)
    defs = (ast.FunctionDef, ast.AsyncFunctionDef)
    comps = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    aliases = (ast.TypeAlias,) if hasattr(ast, 'TypeAlias') else ()
    local, glob, outer, events = {}, {}, {}, {tree: []}
    dynamic = {'getattr', 'setattr', 'delattr', 'globals', 'locals', 'vars', 'exec', 'eval',
               '__dict__', '__globals__', '__builtins__', '__setattr__', '__delattr__'}
    callees, literal_getters = set(), set()

    def frame(key, names=()):
        local[key], glob[key], outer[key] = set(names), set(), set()
        return key

    def visit(node, stack, owner, source=None, path=()):
        scope = stack[-1]

        def walk(child, context=stack, caller=owner):
            if child is not None:
                visit(child, context, caller)

        def store(name, value=None, context=stack):
            local[context[-1]].add(name)
            events[owner].append((context, name, 'store', (value, path)))

        if isinstance(node, (ast.List, ast.Tuple)):
            if isinstance(node.ctx, ast.Store):
                for i, target in enumerate(node.elts):
                    visit(target, stack, owner, source, path + (i,))
            else:
                for elt in node.elts:
                    walk(elt)
                if isinstance(node, ast.List) and isinstance(node.ctx, ast.Load):
                    events[owner].append((stack, node, 'list', node))
            return
        if isinstance(node, ast.Subscript):
            walk(node.value)
            walk(node.slice)
            events[owner].append((stack, node, 'index', node))
            return

        if isinstance(node, (*defs, ast.Lambda, ast.ClassDef, *aliases)):
            for deco in getattr(node, 'decorator_list', ()):
                callees.add(deco)
                walk(deco)
            header = stack
            if params := getattr(node, 'type_params', ()):
                header += (frame(('params', node), (p.name for p in params)),)
                for param in params:
                    walk(param, header)
            if isinstance(node, aliases):
                store(node.name.id)
                walk(node.value, header)
                return
            inner = header + (frame(node),)
            if isinstance(node, ast.ClassDef):
                for item in (*node.bases, *node.keywords):
                    walk(item, header)
                for stmt in node.body:
                    walk(stmt, inner)
                for deco in reversed(node.decorator_list):
                    events[owner].append((stack, None, 'call', deco))
                store(node.name, node)
                return
            args = node.args
            for default in (*args.defaults, *args.kw_defaults):
                walk(default, header)
            for arg in (*args.posonlyargs, *args.args, args.vararg, *args.kwonlyargs, args.kwarg):
                if arg:
                    local[node].add(arg.arg)
                    walk(arg.annotation, header)
            walk(getattr(node, 'returns', None), header)
            if isinstance(node, ast.Lambda):
                walk(node.body, inner)
            else:
                for deco in reversed(node.decorator_list):
                    events[owner].append((stack, None, 'call', deco))
                store(node.name, node)
                events[node] = []
                for stmt in node.body:
                    walk(stmt, inner, node)
            return
        if isinstance(node, comps):
            inner = stack + (frame(node),)
            for i, gen in enumerate(node.generators):
                walk(gen.iter, inner if i else stack)
                walk(gen.target, inner)
                for test in gen.ifs:
                    walk(test, inner)
            if isinstance(node, ast.DictComp):
                walk(node.key, inner)
                walk(node.value, inner)
            else:
                walk(node.elt, inner)
            return
        if isinstance(node, ast.NamedExpr):
            walk(node.value)
            dest = stack
            while isinstance(dest[-1], comps):
                dest = dest[:-1]
            store(node.target.id, node.value, dest)
        elif isinstance(node, ast.Assign):
            walk(node.value)
            for target in node.targets:
                visit(target, stack, owner, node.value)
        elif isinstance(node, ast.AnnAssign):
            walk(node.value)
            if node.value:
                visit(node.target, stack, owner, node.value)
            elif isinstance(node.target, ast.Name):
                local[scope].add(node.target.id)
            else:
                walk(node.target.value)
            walk(node.annotation)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                events[owner].append((stack, node.target.id, 'load', node.target))
            if isinstance(node.target, ast.Attribute):
                walk(node.target.value)
                walk(node.value)
                events[owner].append((stack, node.target, 'write', (None, ())))
            else:
                walk(node.value)
                walk(node.target)
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            walk(node.iter)
            walk(node.target)
            for stmt in (*node.body, *node.orelse):
                walk(stmt)
        elif isinstance(node, ast.Call):
            # Snapshot the callee before its arguments, apply effects afterwards.
            if isinstance(node.func, ast.Name) and node.func.id == 'getattr' and len(node.args) > 1:
                attr = node.args[1]
                check(isinstance(attr, ast.Constant) and attr.value not in dynamic, 'python dynamic', 'getattr')
                literal_getters.add(node.func)
            callees.add(node.func)
            walk(node.func)
            for arg in (*node.args, *node.keywords):
                walk(arg)
            events[owner].append((stack, node, 'call', node.func))
        elif isinstance(node, ast.Name):
            check(node.id not in dynamic or node in literal_getters, 'python dynamic', node.id)
            if isinstance(node.ctx, ast.Load):
                events[owner].append((stack, node.id, 'load', node))
            else:
                store(node.id, source)
        elif isinstance(node, ast.Global):
            glob[scope].update(node.names)
        elif isinstance(node, ast.Nonlocal):
            outer[scope].update(node.names)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                check(alias.name not in dynamic, 'python dynamic', alias.name)
                store(alias.asname or alias.name.split('.')[0])
        elif isinstance(node, ast.ExceptHandler):
            walk(node.type)
            if node.name:
                store(node.name)
            for stmt in node.body:
                walk(stmt)
            if node.name:
                store(node.name)
        elif isinstance(node, ast.Attribute):
            check(node.attr not in dynamic, 'python dynamic', node.attr)
            walk(node.value)
            if isinstance(node.ctx, ast.Load):
                events[owner].append((stack, node.attr, 'member', node))
            else:
                events[owner].append((stack, node, 'write', (source, path)))
        else:
            for child in ast.iter_child_nodes(node):
                walk(child)
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                store(node.name)
            if isinstance(node, ast.MatchMapping) and node.rest:
                store(node.rest)

    def resolve(stack, name, state, writing):
        for scope in reversed(stack):
            if isinstance(scope, ast.ClassDef):
                if scope != stack[-1] or not (writing or (scope, name) in state):
                    continue
            if name in glob[scope]:
                return tree
            if name in local[scope] and name not in outer[scope]:
                return scope
        return tree

    visit(tree, (frame(tree),), tree)
    reached, active, exposed = set(), set(), set()

    def item(state, seq, i):
        if isinstance(seq, ast.List):
            seq = state.get((seq, None))
        if isinstance(seq, tuple) and isinstance(i, int) and -len(seq) <= i < len(seq):
            return seq[i]
        return None

    def replay(owner, state):
        reached.add(owner)
        active.add(owner)
        values = {}

        def value(expr):
            if isinstance(expr, (*defs, ast.ClassDef)):
                return expr
            if isinstance(expr, ast.Tuple):
                return tuple(value(x) for x in expr.elts)
            if isinstance(expr, ast.NamedExpr):
                return value(expr.value)
            return values.get(expr)

        for stack, name, op, expr in events[owner]:
            if op == 'list':
                # Keep a shared identity for aliases, with contents local to this replay.
                state[expr, None] = tuple(value(x) for x in expr.elts)
                values[expr] = expr
                continue
            if op == 'index':
                seq = value(expr.value)
                if isinstance(expr.ctx, ast.Load):
                    if isinstance(expr.slice, ast.Constant):
                        values[expr] = item(state, seq, expr.slice.value)
                elif isinstance(seq, ast.List):
                    state[seq, None] = None
                continue
            if op in ('store', 'write'):
                source, path = expr
                binding = value(source)
                for i in path:
                    binding = item(state, binding, i)
                if op == 'write':
                    obj = value(name.value)
                    # Unknown receivers may alias any class with this member.
                    classes = [obj] if isinstance(obj, ast.ClassDef) else [
                        c for c, attr in state if isinstance(c, ast.ClassDef) and attr == name.attr]
                    for cls in classes:
                        cell = (cls, name.attr)
                        exposed.add(cell)
                        state[cell] = binding if cls is obj else None
                    continue
                key = resolve(stack, name, state, True), name
                if name in glob[stack[-1]] or name in outer[stack[-1]]:
                    exposed.add(key)
                state[key] = binding
                if isinstance(source, defs):
                    args = source.args
                    params = args.posonlyargs + args.args
                    for arg, default in zip(reversed(params), reversed(args.defaults)):
                        state[source, arg.arg] = value(default)
                    for arg, default in zip(args.kwonlyargs, args.kw_defaults):
                        state[source, arg.arg] = value(default)
                continue
            if op == 'call':
                target = value(expr)
                if target not in events:
                    # An opaque call may invoke any captured writer, even via a
                    # container, callback or closure whose identity was lost.
                    for cell in exposed:
                        if cell in state:
                            state[cell] = None
                    # Opaque code may also reorder a list through another alias.
                    if name is not None:
                        actuals = [*name.args, *(kw.value for kw in name.keywords)]
                        if isinstance(expr, ast.Attribute):
                            actuals.append(expr.value)
                        for actual in actuals:
                            if isinstance(seq := value(actual), ast.List):
                                state[seq, None] = None
                    if isinstance(target, ast.ClassDef):
                        values[name] = target
                    continue
            else:
                scope = value(expr.value) if op == 'member' else resolve(stack, name, state, False)
                if op == 'member' and not isinstance(scope, ast.ClassDef):
                    continue
                target = state.get((scope, name))
                values[expr] = target
                if expr in callees:
                    continue
            if target not in events or target in active:
                continue
            # Passing a function as a value counts as a static reference. Only
            # calls commit its writes. Defaults were captured at definition time.
            child = state.copy()
            params = target.args.posonlyargs + target.args.args
            if isinstance(expr, ast.Attribute) and params:
                receiver = value(expr.value)
                if isinstance(receiver, ast.ClassDef) and params[0].arg in ('self', 'cls'):
                    child[target, params[0].arg] = receiver
                    params = params[1:]
            if op == 'call' and name is not None:
                for arg, actual in zip(params, name.args):
                    child[target, arg.arg] = value(actual)
                for kw in name.keywords:
                    if kw.arg:
                        child[target, kw.arg] = value(kw.value)
            replay(target, child)
            if op == 'call':
                for cell, binding in child.items():
                    if cell[0] in stack or cell in exposed or isinstance(cell[0], (ast.ClassDef, ast.List)):
                        state[cell] = binding
        active.remove(owner)

    replay(tree, {})
    unused = sorted((fn.name, fn.lineno) for fn in events if fn not in reached)
    check(not unused, 'python unused', unused)
    return len(events) - 1


def blank(s):
    return re.sub(r'[^\n]', ' ', s)


CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:['\"\\ntr]|x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}))'")


def clean(t):
    """Keep positions. Remove nested comments, characters, strings and balanced attributes."""
    out = []
    i = 0
    while i < len(t):
        j = i
        if t.startswith('--', i):
            i = t.find('\n', i)
            if i == -1:
                i = len(t)
        elif t.startswith('/-', i):
            i += 2
            depth = 1
            while depth:
                check(i < len(t), 'comment')
                if t.startswith('/-', i):
                    depth += 1
                    i += 2
                elif t.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif (t[i] == "'" and (i == 0 or not (t[i-1].isalnum() or t[i-1] in "_'!?»"))
              and (literal := CHAR.match(t, i))):
            i = literal.end()
        elif t[i] == '"':
            i += 1
            while i < len(t) and t[i] != '"':
                i += 2 if t[i] == '\\' else 1
            check(i < len(t), 'string')
            i += 1
        elif t[i] == '«':
            i = t.find('»', i) + 1
            check(i > j, 'quote')
            out.append(t[j:i])
            continue
        else:
            out.append(t[i])
            i += 1
            continue
        out.append(blank(t[j:i]))
    s = ''.join(out)
    out = list(s)
    start = depth = 0
    for m in re.finditer(r'«[^»]*»|@\[|\[|\]', s):
        w = m.group()
        if w == '@[' and not depth:
            start = m.start()
            depth = 1
        elif depth and w in ('@[', '['):
            depth += 1
        elif w == ']' and depth:
            depth -= 1
            if depth == 0:
                out[start:m.end()] = blank(s[start:m.end()])
    check(not depth, 'attribute')
    return ''.join(out)


ATOM = r"(?:«[^»\n]+»|[^\W\d][\w'₀-₉]*)"
NAME = rf'{ATOM}(?:\.{ATOM})*'
MOD = r'(?:private|public|protected|noncomputable|partial|opaque|meta|nonrec)'
PROOFS = {'theorem', 'lemma'}
DEFS = {'def', 'abbrev'}
KINDS = PROOFS | DEFS | {'structure', 'inductive', 'class'}
CMD = re.compile(rf'^[ \t]*(?P<mods>(?:{MOD}\s+)*)'
                 rf'(?P<kind>{"|".join(sorted(KINDS))}|namespace|section|end|open|variable|instance|import)\b'
                 rf'(?P<id>(?:\s+(?!(?:namespace|end|open|variable|section|public|private|noncomputable|theorem|lemma|def|abbrev|structure|inductive|instance)\b){NAME})?)', re.M)
TOK = re.compile(rf'{NAME}|:=|=>|←|[^\s]')
IMPORT = re.compile(r'(?m)^[ \t]*(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track87\w*)\b')


def canon(x):
    return re.sub(r'«([^\W\d][\w\']*)»', r'\1', x.strip())


@dataclass
class Decl:
    mod: str
    idx: int
    ns: str
    opened: tuple
    kind: str
    name: str
    private: bool
    protected: bool
    variables: str
    body: str


def qualify(ns, x):
    return x[7:] if x.startswith('_root_.') else '.'.join(filter(None, [ns, x]))


def parse(mod, text):
    s = clean(text)
    cmds = list(CMD.finditer(s))
    keys = Counter(m.group() for m in re.finditer(NAME, s) if m.group() in KINDS | {'opaque', 'instance'})
    for group, error in [(PROOFS, 'proof keyword'), (DEFS, 'definition keyword')]:
        for k in sorted(group):
            check(keys[k] == sum(m['kind'] == k for m in cmds), error, (mod, k))
    for k in KINDS - PROOFS - DEFS:
        check(keys[k] == sum(m['kind'] == k for m in cmds), 'type keyword', (mod, k))
    check(not keys['instance'] and not keys['opaque'], 'unsupported declaration', mod)
    scopes = []
    ns, opened, variables = '', (), ''
    decls = []
    for i, m in enumerate(cmds):
        k, name, mods = m['kind'], canon(m['id']), m['mods'].split()
        end = cmds[i+1].start() if i+1 < len(cmds) else len(s)
        body = s[m.end():end]
        rest = s[m.end('kind'):end]
        if k in ('namespace', 'section'):
            scopes.append((ns, opened, variables))
            if k == 'namespace':
                ns = qualify(ns, name)
        elif k == 'end':
            check(scopes, 'scope', mod)
            ns, opened, variables = scopes.pop()
        elif k == 'open':
            line = rest.strip().split('\n')[0]
            if not re.search(r'\b(scoped|only|in|hiding|renaming)\b|[()]', line):
                for op in line.split():
                    if re.fullmatch(NAME, op):
                        opened += (canon(op),)
                    else:
                        break
        elif k == 'variable':
            variables += '\n' + rest
        elif k in KINDS:
            check(name and name not in KINDS, 'name', (mod, k, name))
            full = qualify(ns, name)
            check(full.startswith(BASE + '.'), 'namespace', full)
            decls.append(Decl(mod, i, ns, opened, k, full, 'private' in mods,
                              'protected' in mods, variables, body))
    return decls, set(IMPORT.findall(s)), s


def closure(imports):
    seen = {}
    for mod in imports:
        stack = list(imports[mod])
        seen[mod] = set()
        while stack:
            a = stack.pop()
            check(a in imports and a != mod, 'import', a)
            if a not in seen[mod]:
                seen[mod].add(a)
                stack.extend(imports[a])
    return seen


def contexts(ns):
    parts = ns.split('.') if ns else []
    return ['.'.join(parts[:i]) for i in range(len(parts), -1, -1)]


def bindings(d):
    """Conservative binder scopes for the source subset used here.

    A name used in dot notation needs an explicit visible receiver type. End
    that evidence at dedentation, enclosing delimiters or the next branch.
    """
    source = d.variables + '\n' + d.body
    matches = list(TOK.finditer(source))
    tokens = [canon(m.group()) for m in matches]
    lines = source.split('\n')
    offsets, cursor = [], 0
    for line in lines:
        offsets.append(cursor)
        cursor += len(line) + 1
    line_ids, row = [], 0
    for m in matches:
        while row+1 < len(offsets) and offsets[row+1] <= m.start():
            row += 1
        line_ids.append(row)
    indent = [len(line)-len(line.lstrip()) for line in lines]
    count = len(tokens)
    stack, level, close = [], [], {}
    for i, tok in enumerate(tokens):
        level.append(len(stack))
        if tok in ('(', '[', '{', '⦃', '⟨'):
            stack.append(i)
        elif tok in (')', ']', '}', '⦄', '⟩') and stack:
            close[stack.pop()] = i
    head = next((i for i, m in enumerate(matches) if m.start() > len(d.variables)), count)
    split = next((i for i in range(head, count) if level[i] == 0 and
                  tokens[i] in (':', ':=', 'where', '|')), count)
    intervals, skip = {}, set()

    closing = {')', '}', ']', '⟩', '⦄'}

    def boundary(at, block=False, arms=False):
        """Find the end of a command, or of its enclosing tactic block.
        Use the initiating command's indentation even for multiline headers.
        """
        row, depth, word = line_ids[at], level[at], tokens[at]
        margin = indent[row]
        inline = False
        for j in range(at-1, -1, -1):
            if line_ids[j] != row or level[j] < depth:
                break
            if level[j] == depth and tokens[j] in ('by', '=>', '·'):
                inline = True
                break
        if not block and word in ('let', 'have', 'obtain', 'suffices', 'rcases'):
            # Inline tactics (e.g. after a bullet) can start farther right.
            margin = matches[at].start() - offsets[row]
        tactic = word in ('case', '|', 'next')
        for j in range(at+1, count):
            other, tok = line_ids[j], tokens[j]
            if level[j] < depth or (level[j] == depth and tok in closing):
                return j
            if level[j] != depth:
                continue
            if other != row and indent[other] < margin:
                return j
            if line_ids[j-1] != other and indent[other] == margin and (not block or inline):
                if not (arms and tok == '|'):
                    return j
            if tok in ('|', '·', 'case', 'next') and (other == row or indent[other] <= margin):
                if not (block and not inline) and not arms and word != 'rcases':
                    return j
            if tok == ',' and depth and block:
                return j
            if tok == 'by' and word in ('have', 'let', 'suffices', 'obtain'):
                tactic = True
            if not block and not tactic and tok in (';', 'in'):
                return j
        return count

    def find(at, end, stops):
        return next((j for j in range(at+1, end)
                     if level[j] == level[at] and tokens[j] in stops), end)

    def record(i, end, typ='', start=None):
        skip.add(i)
        if tokens[i] != '_':
            intervals.setdefault(tokens[i], []).append((i if start is None else start, end, typ))

    def receiver(colon, limit):
        # A function or product involving Box is not itself a Box.
        if colon+1 >= limit or tokens[colon] != ':':
            return ''
        stop = find(colon, limit, {':=', '←'})
        if find(colon, stop, {'→', '×', '∧', '∨', '=', '↔'}) != stop:
            return ''
        return tokens[colon+1]

    def pattern(lo, hi, end, start=None):
        """Descend through constructor patterns and mixed binder groups.
        A type on a tuple is not a type on any one of its components.
        """
        i = lo
        while i < hi:
            if i in close:
                pattern(i+1, min(hi, close[i]), end, start)
                i = close[i]+1
            elif tokens[i] in (':', ':=', '←', '∈', '<', '>', '≤', '≥', 'using'):
                break
            elif re.fullmatch(ATOM, tokens[i]):
                j = i+1
                while j < hi and re.fullmatch(ATOM, tokens[j]):
                    j += 1
                typ = receiver(j, hi)
                for k in range(i, j):
                    record(k, end, typ, start)
                i = j
            else:
                i += 1

    pattern(0, head, count)
    pattern(head, split, count)
    for i, word in enumerate(tokens):
        if i in skip:
            continue
        if word == '{' and i in close:
            # The base expression before "with" is a use. Field labels are not.
            for z in range(i+1, close[i]):
                if level[z] == level[i]+1 and tokens[z-1] in ('with', ',') and tokens[z+1] in (':=', ',', '}'):
                    skip.add(z)
        if word in ('fun', 'λ', '∀', '∃', '∑', '∏', '∫'):
            end = boundary(i)
            sep = '=>' if word in ('fun', 'λ') else ','
            j = find(i, end, {sep})
            if j < end:
                pattern(i+1, j, find(j, end, {','}))
        elif word in ('have', 'let', 'obtain', 'suffices'):
            # Parameters belong only to the local declaration. Its result
            # enters scope after the RHS, through the containing tactic block.
            end, rhs = boundary(i, True), boundary(i)
            j = i+1
            if j < rhs and tokens[j] in ('rec', 'mut'):
                j += 1
            stop = find(i, rhs, {':', ':=', '←'})
            if j >= stop:
                continue
            if (word == 'obtain' and j+1 < stop) or j in close or tokens[j] in ('some', '.'):
                pattern(j, stop, end, rhs)
            elif re.fullmatch(ATOM, tokens[j]):
                typ = receiver(stop, rhs) if j+1 == stop else ''
                record(j, end, typ, rhs)
                pattern(j+1, stop, rhs)
        elif word in ('rcases', 'cases', 'induction', 'match', 'if'):
            end = boundary(i, True)
            if i+2 < end and tokens[i+2] == ':':
                record(i+1, boundary(i, arms=word in ('cases', 'induction', 'match')))
            if word in ('rcases', 'cases', 'induction'):
                # An indented "with" is a continuation of the original command.
                rhs = boundary(i)
                j = find(i, rhs, {'with'})
                if j+1 < rhs and tokens[j+1] != '|':
                    stop = find(j, rhs, {'=>', '<', 'at'})
                    pattern(j+1, stop, end, stop)
        elif word in ('|', 'case', 'next'):
            end = boundary(i)
            arrow = find(i, end, {'=>', ':='})
            if arrow < end and tokens[arrow] == '=>':
                pattern(i+1, arrow, end)
        elif word in ('intro', 'intros', 'rintro', 'rename_i', 'funext', 'ext', 'choose'):
            pattern(i+1, boundary(i), boundary(i, True))
        elif word in ('by_cases', 'by_contra', 'set', 'for') and i+1 < count:
            if re.fullmatch(ATOM, tokens[i+1]):
                record(i+1, boundary(i, True))
    for spans in intervals.values():
        spans.sort(key=lambda span: span[0])
    return tokens, intervals, skip


def in_scope(intervals, name, i):
    return next((t for a, b, t in reversed(intervals.get(name, ())) if a <= i < b), None)


def methods(decls):
    fields = {}
    for d in decls:
        if d.kind in {'structure', 'class', 'inductive'}:
            fields[d.name] = {canon(x) for x in re.findall(
                rf'(?:^|\bwhere\s+|[;\n])\s*(?:\|\s*)?({ATOM})\s*(?=[:(⦃\{{\[])', d.body)}
    return fields


def references(d, visible, fields):
    tokens, intervals, skip = bindings(d)
    ctx = contexts(d.ns)
    opens = [qualify(c, op) for op in d.opened for c in ctx]

    def resolve(w):
        for c in ctx + opens:
            full = qualify(c, w)
            if full in visible and not (visible[full].protected and '.' not in w):
                return full
        return None

    for i, w in enumerate(tokens):
        if i in skip or not re.fullmatch(NAME, w):
            continue
        nxt = tokens[i+1] if i+1 < len(tokens) else ''
        if nxt in (':=', ':', '←') or (i and tokens[i-1] in ('.', '\x60')):
            continue
        root, dot, method = w.partition('.')
        typ = in_scope(intervals, root, i)
        if typ is not None:
            if dot and '.' not in method and typ:
                owner = None if in_scope(intervals, typ, i) is not None else resolve(typ)
                if owner in fields and method not in fields[owner]:
                    target = qualify(owner, method)
                    if target in visible:
                        yield target
            continue
        if dot and root != '_root_' and (value := resolve(root)) and visible[value].kind in DEFS:
            yield value
            continue
        if target := resolve(w):
            yield target


def balanced(names, statement):
    if len(names) == 1:
        return ('type_of%@' if statement else '@') + names[0].removeprefix(BASE + '.')
    left, op, right = ('(', '∧', ')') if statement else ('⟨', ',', '⟩')
    k = len(names)//2
    return left + balanced(names[:k], statement) + op + balanced(names[k:], statement) + right


def inventory(files, audit=None, cap=True):
    parsed = {k: parse(k, v) for k, v in files.items()}
    imports = closure({k: p[1] for k, p in parsed.items()})
    ds = [d for p in parsed.values() for d in p[0]]
    pubs = [d.name for d in ds if d.kind in PROOFS and not d.private and d.mod != 'Track87']
    check(len(set(pubs)) == len(pubs), 'duplicate')
    if cap:
        check('Track87' in parsed and imports['Track87'] == set(parsed) - {'Track87'}, 'umbrella imports')
        umbrella = parsed['Track87'][0]
        check(len(umbrella) == 1 and umbrella[0].kind == 'theorem' and not umbrella[0].private
              and umbrella[0].name == BASE + '.' + MASTER, 'master')
        ty, sep, pf = umbrella[0].body.partition(':=')
        actual = [qualify(BASE, canon(w)) for w in re.findall(rf'type_of%\s*@({NAME})', ty)]
        witnesses = [qualify(BASE, canon(w)) for w in re.findall(rf'@({NAME})', pf)]
        check(sep and sorted(actual) == sorted(pubs), 'coverage', sorted(set(pubs) ^ set(actual)))
        check(witnesses == actual, 'proof constants')
        check(parsed['Track87'][1] == set(parsed) - {'Track87'}, 'direct imports')
        check(''.join(ty.split()) == ':' + balanced(actual, True), 'statement tree')
        check(''.join(pf.split()) == balanced(actual, False), 'proof tree')
        if audit is not None:
            for mark in ['importAll := true', 'level := .private', 'trustLevel := 0',
                         'Meta.isDefEq ty wanted', 'pf.isConstOf n', 'getProjectionFnInfo?',
                         'declRangeExt.find?', 'dependencies env roots', 'usedDefinitions env names cap 67',
                         'usedDefinitions env (Std.HashSet.ofList locals) `main 8', 'distinct kernel names',
                         'Parser.parseCommand', 'input.atEnd tail.pos', 'Trailing code after final audit command',
                         'isGeneratedHelper', BASE + '.' + MASTER]:
                check(mark in audit, 'audit roster', mark)
    used = set()
    fields = methods(ds)
    for d in ds:
        visible = {a.name: a for a in ds
                   if (a.mod == d.mod and a.idx < d.idx) or (a.mod in imports[d.mod] and not a.private)}
        for full in references(d, visible, fields):
            used.add((visible[full].mod, full))
    unused = [(d.mod, d.name) for d in ds if d.kind in DEFS and (d.mod, d.name) not in used]
    check(not unused, 'unused', unused)
    return ds, pubs


def python_controls(reject):
    dead = 'def dead(): pass\n'
    method = 'class C:\n    def dead(self): pass\n'
    for body in [
        'C.dead = 1\n_ = C.dead', 'del C.dead\n_ = C.dead', 'C.dead += 1\n_ = C.dead',
        'D = C\nD.dead = 1\n_ = D.dead', 'D = C\ndel D.dead\n_ = C.dead',
        '    dead = 1\n_ = C.dead', '    def dead(self): pass\n_ = C.dead',
        'D, _ = C, 0\nD.dead: int = 1\n_ = C.dead', '[C][0].dead = 1\n_ = C.dead',
        'def reset(): C.dead = 1\nr = reset\nr()\n_ = C.dead',
        'def reset(cls): del cls.dead\nreset(C)\n_ = C.dead',
        'class D: pass\nr = [D, C]\nr.reverse()\nr[0].dead = 1\n_ = C.dead',
    ]:
        reject('python unused', python_inventory, method + body)
    reset = dead + 'def reset():\n    global dead\n    dead = 0\n'
    for call in [
        'r = reset\nr()', 'r, _ = reset, 1\nr()', 'r = [reset]\nr[0]()', '[reset][0]()',
        'r = reset\ns = r\nr = 0\ns()', 'def run(fn=reset): fn()\nrun()',
        'def run(*, fn=reset): fn()\nrun()', 'def run(fn): fn()\nrun(reset)',
        'r = {"f": reset}\nr["f"]()', 'opaque(reset)', 'r = reset\nopaque()',
        'def pure(): pass\nr = [pure]\ns = r\ns[0] = reset\nr[0]()',
        'class C:\n    r = reset\nC.r()', 'r = reset\ndef run(): r()\nrun()',
    ]:
        reject('python unused', python_inventory, reset + call + '\n_ = dead')
    reject('python unused', python_inventory, reset + '_ = dead')
    reject('python unused', python_inventory, reset.replace('dead = 0', 'del dead') + 'r = reset\nr()\n_ = dead')
    for call in ['r = reset; r()', 'r, = [reset]; r()', 'opaque(reset)']:
        reject('python unused', python_inventory, 'def f():\n def dead(): pass\n def reset():\n  nonlocal dead\n'
               '  dead = 0\n ' + call + '\n return dead\nf()')
    reject('python unused', python_inventory, 'def invoke(fn): fn()\ndef outer():\n def dead(): pass\n'
           ' def reset():\n  nonlocal dead\n  del dead\n invoke(reset)\n return dead\nouter()')
    for expr in ['setattr(C, "dead", 1)', 'delattr(C, "dead")', 's = setattr; s(C, "dead", 1)',
                 'import builtins; g = getattr; g(builtins, "setattr")(C, "dead", 0)',
                 'globals()["C"] = 1', 'locals().clear()', 'exec("C.dead = 1")', 'eval("0")']:
        reject('python dynamic', python_inventory, method + expr + '\n_ = C.dead')
    python_inventory(reset + 'r = reset\n_ = dead')
    python_inventory(reset + 'r = reset\ndef pure(): pass\npure()\n_ = dead')
    python_inventory('class C:\n def live(self): return 1\n_ = C.live')
    python_inventory('class C:\n def live(self): return 1\nD = C\nD().live()')
    python_inventory('class C:\n def live(self): return self.helper()\n def helper(self): return 1\nC().live()')
    python_inventory('def f(): return g()\ndef g(): return f()\nf()')
    for call in ['r, _ = install, 0; r()', 'r = [install]; r[0]()', 'def run(fn=install): fn()\nrun()']:
        python_inventory('def install():\n global live\n def live(): pass\n' + call + '\nlive()')
    for body in [
        '[dead for dead in (0,)]', '{dead for dead in (0,)}', '{dead: dead for dead in (0,)}',
        '(dead for dead in (0,))', '[dead for x in () for dead in () if dead]',
        'lambda dead=1: dead', 'lambda *, dead=1: dead', '(lambda x=(dead := 1): dead)',
        'match v:\n case dead: dead', 'match v:\n case [*dead]: dead',
        'match v:\n case {**dead}: dead', 'match v:\n case _ as dead if dead: dead',
        'try: pass\nexcept Exception as dead: dead', 'import dead\ndead', 'from m import x as dead\ndead',
        'dead = 1\ndead', 'dead: int = 1\ndead', 'del dead\ndead', 'for dead in xs: dead',
        'with ctx as dead: dead', '(dead := 1)\ndead', '[(dead := x) for x in xs]\ndead',
        'dead, x = pair\ndead', 'def dead(): pass\ndead()', 'async def dead(): pass\ndead',
        'class dead: pass\ndead', 'class C:\n dead = 1\n y = dead',
        'def f():\n global dead\n dead = 1\nf()\ndead',
        'def f(): return dead\ndead = 1\nf()', 'def f():\n global dead\n dead = 1\n return dead\nf()',
        'def f():\n return dead\n dead = 1\nf()', 'def f():\n def dead(): pass\n return dead\nf()',
        'def f():\n async def dead(): pass\n return dead\nf()', 'def f():\n class dead: pass\n return dead\nf()',
        'def f():\n dead = 1\n def g():\n  nonlocal dead\n  return dead\n return g()\nf()',
        'def f():\n async def g(x=(dead := 1)): return dead\n return g\nf()',
        'def f():\n return (lambda x=(dead := 1): dead)\nf()',
    ]:
        reject('python unused', python_inventory, dead + body)
    reject('python unused', python_inventory, 'def f():\n def dead(): pass\n def g():\n  nonlocal dead\n'
           '  dead = 1\n g()\n return dead\nf()')
    for stmt in ['import dead', 'from m import x as dead', 'dead = 1', 'del dead',
                 'for dead in xs: pass', 'with ctx as dead: pass', 'match x:\n  case dead: pass',
                 'try: pass\n except Exception as dead: pass', '(dead := 1)', 'def dead(): pass']:
        reject('python unused', python_inventory, 'def f():\n def dead(): pass\n ' + stmt + '\n return dead\nf()')
    for text in [
        'def deco(f): return f\n@deco\ndef f(): pass\nf()',
        'def helper(): pass\nasync def f(x=helper): return x\na = f',
        'def f(): pass\ng = f\nf = 1\ng()', 'def f(): pass\nf()\ndef f(): pass\nf()',
        'def f():\n def g(): pass\n h = g\n g = 1\n return h\nf()',
        'def f():\n def g(): pass\n def h():\n  nonlocal g\n  return g\n return h()\nf()',
        'def run(): return g()\ndef g(): pass\nrun()\ndef g(): pass\nrun()',
        'def f():\n global g\n def g(): pass\nf()\ng()',
        'def f(): return g()\ndef g(): pass\nf()', 'class C:\n def f(self): pass\nC().f()',
    ]:
        python_inventory(text)
    for body in [
        '[dead for dead in dead()]', '{x: dead for x in xs}', '(x for x in xs if dead)',
        'lambda dead=dead: dead', 'lambda *, dead=dead: dead', '(lambda x=(dead := dead): x)',
        'match dead:\n case dead: pass', 'match v:\n case [*xs]: dead', 'match v:\n case {**xs}: dead',
        'try: pass\nexcept dead as dead: pass', 'dead()\nimport dead', 'dead()\nfrom m import x as dead',
        'dead = dead()', 'dead()\ndel dead', 'for dead in dead(): pass', 'with dead() as dead: pass',
        '(dead := dead())', 'class dead(dead): pass', '@dead\nclass C: pass', 'class C(metaclass=dead): pass',
        'class C:\n dead = 1\n def f(self): return dead\nC().f()', 'def f():\n global dead\n return dead\nf()',
        'def f():\n def g(dead=dead): return dead\n return g\nf()', 'def f(): return dead\nf()\ndead = 1',
    ]:
        python_inventory(dead + body)
    for prefix in ('def ', 'async def '):
        for sig in ('(dead=dead)', '(*, dead=dead)', '(dead: dead)', '(*dead: dead)', '(**dead: dead)', '() -> dead'):
            python_inventory(dead + prefix + 'f' + sig + ': pass\nf')
        python_inventory(dead + '@dead\n' + prefix + 'f(): pass\nf')
    if hasattr(ast, 'TypeAlias'):
        for body in ['type dead = int\ndead', 'type A[dead] = list[dead]',
                     'def f[dead](x: dead): return dead\nf', 'class C[dead](dead): x = dead',
                     'def f():\n type dead = int\n return dead\nf()']:
            reject('python unused', python_inventory, dead + body)
        for body in ['type A = dead', 'type A[T: dead] = list[T]', 'def f[T: dead](): pass\nf',
                     '@dead\nclass C[dead]: pass', 'type A[dead] = dead\ndead()']:
            python_inventory(dead + body)
        if hasattr(ast.TypeVar, 'default_value'):
            python_inventory(dead + 'type A[T = dead] = list[T]')


def controls(files, audit):
    rejected = Counter()

    def reject(kind, fn, *args):
        try:
            fn(*args)
        except Failure as e:
            check(str(e).split(':')[0] == kind, 'control category', (kind, e))
            rejected[kind] += 1
        else:
            raise Failure(f'control accepted: {kind} {str(args[0])[:170]}')

    def sample(src, other='', via=''):
        fs = {'Track87A': 'namespace ' + BASE + '\n' + src}
        if other:
            fs['Track87B'] = other
        if via:
            fs['Track87C'] = via
        return inventory(fs, cap=False)

    python_controls(reject)
    start = 'namespace ' + BASE + '\n'
    imp = 'public import RhoFloor.Frontier.Track87A\n'
    prefix = '@[foo [x, [1, 2]] "x]"]\n@[bar] public\n noncomputable\n'
    attr = prefix + 'def\n «loose name» := 4\n'
    sample(attr + 'theorem ok : «loose name» = 4 := rfl')
    for k in ('theorem', 'lemma', 'abbrev', 'def'):
        reject('proof keyword' if k in PROOFS else 'definition keyword', sample,
               f'unknown {k} skipped := 0')
        if k in PROOFS:
            reject('coverage', inventory, dict(files, Track87Family=files['Track87Family'] +
                   '\n' + start + prefix + k + '\n «new claim» : True := trivial\n'))
        else:
            reject('unused', sample, attr.replace('def', k))
    for k in BANNED:
        reject('token', hygiene, 'Test.lean', '-- ' + k.upper())
    reject('python unused', python_inventory, 'def dead(): return dead()')
    reject('url', hygiene, 'a.md', 'fiLE:' + '//x')
    reject('length', hygiene, 'a.lean', '\n' * 1500)
    reject('python unused', python_inventory, 'def dead(): pass')
    for txt, kind in [('/-', 'comment'), ('@[a [b]', 'attribute'), ('«foo', 'quote'), ('"', 'string')]:
        reject(kind, sample, txt)
    mm = files['Track87']
    reject('master', inventory, dict(files, Track87=mm.replace(MASTER, 'decoy')))
    reject('proof constants', inventory, dict(files, Track87=mm.replace('⟨@', '⟨@wrong.')))
    reject('audit roster', inventory, files, audit.replace('importAll := true', 'importAll := false'))
    reject('import', sample, 'import RhoFloor.Frontier.Track87A')
    reject('import', sample, 'import RhoFloor.Frontier.Track87Z')
    reject('namespace', sample, 'end\nnamespace Fake\ntheorem miss : True := trivial')
    src = 'def dead := 1\n'
    use = 'theorem test : dead = 1 := rfl'
    reject('unused', sample, use + '\n' + src)
    reject('unused', sample, 'def dead := dead')
    reject('unused', sample, src, start + use)
    reject('unused', sample, 'private ' + src, imp + start + use)
    reject('unused', sample, src, imp + start + 'namespace Other\nend\nend\nnamespace ' +
           BASE + 'X\nopen scoped ' + BASE + '\nend\n' + start + 'theorem t : True := trivial')
    sample(src, imp, 'import RhoFloor.Frontier.Track87B\n' + start + use)
    sample(src, imp + start + use)
    sample('protected ' + src + 'theorem ok : _root_.RhoFloor.Track87.dead = 1 := rfl')
    for ref in ['-- dead', '/- /- dead -/ dead -/', '"dead"', 'Other.dead', 'x.dead', '.dead',
                'let dead := 0\n  exact dead', 'fun dead => dead', 'fun (dead : ℕ) => dead',
                '∀ dead, dead = dead', '∃ dead : Nat, dead = dead', '∑ dead ∈ s, dead',
                'by intro dead\n   exact dead', 'by have dead := 0\n   exact dead',
                'by obtain ⟨dead,h⟩ := x\n   exact dead', 'f (dead := 1)', '{ dead := 0 }',
                'let dead : Nat := 1\n  exact dead.succ', 'if dead : True then dead else h',
                'match x with | dead => dead', 'let x := 1\n  exact x.dead',
                'fun x : Other => x.dead', 'by exact Foo.dead', 'f (dead\n := 1)']:
        reject('unused', sample, src + 'theorem t : True := ' + ref)
    for binder in ['(dead : ℕ)', '{dead : ℕ}', '[dead : Foo]', '(a dead b : ℕ)']:
        reject('unused', sample, src + 'theorem t ' + binder + ' : dead = dead := rfl')
    sub = 'namespace S\n' + src + 'end S\n'
    reject('unused', sample, sub + use)
    reject('unused', sample, sub + 'open S hiding dead\n' + use)
    reject('unused', sample, sub + 'open S (other)\n' + use)
    reject('unused', sample, sub + 'open scoped S\n' + use)
    reject('unused', sample, sub + 'section\nopen S\nend\n' + use)
    reject('unused', sample, sub + 'theorem t (S : Nat) : S.dead = 1 := rfl')
    reject('unused', sample, sub + 'def S := 1\ntheorem t : S.dead = 1 := rfl')
    reject('unused', sample, sub.replace('def', 'protected def') + 'open S\n' + use)
    sample(sub + 'open S\n' + use)
    sample(sub + use.replace('dead', 'S.dead'))
    structure = 'structure Box where\n  val : Nat\n'
    method = 'protected def Box.dead (x : Box) := x.val\n'
    call = 'theorem t (x : Box) : x.dead = 0 := rfl'
    sample(structure + method + call)
    sample(structure + method + 'variable {x : Box}\n' + call.replace('(x : Box)', ''))
    sample(structure + method + call.replace('x : Box', 'x : RhoFloor.Track87.Box'))
    for bad in [method + call, structure + method + call.replace(': Box', ': Nat'),
                structure + method + call.replace('x.dead', 'y.dead'),
                structure + '  dead : Nat\n' + method + call,
                structure + method + 'theorem t (x : Box) : True := by let x := 0\n  exact x.dead',
                structure + method + 'def x : Box := b\ntheorem t : x.dead = 0 := rfl',
                structure + call + '\n' + method, structure + method + 'theorem t : True := by exact dead',
                structure + method + 'theorem t (Box : Nat) : Box.dead = 0 := rfl',
                structure + method + call.replace('x.dead', 'x.val.dead')]:
        reject('unused', sample, bad)
    reject('unused', sample, structure + method, start + call)
    reject('unused', sample, structure + method + call.replace('(x : Box)', '(Box : Type) (x : Box)'))
    reject('unused', sample, structure + method + call.replace('(x : Box)', '(x : Other.Box)'))
    reject('unused', sample, structure + method + call.replace('x.dead', 'x.nope'))
    reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by\n  let x : Nat := 0\n  exact x.dead')
    reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by exact (fun x => x.dead) 7')
    reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by exact (fun ⟨x,y⟩ => x.dead) z')
    reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by exact (x.dead := 1)')
    reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by exact Box.other')
    reject('unused', sample, src + 'theorem t : True := by let ⟨dead,x⟩ := pair\n  exact dead')
    reject('unused', sample, src + 'theorem t : True := by exact (fun ⟨dead,x⟩ => dead) pair')
    reject('unused', sample, src + 'theorem t : True := by exact (foo := dead := 0)')
    reject('unused', sample, 'private ' + prefix.replace('public', '') + 'abbrev\n «unseen» := 1')
    sample(structure + method, imp + start + call)
    sample('private noncomputable def\n «live» := 1\nprivate lemma witness : live = 1 := rfl')
    sample(sub + 'namespace S.Inner\n' + use)
    for ref in ['by by_cases dead : True\n  · exact dead\n  · exact dead',
                'fun (dead) => dead', 'fun (x) (dead) => dead',
                'match x with | some (dead) => dead | none => 1',
                'match x with | .some dead => dead | _ => 1',
                'by let dead := 1; exact { dead with field := 0 }',
                '{ obj with dead := 1 }', '{ obj with dead }',
                'by have dead : Nat := 0; exact { dead with x := 1 }']:
        reject('unused', sample, src + 'theorem witness : True := ' + ref)
    for headarg in ['dead', '(dead)', '(p : ℕ) dead', 'dead x', 'x dead (a : α)']:
        reject('unused', sample, src + 'def f ' + headarg + ' := dead\ntheorem ok : f x = x := rfl')
    for body in ['have h := by\n    let x : Box := v\n    exact True.intro\n  exact x.dead',
                 '· let x : Box := v\n    trivial\n  · exact x.dead',
                 'match v with | some x => x.dead | _ => 0',
                 'exact (fun (x) => x.dead) 0',
                 'have y := (fun (x : Box) => x.val) v\n  exact x.dead']:
        reject('unused', sample, structure + method + 'theorem t (x : Nat) : True := by\n  ' + body)
    sample(structure + method + 'theorem t : True := by\n  let x : Box := b\n  exact x.dead')
    sample(structure + method + 'theorem t (x : Box) : True := by\n  have a := by\n    let x : Nat := 0\n    exact x\n  exact x.dead')
    sample(src + 'theorem t : True := { dead with f := 1 }')
    sample(src + 'theorem t : True := { obj with f := dead }')
    reject('unused', sample, 'def hn := 1\nprivate theorem ok (N : Nat) (h : 1 ≤ N) : 1 ≤ N := by\n'
           '  have aux (hn : 1 ≤ N) : 1 ≤ N := hn\n  exact aux h')
    proof = 'private theorem ok : True := by\n  '
    for body in [
        'have ⟨dead, _⟩ : True ∧ True := ⟨trivial, trivial⟩\n  exact dead',
        'let ⟨dead, _⟩ : True ∧ True := ⟨trivial, trivial⟩\n  exact dead',
        'obtain ⟨⟨dead, _⟩, _⟩ := h\n  exact dead',
        'obtain\n    ⟨dead, _⟩ : True ∧ True := pair\n  exact dead',
        'have\n    aux (dead : True) : True := dead\n  exact aux trivial',
        'let\n    aux (a : Nat) (dead : True) := dead\n  exact aux 1 trivial',
        'rcases h\n    with ⟨dead, _⟩\n  exact dead',
        'rcases\n    h\n    with\n      ⟨_, ⟨dead, _⟩⟩\n  exact dead',
        'cases h\n    with dead other\n  exact dead',
        'cases h\n    with\n  | intro dead _ => exact dead',
        'induction n\n    with\n  | zero => trivial\n  | succ _ dead => exact dead',
        'induction n\n  case zero => trivial\n  case succ _ dead => exact dead',
        'match dead : n with | _ => exact dead', 'match dead : n with\n  | _ => exact dead',
        'cases dead : n with\n  | zero => exact dead', 'induction dead : n with\n  | zero => exact dead',
        'case succ _ dead => skip; exact dead', 'match x with | some dead => skip; exact dead | _ => trivial',
        'rcases h with ⟨dead, _⟩ | ⟨dead, _⟩\n  · exact dead\n  · exact dead',
        'rcases h with ⟨dead, _⟩ <;> exact dead',
        'have aux (dead : True) : True := by\n    skip; exact dead\n  exact aux h',
        'obtain ⟨dead, _⟩ := h\n  constructor\n  · exact dead\n  · exact dead',
        'case succ\n    _ dead =>\n    exact dead',
        'exact (fun (a : Nat) dead => dead) 1 trivial',
        'exact (fun dead (a : Nat) => dead) trivial 1',
        'exact (fun (a : Nat) dead (b : Nat) => dead) 1 trivial 2',
        'match a with | some (some dead) => exact dead | _ => trivial',
        'match a with | .cons dead _ => exact dead | _ => trivial',
        'match\n    a\n    with\n  | .some (.some dead) => exact dead\n  | _ => trivial',
        'match a with\n  | .cons ⟨_, dead⟩ _ => exact dead\n  | _ => trivial',
        'rintro ⟨⟨dead, _⟩, _⟩\n  exact dead',
    ]:
        reject('unused', sample, src + proof + body)
    for body in [
        'let x : Box → Nat := f\n  exact x.dead', 'have x : Box × Nat := b\n  exact x.dead',
        'have h (x : Nat) := x.dead\n  trivial', 'let f (x) := x.dead\n  trivial',
        'rcases pair\n    with ⟨x, _⟩\n  exact x.dead',
        'obtain\n    ⟨x, _⟩ := pair\n  exact x.dead',
        'let\n    ⟨x, _⟩ : Nat × Nat := pair\n  exact x.dead',
        'have\n    ⟨x, _⟩ : Nat × Nat := pair\n  exact x.dead',
        'case succ _ x => exact x.dead', 'cases h with\n  | intro x _ => exact x.dead',
        'induction n with\n  | succ _ x => exact x.dead',
        'match v with | some (some x) => exact x.dead | _ => trivial',
        'exact (fun (a : Nat) x => x.dead) a b', 'exact (fun x (a : Nat) => x.dead) b a',
    ]:
        reject('unused', sample, structure + method + 'theorem t (x : Box) : True := by\n  ' + body)
    for body in [
        'have h (x : Box) := x.val\n  exact x.dead',
        'have h := (by let x : Box := b; exact x.val)\n  exact x.dead',
        'have h := (let x : Box := b; x.val)\n  exact x.dead',
        'have h := by\n    have x : Box := b\n    exact x.val\n  exact x.dead',
        'have h := by\n    let\n      x : Box := b\n    exact x.val\n  exact x.dead',
        'case a =>\n    let x : Box := b\n    trivial\n  case b => exact x.dead',
        'match v with\n  | some v =>\n    let x : Box := b\n    trivial\n  | _ => exact x.dead',
        'exact (fun (x : Box) => x.val) x.dead',
    ]:
        reject('unused', sample, structure + method + 'theorem t (x : Nat) : True := by\n  ' + body)
    for body in [
        'have h (x : Nat) := x\n  exact x.dead',
        'have h := (let x : Nat := 1; x)\n  exact x.dead',
        'have h := by\n    rcases v\n      with ⟨x, _⟩\n    exact x\n  exact x.dead',
        'match v with | some x => trivial | _ => exact x.dead',
        'case a =>\n    let x : Nat := 0\n    trivial\n  case b => exact x.dead',
        'let x : Nat := x.dead\n  trivial',
    ]:
        sample(structure + method + 'theorem t (x : Box) : True := by\n  ' + body)
    sample(structure + method + proof + 'obtain x : Box := b\n  exact x.dead')
    sample(structure + method + proof + 'have aux (x : Box) : True := by\n    exact x.dead\n  exact aux b')
    sample(src + proof + 'cases h with\n  | intro a b => exact dead')
    sample(src + proof + 'match dead : n with\n  | _ => trivial\n  exact dead')
    sample(src + proof + 'let dead := dead\n  trivial')
    sample(src + proof + 'have aux (dead : Nat) : Nat := dead\n  exact aux dead')
    char = """example : Char := '"'\n"""
    sample(char)
    for literal in (r"""'c'""", r"""'"'""", r"""'\''""", r"""'\\'""", r"""'\n'""", r"""'\t'""",
                    r"""'\r'""", r"""'\x22'""", r"""'\u0022'""", r"""'\U00000022'"""):
        check(clean(literal) == blank(literal), 'character', literal)
    check(clean("h' f'' h'a'") == "h' f'' h'a'", 'apostrophes')
    for kind in ('lemma', 'theorem'):
        ghost = f'@[simp] public protected {kind} ghost : (1 : Nat) + 1 = 2 := rfl\n'
        for suffix in ('', char):
            reject('coverage', inventory, dict(files, Track87Family=files['Track87Family'] +
                   '\n' + start + char + ghost + suffix))
    reject('statement tree', inventory, dict(files, Track87=mm.replace('∧', '∨', 1)))
    reject('proof tree', inventory, dict(files, Track87=mm.replace('⟨@', '⟨id @', 1)))
    for word in ('opaque', 'instance'):
        reject('unsupported declaration', sample, word + ' h : True := trivial')
    reject('type keyword', sample, 'unparsed structure X where')
    reject('python unused', python_inventory, 'def dead(): pass\ndef g(dead): return dead()\ng(None)')
    reject('python unused', python_inventory, 'def f():\n    def f(): pass\n    return 1\nf()')
    reject('unused', sample, src + 'theorem t : True := by\n  by_cases dead : p\n  · trivial\n  · exact dead')
    reject('unused', sample, structure + method + 'theorem t : True := by\n  have y := by\n    let x : Box := b\n    trivial\n  exact x.dead')
    reject('unused', sample, structure + method + 'theorem f (x : Box) : True := by\n  let x : Nat := 1\n  exact x.dead')
    reject('unused', sample, structure + method + 'theorem f (x : Box) : True := by\n  exact match v with | some x => x.dead | none => 0')
    reject('unused', sample, structure + method + 'theorem f (x : Box) : True := by\n  exact (fun (x) => x.dead) b')
    reject('unused', sample, src + 'def m (x : Nat) := { x with dead := 0 }\ntheorem t : m 2 = 0 := rfl')
    reject('unused', sample, src + 'def foo dead := { dead with a := 1 }\ntheorem t : foo b = b := rfl')
    reject('unused', sample, 'def dead := 1\nprivate theorem t : True := trivial', imp + start + 'open Other\n' + 'theorem h : True := by exact Other.dead')
    sample(structure + method + 'theorem f (x : Box) : True := by\n  have h := (fun (x : Nat) => x) 1\n  exact x.dead')
    sample(src + 'def f (x : Nat) := { x with y := dead }\ntheorem t : f x = x := rfl')
    check(sum(rejected.values()) >= 276, 'controls')
    print(f'PASS {sum(rejected.values())} negative controls with {len(rejected)} checked failure categories')


def sources():
    for name, digest in HASHES.items():
        p = ROOT / 'sketches/blueprints/alien_hunter_14b' / name
        check(hashlib.sha256(p.read_bytes()).hexdigest() == digest, 'hash', name)
    files = {p.stem: p.read_text() for p in sorted(FRONT.glob('Track87*.lean'))}
    for mod, s in files.items():
        hygiene(mod + '.lean', s)
    for p in sorted(HERE.iterdir()):
        if p.is_file():
            hygiene(p.name, p.read_text())
    functions = python_inventory(Path(__file__).read_text())
    audit = (HERE / 'Audit.lean').read_text()
    ds, pubs = inventory(files, audit)
    print(f'PASS 3 frozen hashes, hygiene, {len(files)} Lean files, {len(ds)} named declarations, '
          f'{len(pubs)} public components, {sum(d.kind in DEFS for d in ds)} live definitions')
    print(f'PASS {functions} Python functions, 0 unused Python functions, 0 unused Lean definitions')
    controls(files, audit)
    # Also bind syntax outside the recognized subset to the audited source bytes.
    digest = hashlib.sha256()
    for mod, content in sorted(dict(files, Audit=audit).items()):
        digest.update((mod + '\0' + content + '\0').encode())
    check(digest.hexdigest() == SOURCE_SHA, 'audited sources')
    return files


def graph_data():
    full = (1 << 14)-1
    edges, pairs = [], []
    for i, j in it.product(range(7), repeat=2):
        bucket = pairs if ((i+1) & (j+1)).bit_count() % 2 else edges
        bucket.append((1 << i) | (128 << j))
    adj = [sum(e ^ 1 << v for e in edges if e >> v & 1) for v in range(14)]
    check(len(edges) == 21 and len(pairs) == 28 and all(m.bit_count() == 3 for m in adj), 'cage')
    for pair in pairs:
        layer = seen = pair & -pair
        distance = 0
        while pair & ~seen:
            new = 0
            for i in range(14):
                if layer >> i & 1:
                    new |= adj[i]
            layer = new & ~seen
            check(layer, 'connectivity')
            seen |= layer
            distance += 1
        check(distance == 3, 'distance')
    forced, boundary, demand = [], [], []
    for m in range(full+1):
        pending = full ^ m
        components = []
        while pending:
            comp = pending & -pending
            prev = 0
            while comp != prev:
                prev = comp
                for i, a in enumerate(adj):
                    if comp >> i & 1:
                        comp |= pending & a
            components.append(comp)
            pending ^= comp
        forced.append(sum(1 << i for i, p in enumerate(pairs) if all(p & ~c for c in components)))
        boundary.append(sum((e & m).bit_count() == 1 for e in edges))
        demand.append(sum((p & m).bit_count() == 1 for p in pairs))
    check(min(Q(e, d) for e, d in zip(boundary, demand) if d) == Q(1, 3)
          and (boundary[1419], demand[1419]) == (6, 18), 'cuts')
    # The three independent images of basis points determine the line map.
    group = set()
    for a, b, c in it.permutations(range(1, 8), 3):
        if a ^ b == c:
            continue
        points = [(a*(i & 1) ^ b*((i >> 1) & 1) ^ c*(i >> 2))-1 for i in range(1, 8)]
        lines = [adj.index(sum(1 << points[i] for i in range(7) if mask >> i & 1)) for mask in adj[7:]]
        for perm in (points+lines, lines+points):
            check(sorted(perm) == list(range(14)), 'permutation')
            for collection in [edges, pairs]:
                check({sum(1 << perm[i] for i in range(14) if e >> i & 1)
                       for e in collection} == set(collection), 'incidence')
            group.add(tuple(perm))
    check(len(group) == 336, 'group')
    orbit = {}
    reps = []
    for m in range(full+1):
        if m in orbit:
            continue
        idx = len(reps)
        reps.append(m)
        for perm in group:
            t = sum(1 << perm[i] for i in range(14) if m >> i & 1)
            check(orbit.setdefault(t, idx) == idx, 'orbits')
    check(len(reps) == 146 and len(orbit) == 16384 and
          [orbit[i] for i in (1, 130, 138, full)] == [1, 11, 15, 145], 'orbit numbers')
    return edges, forced, boundary, demand, reps, orbit


def normalized(terms, rhs=0):
    acc = Counter()
    for i, c in terms:
        acc[i] += c
    return tuple(sorted((i, c) for i, c in acc.items() if c)), rhs


def regenerate(point):
    edges, forced, boundary, demand, reps, orbit = graph_data()
    full = (1 << 14)-1
    v = orbit[full]
    rows = set()

    def add(*terms, rhs=0):
        row = normalized(terms, rhs)
        if row[0]:
            rows.add(row)

    def common(m, t):
        k = (forced[m] & forced[t]).bit_count()
        if k:
            add((0, k), (orbit[m | t], 1), (orbit[m], -1), (orbit[t], -1))

    add((v, 1), (0, -28))
    for i in range(14):
        add((orbit[full ^ (1 << i)], 1), (v, -1))
    for slot, m in enumerate(reps):
        outside = [1 << i for i in range(14) if not m >> i & 1]
        for a, b in it.combinations(outside, 2):
            add((slot, int(bool(m))), (orbit[m+a+b], 1), (orbit[m+a], -1), (orbit[m+b], -1))
        if not m:
            continue
        hits = sum(bool(e & m) for e in edges)
        add((0, forced[m].bit_count()), (slot, -1))
        add((slot, 1), rhs=hits)
        if hits == len(edges):
            for sign in (1, -1):
                add((slot, sign), (v, -sign))
        if m == full:
            continue
        other = orbit[full-m]
        add((slot, 1), (other, 1), (v, -1), rhs=boundary[m])
        add((0, demand[m]), (v, 1), (slot, -1), (other, -1))
        for size in (1, 2, 3):
            for tail in it.combinations(outside, size):
                common(m, sum(tail))
        for t in reps[1:]:
            if not m & t:
                common(m, t)
        # Check even the inequalities that were never installed by separation.
        if m.bit_count() <= 7:
            for size in range(4, min(len(outside), 7)+1):
                for tail in it.combinations(outside, size):
                    t = sum(tail)
                    shared = (forced[m] & forced[t]).bit_count()
                    check(shared*point[0]+point[orbit[m+t]] <= point[slot]+point[orbit[t]], 'separation')
    for i in (27, 9):
        check(forced[reps[i]].bit_count() == 28, 'total forcing')
        add((0, 28), (v, 1), (i, -2))
    # Search disjoint actual vertex sets realizing every claimed partition.
    def partition(m, blocks):
        if not blocks:
            return not m
        return any(partition(m ^ t, blocks[1:]) for t in by_orbit[blocks[0]] if not t & ~m)

    by_orbit = [[] for _ in reps]
    for m, i in orbit.items():
        by_orbit[i].append(m)
    for blocks, cap in [([1]*14, 21), ([11]*7, 14), ([11]+[15]*4, 12),
                        ([15]*3+[1]*5, 15), ([27]+[15]*3, 15)]:
        check(partition(full, blocks), 'partition', blocks)
        check(sum(boundary[reps[i]] for i in blocks) == 2*cap, 'crossing edges')
        add((v, -1), *((i, 1) for i in blocks), rhs=cap)
    # The one additional separated common-information row.
    m = reps[64]
    check(not m & 7224 and orbit[7224] == 96 and orbit[m | 7224] == 142, 'separating pair')
    common(m, 7224)
    return rows


def replay_lp(src):
    encoded = list(map(int, re.search(r'def dualRows .*?\[(.*?)\]', src, re.S)[1].split(',')))
    check(len(encoded) == 14, 'dual length')
    blocks = re.search(r'def rowBlocks .*?\[(.*?)\]', src, re.S)[1]
    for token in blocks.split(','):
        block = int(token, 16)
        check(block.bit_length() <= 60*57, 'packing')
        encoded.extend((block >> (57*j)) % (1 << 57) for j in range(60))
    values = int(re.search(r'def score .*?\((0x[\da-f]+) >>>', src, re.S)[1], 16)
    point = [Q(values >> (12*i) & 4095, 256) for i in range(146)]
    check(values >> (12*146) == 0 and [point[i] for i in [0, 145, 1, 11, 15]] ==
          [Q(9, 32), Q(63, 8), Q(33, 16), Q(25, 8), Q(67, 16)], 'coordinates')
    actual = []
    for word in encoded:
        terms = []
        for shift, sign in zip((0, 13, 26, 39), (1, 1, -1, -1)):
            slot, coeff = word >> shift & 255, word >> (shift+8) & 31
            check(slot < len(point) and (coeff or not slot), 'term')
            terms.append((slot, sign*coeff))
        coeffs, rhs = normalized(terms, word >> 52)
        check(sum(c*point[i] for i, c in coeffs) <= rhs, 'primal')
        actual.append((coeffs, rhs))
    expected = regenerate(point)
    check(len(actual) == len(expected) == 6074 and set(actual) == expected,
          'rows', (len(expected), list(expected-set(actual))[:3], list(set(actual)-expected)[:3]))
    weights = [Q(1, 16), Q(3, 64)] + [Q(1, 32)]*5 + [Q(5, 224), Q(1, 48)] + [Q(1, 64)]*3 + [Q(1, 96), Q(1, 672)]
    terms, value = [], Q(0)
    for scale, (coeffs, rhs) in zip(weights, actual[:14], strict=True):
        check(scale > 0 and sum(c*point[i] for i, c in coeffs) == rhs, 'dual tightness')
        terms.extend((i, scale*c) for i, c in coeffs)
        value += scale*rhs
    check(normalized(terms, value) == (((0, 1),), Q(9, 32)) and value == Q(12, 48)+Q(21, 672) < Q(1, 3), 'dual')
    print('PASS Heawood 21 edges, 28 distance-three demands, 16384 cuts, minimum 1/3')
    print('PASS 336 symmetries, 146 orbits, 6074 regenerated rows, 14 tight dual rows, optimum 9/32')
    print('PASS W=63/8, singleton=33/16, edge=25/8, two-edge star=67/16')


def circuit_count(n, k):
    return k*(2*n+k+1)+(n+k+1)


def counting():
    for n, j, total in [(9, 14, 23), (16, 239, 255)]:
        choose = math.comb(2**n, 2**(n-1))
        lo, hi = [n+1+circuit_count(n, i) for i in (j, j+1)]
        check(2**lo < choose <= 2**hi and lo+n+1 <= 2**n and n+j == total > 3*n-6,
              'balanced orbit', (n, j))
    for n, k, total in [(28, 14, 65), (128, 109, 360), (128, 118, None)]:
        bits = circuit_count(n, k)
        b = 2**(n-k-4)
        # 2^(4/3) < e follows from e >= 1+1+1/2+1/6.
        check(16 < Q(8, 3)**3 and k+5 <= n and bits+2 <= math.comb(n, 3), 'dimension')
        check((3*(bits+n+3) <= 4*b) == (total is not None), 'exponential tail')
        if total is None:
            # Even the unrounded bound has (N+1)*2^bits/e^b > 1, using e < 4.
            check(2*b < bits and 2*n+k-5 == 369, 'negative detection control')
        else:
            check(total == 2*n+k-5 and 1000*total > 2161*n, 'moment bound')
    for n in range(32, 4097):
        k = n-2*(n-1).bit_length()-6
        bits = circuit_count(n, k)
        check(0 <= k <= n-5 and 3*(bits+n+3) <= 4*2**(n-k-4)
              and bits+2 <= math.comb(n, 3), 'logarithmic window')
    print('PASS Separated(9,14,0) gives 23 and (16,239,0) gives 255, both next indices fail counting')
    print('PASS Detects(28,3,14) gives 65 and (128,3,109) gives 360')
    print('PASS negative control (128,3,118) fails the Fourier test and would give 369')


def coding():
    check(math.comb(4096, 24)**10 >= 2**2088 and math.comb(512, 3)**10 >= 2**244, 'chunks')
    check((38**13*39**512)**20 <= 2**1749*38**(512*20)
          and 38*39**512 <= 2**25*38**512 and 8**88 < 2**48*7**77, 'volumes')
    widths = set(range(2**18, 2**18+8193))
    widths.update(2**l+a for l in range(19, 129) for a in (-1, 0, 1))
    for n in widths:
        q, ell = n//512, (n-1).bit_length()
        m = ell+10
        b = (2269*q//20+m+18)//m+1
        length, w = (35*b+18)//19, (11*m+4)//5
        k, r = 13*q, 3*q
        check(10*ell+119 <= q and 10*(2*k+ell) <= 2088*(q//8)+244*(q%8), 'rows')
        check(2*k+ell+1749*q//20+28 <= m*b and length <= 2**m, 'tags')
        check((length-b)*(w//8+1) > 2*(k+1) and length*w+3*k+2*r+5 <= n, 'room')
        check(2**m*sum(math.comb(w, j) for j in range(w//8+1)) < 2**w, 'GV')
        check(2*n+k-r-2 == 2*n+10*q-2, 'family')
        if n == 2**18:
            check((2*n+10*q-2, 2*n+9*q-2) == (529406, 528894), 'record')
            check(math.comb(n, r) >= 2**(2*k+ell), 'direct row count')
    print(f'PASS code parameters at {len(widths)} widths through 2^128+1, base 529406 versus 528894')


def coefficients(values):
    data = list(values)
    step = 1
    while step < len(data):
        for start in range(step, len(data), 2*step):
            for i in range(start, start+step):
                data[i] ^= data[i-step]
        step *= 2
    return data


def binary_rank(rows):
    basis = {}
    for v in rows:
        while v:
            top = v.bit_length()
            if top not in basis:
                basis[top] = v
                break
            v ^= basis[top]
    return len(basis)


def inversion():
    for s in range(8):
        n = 2*s+1
        inv = [None]*(1 << n)
        for x in range(1 << n):
            y = x ^ sum((int((x >> (2*j)) & 3 == 3) << (2*j+2)) for j in range(s))
            check(inv[y] is None, 'triangular')
            inv[y] = x
        anf = coefficients(inv)
        check(max(i.bit_count() for i, a in enumerate(anf) if a) == s+1, 'sharp')
        for d in range(2, s+2):
            rank = binary_rank(a for i, a in enumerate(anf) if i.bit_count() >= d)
            check(rank <= s and rank+d-2 < 2*s, 'Boyar-Find')
    for s in range(1, 501):
        for d in range(2, s+2):
            a, relaxed = 2*s+2-d, (2*s if d == 2 else 3*s+1-d)
            check(s+d-2 <= 2*s-1 and s+d-3+(a+d-1)//d <= 2*s-1, 'middle')
            check(s+d-3+(relaxed+d-1)//d <= 2*s, 'relaxed middle')
    print('PASS FeistelChain exact inverse ANF for s=0..7, both method caps for s=1..500')


def matching():
    edges = [(0, 1), (2, 6), (3, 11), (4, 12), (5, 7), (8, 10), (9, 13), (14, 15)]
    owner = {v: i for i, pair in enumerate(edges) for v in pair}
    check(len(owner) == 16 and {(a ^ b) for a, b in edges} == {1, 2, 4, 8}, 'matching')
    rng = random.Random(777)
    passed = 0
    for _ in range(30):
        forms = [(rng.randrange(256), rng.randrange(2)) for _ in edges]
        values = []
        for i in range(256):
            m, c = forms[owner[i % 16]]
            values.append(((i & m).bit_count() % 2) ^ c)
        anf = coefficients(values)
        degree = max(i.bit_count() for i, a in enumerate(anf) if a)
        check(degree <= 4, 'cell degree')
        top = [i for i, a in enumerate(anf) if a and i.bit_count() == 4]
        # At top degree multiplication inserts a missing bit, contraction removes one.
        blades = binary_rank(sum(1 << (i | b) for i in top if not i & b) for b in (1 << j for j in range(8)))
        essential = binary_rank(sum(1 << (i ^ b) for i in top if i & b) for b in (1 << j for j in range(8)))
        if blades == 8 and essential > 6:
            check(essential == 8 and degree == 4, 'essential variables')
            passed += 1
    check(passed == 14, 'blade samples')
    print('PASS Q4 matching has no closed hyperplane, both top-degree tests pass in 14/30 samples')


if __name__ == '__main__':
    replay_lp(sources()['Track87LP'])
    counting()
    coding()
    inversion()
    matching()
