#!/usr/bin/env python3
"""Independent, offline source and finite-certificate replay. Standard library only."""
import ast
import hashlib
import itertools as it
import math
import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / 'RhoFloor/Frontier'
BASE = 'RhoFloor.Track85'
MASTER = 'track85_master_capstone'
HASHES = {
    'ALIEN_HUNT_11A.md': '73e073bbadfd2783687870c2705b93e3a90224fcc4eb8491ff73c78048d2594a',
    'DOOR1_PROOFS_11A.md': '0b7ef6e7eda179e085543858a838a0ad395e9423a07656c279b0a826ceb3c01e',
    'probe_alien11a.py': 'a017dc787bb9487b46fb5f2d05dc7461d53ff287c2395354f2f94ceaab7bcff7',
}
BANNED = ('sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'implemented_by',
          'extern', 'maxheartbeats', 'maxrecdepth', 'linter.')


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
    """Verify every Python function identity is lexically reachable from module top-level."""
    tree = ast.parse(text)
    scope_types = (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef,
                   ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    locals_map, globals_map, nonlocals_map = {}, {}, {}
    type_scopes = {}
    func_bindings = {}
    all_funcs = []

    def type_param_scope(node):
        params = getattr(node, 'type_params', ())
        if not params:
            return None
        key = ('type_params', id(node))
        if key not in type_scopes:
            type_scopes[key] = key
            locals_map[key] = {tp.name for tp in params}
            globals_map[key] = set()
            nonlocals_map[key] = set()
        return key

    def walk_type_params(node, walk_fn):
        for tp in getattr(node, 'type_params', ()):
            for attr in ('bound', 'default_value'):
                val = getattr(tp, attr, None)
                if val is not None:
                    walk_fn(val)

    def collect_scope(scope, stack):
        loc, glob, nonloc = set(), set(), set()
        locals_map[scope], globals_map[scope], nonlocals_map[scope] = loc, glob, nonloc

        def walk_decls(node, is_root=False):
            if not is_root and isinstance(node, scope_types):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    loc.add(node.name)
                    all_funcs.append(node)
                    func_bindings[(scope, node.name)] = node
                    for item in node.decorator_list:
                        walk_decls(item)
                    tp = type_param_scope(node)
                    inner_stack = stack + [scope] + ([tp] if tp else [])
                    walk_type_params(node, walk_decls)
                    for item in (*node.args.defaults,
                                 *(d for d in node.args.kw_defaults if d is not None)):
                        walk_decls(item)
                    if node.returns is not None:
                        walk_decls(node.returns)
                    for arg in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs,
                                *(a for a in (node.args.vararg, node.args.kwarg) if a is not None)):
                        if arg.annotation is not None:
                            walk_decls(arg.annotation)
                    collect_scope(node, inner_stack)
                    return
                if isinstance(node, ast.Lambda):
                    for item in (*node.args.defaults,
                                 *(d for d in node.args.kw_defaults if d is not None)):
                        walk_decls(item)
                    collect_scope(node, stack + [scope])
                    return
                if isinstance(node, ast.ClassDef):
                    loc.add(node.name)
                    for item in node.decorator_list:
                        walk_decls(item)
                    tp = type_param_scope(node)
                    inner_stack = stack + [scope] + ([tp] if tp else [])
                    walk_type_params(node, walk_decls)
                    for item in (*node.bases, *node.keywords):
                        walk_decls(item)
                    collect_scope(node, inner_stack)
                    return
                if isinstance(node, comp_types):
                    walk_decls(node.generators[0].iter)
                    collect_scope(node, stack + [scope])
                    return
            if isinstance(node, ast.TypeAlias):
                loc.add(node.name.id)
                type_param_scope(node)
                walk_type_params(node, walk_decls)
                walk_decls(node.value)
                return
            if isinstance(node, ast.Global):
                glob.update(node.names)
                return
            if isinstance(node, ast.Nonlocal):
                nonloc.update(node.names)
                return
            if isinstance(node, ast.NamedExpr):
                enclosing = scope
                if isinstance(scope, comp_types):
                    for s in reversed(stack):
                        if not isinstance(s, comp_types):
                            enclosing = s
                            break
                locals_map[enclosing].add(node.target.id)
                walk_decls(node.value)
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
                loc.add(node.id)
            elif isinstance(node, (ast.Import, ast.ImportFrom)):
                for alias in node.names:
                    loc.add(alias.asname or alias.name.split('.')[0])
            elif isinstance(node, ast.ExceptHandler) and node.name:
                loc.add(node.name)
            elif isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
                loc.add(node.name)
            elif isinstance(node, ast.MatchMapping) and node.rest:
                loc.add(node.rest)
            if is_root and isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for stmt in scope.body:
                    walk_decls(stmt)
                return
            if is_root and isinstance(scope, ast.Lambda):
                walk_decls(scope.body)
                return
            if is_root and isinstance(scope, ast.ClassDef):
                for stmt in scope.body:
                    walk_decls(stmt)
                return
            for child in ast.iter_child_nodes(node):
                if is_root and isinstance(scope, comp_types) and child is scope.generators[0]:
                    walk_decls(child.target)
                    for cond in child.ifs:
                        walk_decls(cond)
                    continue
                walk_decls(child)

        if isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            for arg in (*scope.args.posonlyargs, *scope.args.args, *scope.args.kwonlyargs,
                        *(a for a in (scope.args.vararg, scope.args.kwarg) if a is not None)):
                loc.add(arg.arg)
        walk_decls(scope, True)
        loc.difference_update(glob)
        loc.difference_update(nonloc)

    collect_scope(tree, [])
    edges = {tree: set(), **{f: set() for f in all_funcs}}

    def resolve_name(name, stack):
        cur = stack[-1]
        if name in globals_map[cur]:
            return tree
        if name in nonlocals_map[cur]:
            for s in reversed(stack[1:-1]):
                if not isinstance(s, ast.ClassDef) and name in locals_map[s]:
                    return s
            return None
        if name in locals_map[cur]:
            return cur
        for s in reversed(stack[:-1]):
            if isinstance(s, ast.ClassDef):
                continue
            if name in locals_map[s]:
                return s
        return None

    def walk_loads(node, stack, owner):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for item in node.decorator_list:
                walk_loads(item, stack, owner)
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            for item in (*node.args.defaults,
                         *(d for d in node.args.kw_defaults if d is not None)):
                walk_loads(item, tp_stack, owner)
            if node.returns is not None:
                walk_loads(node.returns, tp_stack, owner)
            for arg in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs,
                        *(a for a in (node.args.vararg, node.args.kwarg) if a is not None)):
                if arg.annotation is not None:
                    walk_loads(arg.annotation, tp_stack, owner)
            for stmt in node.body:
                walk_loads(stmt, tp_stack + [node], node)
            return
        if isinstance(node, ast.Lambda):
            for item in (*node.args.defaults,
                         *(d for d in node.args.kw_defaults if d is not None)):
                walk_loads(item, stack, owner)
            walk_loads(node.body, stack + [node], owner)
            return
        if isinstance(node, ast.ClassDef):
            for item in node.decorator_list:
                walk_loads(item, stack, owner)
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            for item in (*node.bases, *node.keywords):
                walk_loads(item, tp_stack, owner)
            for stmt in node.body:
                walk_loads(stmt, tp_stack + [node], owner)
            return
        if isinstance(node, ast.TypeAlias):
            tp = type_param_scope(node)
            tp_stack = stack + ([tp] if tp else [])
            walk_type_params(node, lambda n: walk_loads(n, tp_stack, owner))
            walk_loads(node.value, tp_stack, owner)
            return
        if isinstance(node, comp_types):
            walk_loads(node.generators[0].iter, stack, owner)
            inner_stack = stack + [node]
            for cond in node.generators[0].ifs:
                walk_loads(cond, inner_stack, owner)
            for gen in node.generators[1:]:
                walk_loads(gen.iter, inner_stack, owner)
                for cond in gen.ifs:
                    walk_loads(cond, inner_stack, owner)
            if isinstance(node, ast.DictComp):
                walk_loads(node.key, inner_stack, owner)
                walk_loads(node.value, inner_stack, owner)
            else:
                walk_loads(node.elt, inner_stack, owner)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            target_scope = resolve_name(node.id, stack)
            callee = func_bindings.get((target_scope, node.id))
            if callee is not None and callee is not owner:
                edges[owner].add(callee)
            return
        for child in ast.iter_child_nodes(node):
            walk_loads(child, stack, owner)

    for stmt in tree.body:
        walk_loads(stmt, [tree], tree)
    reached, todo = set(), [tree]
    while todo:
        cur = todo.pop()
        for nxt in edges[cur]:
            if nxt not in reached:
                reached.add(nxt)
                todo.append(nxt)
    unused_fns = [fn.name for fn in all_funcs if fn not in reached]
    check(not unused_fns, 'python unused', sorted(unused_fns))


def blank(s):
    return re.sub(r'[^\n]', ' ', s)


def clean(t):
    """Keep positions. Remove nested comments, char literals, strings and balanced attributes."""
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
        elif t[i] == "'" and (i == 0 or not (t[i-1].isalnum() or t[i-1] in "_'!?»")):
            k = i + 1
            if k < len(t) and t[k] == '\\':
                k += 1
                check(k < len(t), 'char')
                if t[k] == 'x':
                    k += 3
                elif t[k] == 'u':
                    k += 5
                elif t[k] == 'U':
                    k += 9
                else:
                    k += 1
                check(k < len(t) and t[k] == "'", 'char')
                i = k + 1
            elif k + 1 < len(t) and t[k] not in ('\n', "'") and t[k+1] == "'":
                i = k + 2
            else:
                out.append(t[i])
                i += 1
                continue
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
IMPORT = re.compile(r'(?m)^[ \t]*(?:public\s+)?import\s+(?:all\s+)?RhoFloor\.Frontier\.(Track85\w*)\b')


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
    keys = Counter(m.group() for m in re.finditer(NAME, s) if m.group() in PROOFS | DEFS)
    for group, error in [(PROOFS, 'proof keyword'), (DEFS, 'definition keyword')]:
        for k in sorted(group):
            check(keys[k] == sum(m['kind'] == k for m in cmds), error, (mod, k))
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


def balanced_group(text, start, open_ch, close_ch):
    depth, pos = 0, start
    while pos < len(text):
        ch = text[pos]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[start+1:pos], pos + 1
        pos += 1
    return text[start+1:], len(text)


def bracket_depth(prefix):
    depth = 0
    for ch in prefix:
        if ch in '({[⦃':
            depth += 1
        elif ch in ')}]⦄':
            depth = max(0, depth - 1)
    return depth


def line_indent(text, pos):
    ls = text.rfind('\n', 0, pos) + 1
    i = ls
    while i < len(text) and text[i] in ' \t':
        i += 1
    return i - ls


def subblock_end(text, pos, strict_less=False):
    ind = line_indent(text, pos)
    ls = text.rfind('\n', 0, pos) + 1
    prefix_depth = bracket_depth(text[ls:pos])
    depth, i = 0, pos
    while i < len(text):
        ch = text[i]
        if ch in '({[⦃':
            depth += 1
        elif ch in ')}]⦄':
            if depth == 0 and prefix_depth > 0:
                return i
            depth = max(0, depth - 1)
        elif ch == ';' and depth == 0 and not strict_less:
            return i
        elif ch == '\n' and depth == 0:
            j = i + 1
            while j < len(text) and text[j] in ' \t':
                j += 1
            if j < len(text) and text[j] != '\n':
                next_ind = j - (i + 1)
                if (next_ind < ind) if strict_less else (next_ind <= ind):
                    return i
        i += 1
    return len(text)


def signature_end(text, start=0):
    depth, pos = 0, start
    while pos < len(text):
        ch = text[pos]
        if ch in '({[⦃':
            depth += 1
        elif ch in ')}]⦄':
            depth = max(0, depth - 1)
        elif ch in (':', '←') and depth == 0:
            return pos
        pos += 1
    return start


def binders(variables, body):
    """Position-scoped local identifiers, recursive patterns, and receiver types."""
    combined = variables + '\n' + body
    vlen = len(variables) + 1
    decl_sig_end = vlen + signature_end(body, 0)
    names, events = set(), []
    skip_kw = {'by', 'exact', 'apply', 'show', 'from', 'in', 'at', 'then', 'do', 'using',
               'intro', 'intros', 'simp', 'rw', 'have', 'let', 'refine', 'obtain', 'with',
               'where', 'rfl', 'if', 'else', 'match', 'fun', 'case', 'rcases', 'rintro', 'induction'}

    def record(pos, ident, ty=None, end=None):
        c = canon(ident)
        if c and c != '_' and c not in skip_kw:
            names.add(c)
            events.append((pos, len(combined) if end is None else end, c, ty))

    def scan_untyped_header(text, base, start, end=None):
        sig_stop = signature_end(text, start)
        if sig_stop <= start:
            return
        head = text[start:sig_stop]
        for g in re.finditer(rf'[\(\{{⦃]\s*({ATOM}(?:\s+{ATOM})*)\s*[\)\}}⦄]', head):
            for b in re.findall(ATOM, g[1]):
                record(base + start + g.start(), b, None, end)
        if text[sig_stop:sig_stop+2] == ':=':
            bare = re.sub(r'[\(\{⦃\[][^()\{\}⦃⦄\[\]]*[\)\}⦄\]]', ' ', head)
            for b in re.findall(ATOM, bare):
                record(base + start, b, None, end)

    # 1. Typed binders `(a b : T)` / `{a : T}` / `[a : T]`, scoped to local sub-block after decl header.
    for m in re.finditer(rf'[\(\{{⦃\[]\s*({ATOM}(?:\s+{ATOM})*)\s*:(?!=)\s*({NAME})?', combined):
        ty = canon(m[2]) if m[2] else None
        end = len(combined) if m.start() < decl_sig_end else subblock_end(combined, m.start())
        for b in re.findall(ATOM, m[1]):
            record(m.start(), b, ty, end)

    # 2. Untyped declaration, have, and let header binders.
    scan_untyped_header(body, vlen, 0)
    for m in re.finditer(rf'\b(?:have|let)\s+(?:rec\s+)?{ATOM}\b', body):
        scan_untyped_header(body, vlen, m.end(), subblock_end(combined, vlen + m.start()))

    # 3. Scoped `let`/`have` explicit type annotations.
    for m in re.finditer(rf'\b(?:let|have)\s+(?:rec\s+)?({ATOM})\s*:(?!=)\s*({NAME})?', combined):
        end = subblock_end(combined, m.start(), strict_less=True)
        record(m.start(), m[1], canon(m[2]) if m[2] else None, end)

    # 4. Lambda headers (`fun ... =>`, `λ ... =>`) with nested tuple/angle/typed patterns.
    for m in re.finditer(r'(?:\bfun\b|λ)(.*?)=>', combined, re.S):
        if '\n\n' in m[1]:
            continue
        header, pos = m[1], m.start()
        end = subblock_end(combined, pos)
        idx = 0
        while idx < len(header):
            ch = header[idx]
            if ch in '({⦃':
                close = ')' if ch == '(' else ('}' if ch == '{' else '⦄')
                inner, nxt = balanced_group(header, idx, ch, close)
                if ':' in inner:
                    lhs, rhs = inner.split(':', 1)
                    ty_m = re.match(rf'\s*({NAME})', rhs)
                    ty = canon(ty_m[1]) if ty_m else None
                    for b in re.findall(ATOM, lhs):
                        record(pos + idx, b, ty, end)
                else:
                    for b in re.findall(ATOM, inner):
                        record(pos + idx, b, None, end)
                idx = nxt
            elif ch == '⟨':
                inner, nxt = balanced_group(header, idx, '⟨', '⟩')
                for b in re.findall(ATOM, inner):
                    record(pos + idx, b, None, end)
                idx = nxt
            else:
                am = re.match(ATOM, header[idx:])
                if am:
                    if header[idx + am.end():].lstrip().startswith(':'):
                        break
                    record(pos + idx, am.group(), None, end)
                    idx += am.end()
                else:
                    idx += 1

    # 5. Match / induction / cases branch patterns `| pat =>`.
    for m in re.finditer(r'\|([^|⇒=\n]*?)=>', combined):
        for b in re.findall(ATOM, m[1]):
            record(m.start(), b, None)

    # 6. Tactic and expression binders (including nested `rcases ... with`, `case`, `induction`, destructuring).
    for pat in (
        rf'(?:∑|∏|∫|⨆|⨅)\s*({ATOM})',
        rf'\b(?:have|let|suffices|set|by_cases|by_contra!?|for)\s+(?:rec\s+)?({ATOM})',
        rf'\b(?:cases|if)\s+({ATOM})\s*:(?!=)',
        rf'\bgeneralize\b[^\n;]*?=\s*({ATOM})',
        rf'\bcase\s+(?:_|\.?{NAME})((?:[ \t]+{ATOM})+)[ \t]*=>',
        rf'\bchoose\s+([^\n]+?)\s+using\b',
        rf'\bext\s+({ATOM}(?:[ \t]+{ATOM})*)',
        rf'\bnext\s+({ATOM}(?:[ \t]+{ATOM})*)\s*=>',
        r'(?:∀|∃!?)\s*([^:=→\n,∈⦃\(\{]+)',
        r'\b(?:intro|intros|rintro|rename_i)\b([^\n;:=]*)',
        r'\bobtain\b([^\n;]*?)(?::=|$)',
        rf'(?m)^[ \t]+{ATOM}((?:[ \t]+{ATOM})+)[ \t]*:=',
    ):
        for m in re.finditer(pat, combined):
            chunk = re.sub(r':[^,\)\]⟩;]*', ' ', m[1])
            for b in re.findall(ATOM, chunk):
                record(m.start(), b, None)
    for m in re.finditer(
        r'\brcases\b(?:(?!\bwith\b)[\s\S]){0,300}\bwith\s+([^\n;]*(?:\n[ \t]*\|[^\n;]*)*)',
        combined,
    ):
        for b in re.findall(ATOM, m[1]):
            record(m.start(), b, None)

    # 7. Recursive nested `⟨...⟩` and `(...)` destructuring for `obtain`/`rintro`/`let`/`have`/`fun`/`∀`/`∃`.
    for m in re.finditer(r'(?:\bobtain\b|\brintro\b|\blet\b|\bhave\b|\bfun\b|[∀∃])\s*', combined):
        if m.end() < len(combined) and combined[m.end()] in '⟨(':
            open_ch = combined[m.end()]
            close_ch = '⟩' if open_ch == '⟨' else ')'
            inner, after = balanced_group(combined, m.end(), open_ch, close_ch)
            if open_ch == '⟨' or re.match(r'\s*:=', combined[after:]):
                for b in re.findall(ATOM, inner):
                    record(m.start(), b, None)
    for m in re.finditer(r'⟨([^⟩\n:=]+)⟩\s*:=', combined):
        for b in re.findall(ATOM, m[1]):
            record(m.start(), b, None)

    events.sort(key=lambda e: e[0])
    return frozenset(names), tuple(events), vlen


def receiver_type(events, var, pos):
    active = None
    for start, end, name, ty in events:
        if start >= pos:
            break
        if name == var and pos < end:
            active = ty
    return active


def methods(decls):
    fields = {}
    for d in decls:
        if d.kind in {'structure', 'class', 'inductive'}:
            fields[d.name] = {canon(x) for x in re.findall(
                rf'(?:^|\bwhere\s+|[;\n])\s*(?:\|\s*)?({ATOM})\s*(?=[:(⦃\{{\[])', d.body)}
    return fields


def references(d, visible, fields):
    bound, events, vlen = binders(d.variables, d.body)
    ctx = contexts(d.ns)
    opens = [qualify(c, op) for op in d.opened for c in ctx]

    def resolve(w):
        if w.startswith('_root_.'):
            full = w[7:]
            return full if full in visible else None
        for c in ctx + opens:
            full = qualify(c, w)
            if full in visible and not (visible[full].protected and '.' not in w):
                return full
        return None

    for m in re.finditer(NAME, d.body):
        w = canon(m.group())
        left = d.body[:m.start()]
        right = d.body[m.end():]
        trimmed = left.rstrip()
        if left.endswith('.') or trimmed.endswith('`'):
            continue
        if re.match(r'\s*(?::=|←)', right):
            continue
        if re.match(r'\s*:(?!=)', right) and (
                d.kind in {'structure', 'class', 'inductive'}
                or trimmed.endswith(('(', '{', '[', '⦃', ','))
                or re.search(r'\b(?:let|have|if|cases)\s*$', trimmed)):
            continue
        if re.search(r'(?:\blet|\bhave|\bintro|\bintros|\bobtain|\bfun|\brename_i)\s*$', left):
            continue
        if re.search(r'(?:^|\n)\s*(?:\||case\b)[^=\n]*$', left) and '=>' in right.split('\n')[0]:
            continue
        root, dot, method = w.partition('.')
        if root in bound:
            if dot and '.' not in method and method not in bound:
                rty = receiver_type(events, root, vlen + m.start())
                if rty and rty not in bound:
                    owner = resolve(rty)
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


def inventory(files, audit=None, cap=True):
    parsed = {k: parse(k, v) for k, v in files.items()}
    imports = closure({k: p[1] for k, p in parsed.items()})
    ds = [d for p in parsed.values() for d in p[0]]
    pubs = [d.name for d in ds if d.kind in PROOFS and not d.private and d.mod != 'Track85']
    check(len(set(pubs)) == len(pubs), 'duplicate')
    if cap:
        check('Track85' in parsed and imports['Track85'] == set(parsed) - {'Track85'}, 'umbrella imports')
        umbrella = parsed['Track85'][0]
        check(len(umbrella) == 1 and umbrella[0].kind == 'theorem' and not umbrella[0].private
              and umbrella[0].name == BASE + '.' + MASTER, 'master')
        ty, sep, pf = umbrella[0].body.partition(':=')
        actual = [qualify(BASE, canon(w)) for w in re.findall(rf'type_of%\s*@({NAME})', ty)]
        witnesses = [qualify(BASE, canon(w)) for w in re.findall(rf'@({NAME})', pf)]
        check(sep and sorted(actual) == sorted(pubs), 'coverage', sorted(set(pubs) ^ set(actual)))
        check(witnesses == actual, 'proof constants')
        if audit is not None:
            roster = re.findall(rf'\x60({NAME})', audit.split('let expected : Array Name := #[')[1].split(']')[0])
            check(roster == actual, 'audit roster')
            for marker in ('deadDefs.isEmpty', 'reached.contains n', 'sourceDefs.push n'):
                check(marker in clean(audit), 'audit roster', marker)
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
        fs = {'Track85A': 'namespace ' + BASE + '\n' + src}
        if other:
            fs['Track85B'] = other
        if via:
            fs['Track85C'] = via
        return inventory(fs, cap=False)

    start = 'namespace ' + BASE + '\n'
    imp = 'public import RhoFloor.Frontier.Track85A\n'
    prefix = '@[foo [x, [1, 2]] "x]"]\n@[bar] public\n noncomputable\n'
    attr = prefix + 'def\n «loose name» := 4\n'
    sample(attr + 'theorem ok : «loose name» = 4 := rfl')
    for k in ('theorem', 'lemma', 'abbrev', 'def'):
        reject('proof keyword' if k in PROOFS else 'definition keyword', sample,
               f'unknown {k} skipped := 0')
        if k in PROOFS:
            reject('coverage', inventory, dict(files, Track85And=files['Track85And'] +
                   '\n' + start + prefix + k + '\n «new claim» : True := trivial\n'))
        else:
            reject('unused', sample, attr.replace('def', k))
    for k in BANNED:
        reject('token', hygiene, 'Test.lean', '-- ' + k.upper())
    reject('python unused', python_inventory, 'def dead(): return dead()')
    reject('python unused', python_inventory, 'def n(): pass\ndef main():\n    n = 1\n    return n\nmain()')
    reject('python unused', python_inventory, 'def dead(): pass\ndef f(dead): return dead\nf(1)')
    reject('python unused', python_inventory, 'def dead(): pass\ndef main():\n    return [dead for dead in (1,)]\nmain()')
    reject('python unused', python_inventory, 'def dead(): pass\ndef main():\n    match 1:\n        case dead: return dead\nmain()')
    reject('python unused', python_inventory, 'def dead(): pass\ndef main():\n    f = lambda dead: dead\n    return f(1)\nmain()')
    reject('python unused', python_inventory, 'def dead(): pass\ndef main():\n    f = lambda a=(dead := 1): a\n    return dead\nmain()')
    reject('python unused', python_inventory, 'def f():\n    def inner(): return 1\n    return inner()\ndef g():\n    def inner(): return 2\n    return 0\nf(); g()')
    python_inventory('def deco(fn): return fn\n@deco\ndef f(): return 1\nf()')
    python_inventory('def helper(): return 1\ndef f(cb=helper): return cb()\nf()')
    reject('url', hygiene, 'a.md', 'fiLE:' + '//x')
    reject('length', hygiene, 'a.lean', '\n' * 1500)
    reject('python unused', python_inventory, 'def dead(): pass')
    for k in ('lemma', 'theorem'):
        reject('coverage', inventory, dict(files, Track85And=files['Track85And'] +
               f"\nnamespace {BASE}.Gap\nexample : Char := '\"'\n"
               f"@[simp] public protected {k} extra : Nat.succ 0 = 1 := rfl\n"
               f"example : Char := '\"'\nend {BASE}.Gap\n"))
    for txt, kind in [('/-', 'comment'), ('@[a [b]', 'attribute'), ('«foo', 'quote'), ('"', 'string')]:
        reject(kind, sample, txt)
    mm = files['Track85']
    reject('master', inventory, dict(files, Track85=mm.replace(MASTER, 'decoy')))
    reject('proof constants', inventory, dict(files, Track85=mm.replace('⟨@', '⟨@wrong.')))
    reject('audit roster', inventory, files, audit.replace(BASE + '.', BASE + '.decoy.', 1))
    reject('import', sample, 'import RhoFloor.Frontier.Track85A')
    reject('import', sample, 'import RhoFloor.Frontier.Track85Z')
    reject('namespace', sample, 'end\nnamespace Fake\ntheorem miss : True := trivial')
    src = 'def dead := 1\n'
    use = 'theorem test : dead = 1 := rfl'
    reject('unused', sample, use + '\n' + src)
    reject('unused', sample, 'def dead := dead')
    reject('unused', sample, src, start + use)
    reject('unused', sample, 'private ' + src, imp + start + use)
    reject('unused', sample, src, imp + start + 'namespace Other\nend\nend\nnamespace ' +
           BASE + 'X\nopen scoped ' + BASE + '\nend\n' + start + 'theorem t : True := trivial')
    sample(src, imp, 'import RhoFloor.Frontier.Track85B\n' + start + use)
    sample(src, imp + start + use)
    sample('protected ' + src + 'theorem ok : _root_.RhoFloor.Track85.dead = 1 := rfl')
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
    sample(structure + method + call.replace('x : Box', 'x : RhoFloor.Track85.Box'))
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
    reject('unused', sample, src + 'theorem t (p : True ∧ True) : True := by\n  have ⟨dead, _⟩ := p\n  exact dead')
    reject('unused', sample, src + 'theorem t (h : (True ∧ True) ∨ True) : True := by\n  rcases h with ⟨_, _⟩ | dead\n  · trivial\n  · exact dead')
    reject('unused', sample, src + 'theorem t (n : Nat) : n = n := by\n  induction n with\n  | zero => rfl\n  | succ k dead => exact congrArg Nat.succ dead')
    reject('unused', sample, src + 'theorem t : True := by exact (fun ((dead, _), _) => dead) ((1, 2), 3)')
    reject('unused', sample, src + 'theorem t : True := by exact (fun ⟨dead,x⟩ => dead) pair')
    reject('unused', sample, structure + 'protected def Box.succ (x : Box) := x.val\n'
           'private theorem t (x : Nat) : x.succ = (fun (x : Box) => x.val) ⟨x+1⟩ := rfl')
    reject('unused', sample, structure + 'protected def Box.succ (x : Box) := x.val\n'
           'private theorem t (x : Nat) : (fun (x : Box) => x.val) ⟨x+1⟩ = x.succ := rfl')
    reject('unused', sample, structure + method + 'namespace Inner\nstructure Box where\n  val : Nat\n'
           'theorem t (x : Box) : x.dead = 0 := rfl\nend Inner')
    reject('unused', sample, src + 'theorem t : True := by exact (foo := dead := 0)')
    reject('unused', sample, 'private ' + prefix.replace('public', '') + 'abbrev\n «unseen» := 1')
    sample(structure + method, imp + start + call)
    sample('private noncomputable def\n «live» := 1\nprivate lemma witness : live = 1 := rfl')
    sample(sub + 'namespace S.Inner\n' + use)
    check(sum(rejected.values()) >= 70, 'controls')
    print(f'PASS {sum(rejected.values())} negative controls with {len(rejected)} checked failure categories')


def sources():
    for name, digest in HASHES.items():
        p = ROOT / 'sketches/blueprints/alien_hunter_11a' / name
        check(hashlib.sha256(p.read_bytes()).hexdigest() == digest, 'hash', name)
    files = {p.stem: p.read_text() for p in sorted(FRONT.glob('Track85*.lean'))}
    for mod, s in files.items():
        hygiene(mod + '.lean', s)
    for p in sorted(HERE.iterdir()):
        if p.is_file():
            hygiene(p.name, p.read_text())
    python_inventory(Path(__file__).read_text())
    audit = (HERE / 'Audit.lean').read_text()
    ds, pubs = inventory(files, audit)
    print(f'PASS 3 frozen hashes, hygiene, {len(files)} Lean files, {len(ds)} named declarations, '
          f'{len(pubs)} public components, {sum(d.kind in DEFS for d in ds)} live definitions')
    controls(files, audit)
    return files


def projective(q, edges):
    # Normalize the orbit of (1,0,0). Compare with every projective linear form.
    n = q*q + q + 1
    x, y, z = 1, 0, 0
    points = []
    for _ in range(n):
        r = pow(x or y or z, -1, q)
        points.append((x*r % q, y*r % q, z*r % q))
        x, y, z = z, (x+z) % q, y
    check(len(set(points)) == n, 'projective orbit')
    lines = {tuple(i for i, v in enumerate(points)
                   if sum(a*b for a, b in zip(v, u)) % q == 0) for u in points}
    check(len(lines) == n and lines == {tuple(a for a, b in edges if b == j+n)
                                        for j in range(n)}, 'projective incidence')


def boards():
    out = {}
    for name, size, offsets in [('Heawood', 7, {0, 1, 3}), ('Plane', 13, {0, 1, 3, 9})]:
        ed, dm = [], []
        for i, j in it.product(range(size), repeat=2):
            (ed if (i-j) % size in offsets else dm).append((i, j+size))
        check(Counter((a-b) % size for a, b in it.permutations(offsets, 2))
              == Counter(range(1, size)), 'difference set')
        projective(2 if size == 7 else 3, ed)
        out[name] = ed, dm, list(range(len(ed))), 21 if size == 7 else 64
    duads = list(it.combinations(range(6), 2))
    triples = [s for s in it.combinations(range(15), 3)
               if len(set().union(*(duads[i] for i in s))) == 6]
    ed = [(i, j+15) for j, t in enumerate(triples) for i in t]
    dm = [(a, b) for a, b in it.combinations(range(15), 2) if set(duads[a]) & set(duads[b])]
    dm += [(a+15, b+15) for a, b in it.combinations(range(15), 2)
           if not set(triples[a]) & set(triples[b])]
    check((len(ed), len(dm)) == (45, 120), 'GQ')
    out['Tutte'] = ed, dm, list(range(45)), 64
    ed = [(i, 3+j) for i, j in it.product(range(3), repeat=2) if (i, j) != (2, 0)]
    out['Planar'] = ed, [(0, 1), (4, 5), (2, 3)], list(range(8)), 64
    ed = [(i, (i+1) % 5) for i in range(5)] + [(5+i, 5+(i+2) % 5) for i in range(5)]
    ed += [(i, 5+i) for i in range(5)]
    dm = [(5, 9), (3, 6), (8, 7)]
    old = (FRONT/'Track76Finite.lean').read_text()
    auto = [2, 3, 8, 6, 1, 7, 4, 5, 9, 0]
    for key, pairs in [('pet', ed), ('three', dm)]:
        before = ast.literal_eval(old.split(f'def {key} : List Arc := ')[1].split(']')[0] + ']')
        check({frozenset((auto[i], auto[j])) for i, j in before}
              == {frozenset(e) for e in pairs}, 'Track76 relabeling')
    g = [0, 0, 0, 1, 1, 4, 3, 5, 6, 2]
    proj = [tuple(sorted((g[i], g[j]))) for i, j in ed if g[i] != g[j]]
    unique = sorted(set(proj))
    tags = [unique.index(tuple(sorted((g[i], g[j])))) if g[i] != g[j] else 63 for i, j in ed]
    out['Petersen'] = ed, dm, tags, 11
    out['Contracted'] = sorted(proj), [tuple(sorted((g[i], g[j]))) for i, j in dm], \
        [unique.index(e) for e in sorted(proj)], 11
    ed, dm = [], []
    for a, b in it.combinations(range(9), 2):
        (dm if a//3 == b//3 else ed).append((a, b))
    out['Chromatic'] = ed, dm, list(range(27)), 64
    return out


def board_check(name, board, s):
    ed, dm, tags, offset = board
    if name == 'Planar':
        t = (FRONT/'Track76Finite.lean').read_text()
        for field, alias, xs in [('edges', 'miss', ed), ('pairs', 'triple', dm)]:
            check(field + ' := Finite.' + alias in s and
                  ast.literal_eval(t.split(f'def {alias} : List Arc := ')[1].splitlines()[0]) == xs,
                  'finite board', name)
    else:
        for field, xs in [('edges', ed), ('pairs', dm)]:
            got = re.search(rf'\b{field} := (\[[\d,()\s]+\])', s)
            check(got and ast.literal_eval(got[1]) == xs, 'board', (name, field))
    m = re.search(r'tag i := (\[[\d,]+\])', s)
    check((ast.literal_eval(m[1]) if m else list(range(len(ed)))) == tags, 'tags', name)
    off = re.search(r'offset := (\d+)', s)
    check((int(off[1]) if off else 64) == offset, 'offset', name)
    if name in ('Heawood', 'Plane', 'Tutte'):
        adj = [set() for _ in range(max(max(e) for e in ed)+1)]
        for i, j in ed:
            adj[i].add(j)
            adj[j].add(i)
        girth = 100
        dist = {}
        for root in range(len(adj)):
            par = {root: None}
            dist[root, root] = 0
            q = [root]
            for i in q:
                for j in adj[i]:
                    if j not in par:
                        par[j] = i
                        dist[root, j] = dist[root, i]+1
                        q.append(j)
                    elif par[i] != j:
                        girth = min(girth, dist[root, i]+dist[root, j]+1)
        d = 4 if name == 'Tutte' else 3
        check(girth == 2*d and {dist[e] for e in dm} == {d}, 'girth/distance', name)


def rank_sum(name, board, s):
    ed, dm, tags, off = board
    coef = Counter()
    b = c = rows = 0

    def selected(mask):
        return {i for i, bit in enumerate(tags) if mask >> bit & 1}

    def items(mask):
        return {i for i in range(len(dm)) if mask >> (off+i) & 1}

    def entails(x, y, labels):
        # Recompute connected components, and check the supplied coloring separately.
        n = 1+max(max(e) for e in ed)
        colors = labels + [0]*(n-len(labels))
        parts = list(range(n))
        check(selected(y) <= selected(x), 'edge inclusion')
        for z in set(range(len(ed))) - selected(x):
            u, v = ed[z]
            check(colors[u] == colors[v], 'uncut')
            parts = [parts[u] if a == parts[v] else a for a in parts]
        for z in items(y) - items(x):
            u, v = dm[z]
            check(colors[u] != colors[v] and parts[u] != parts[v], 'separation', (name, x, y))

    factor = 1
    for line in s.splitlines():
        if line.startswith('private theorem'):
            factor = 2 if line.startswith('private theorem flag') else 1
        m = re.search(r'\b(R\.(?:glue|combine|drop|cap|count)|common R) (.*?) \(by decide \+kernel\)', line)
        if not m:
            continue
        kind = m[1]
        if name == "Heawood" and "have r5 := common R" in line:
            factor = 2
        xs = [ast.literal_eval(x) for x in m[2].split()]
        rows += 1
        if kind == 'R.glue':
            g, k, masks, z, cost = xs
            check(len(masks) == k+1 and set(g) == set(range(k+1)), 'colors')
            cut = {j for j, (u, v) in enumerate(ed) if g[u] != g[v]}
            check(len(cut) == cost and cut <= selected(z), 'cluster cost')
            for j, x in enumerate(masks):
                check(not items(x) and selected(x) <= {i for i in selected(z)
                      if j in [g[u] for u in ed[i]]}, 'incident')
                coef[x] += 1
            coef[z] -= 1
            c += cost
        elif kind in ('R.combine', 'common R'):
            a, d, u, i = xs[:4]
            p, q, r = xs[-3:]
            entails(a | d, u, p)
            entails(a, i, q)
            entails(d, i, r)
            coef[a] -= factor
            coef[d] -= factor
            coef[u] += factor
            if kind == 'common R':
                check(len(items(i)) == xs[4], 'gain')
                b += factor * xs[4]
            else:
                coef[i] += factor
        elif kind == 'R.drop':
            x, y, labels = xs
            entails(x, y, labels)
            coef[x] -= 1
            coef[y] += 1
        elif kind == 'R.count':
            x, k = xs
            check(len(items(x)) == k, 'independent')
            coef[x] -= 1
            b += k
        else:
            x, k = xs
            check(len(selected(x)) == k and not items(x), 'capacity')
            coef[x] += 1
            c += k
    check(rows and not {x: v for x, v in coef.items() if v and x}, 'rank residual',
          (name, [(x, v) for x, v in coef.items() if v][:8]))
    return Q(c, b), rows


def routes(name, board, s, b, m):
    ed, dm, _, _ = board
    data = []
    for suffix in ['Names', 'Paths']:
        body = s.split('private def ' + name + suffix + ' : ')[1].split(':= ', 1)[1].split('\n\n')[0]
        data.append(ast.literal_eval(body))
    names, paths = data
    check(len(names) == len(ed) and len(paths) == len(dm), 'shape', name)
    check(all(len(x) <= m for x in names) and all(len(x) == b for x in paths), 'width', name)
    occupied = set()
    for i, (start, stop) in enumerate(dm):
        for k, hops in enumerate(paths[i]):
            u = start
            for e, j, v in hops:
                check({u, v} == set(ed[e]) and names[e][j] == (i, k) and 0 <= j < m,
                      'routing', (name, i, k, u, e, j, v))
                check((e, j) not in occupied, 'collision')
                occupied.add((e, j))
                u = v
            check(u == stop, 'destination')
    return Q(b, m)


def crossing(x, pairs):
    return sum((x >> a ^ x >> b) & 1 for a, b in pairs)


def plane_cut(ed, dm):
    # Complement symmetry lets X have size at most six. For each fixed X,
    # minimize 69 E - 16 D over Y by the sign of each line coefficient.
    lines = [sum(1 << i for i, j in ed if j == k+13) for k in range(13)]
    tight = False
    for x in range(1 << 13):
        size = x.bit_count()
        if size > 6:
            continue
        cost = (69*4-16*9)*size
        y = 0
        for j, line in enumerate(lines):
            a = (x & line).bit_count()
            delta = 69*(4-2*a) - 16*(9-2*(size-a))
            if delta < 0:
                cost += delta
                y |= 1 << (j+13)
        check(cost == 69*crossing(x | y, ed)-16*crossing(x | y, dm) >= 0, 'plane cut')
        tight |= cost == 0 and size > 0
    check(tight, 'plane equality')
    return Q(16, 69)


def tutte_cut(ed, dm):
    # Compute both demand profiles. A violation needs E <= 8. For each X
    # start with majority on every line, then enumerate all affordable flips.
    lines = [sum(1 << i for i, j in ed if j == k+15) for k in range(15)]
    left = [(a, b) for a, b in dm if a < 15]
    right = [(a-15, b-15) for a, b in dm if a >= 15]
    check(all(a >= 0 and b < 15 for a, b in left + right), 'intra')
    lp, rp = [[crossing(x, d) for x in range(1 << 15)] for d in [left, right]]
    check(max(lp) == max(rp) == 36, 'max cut')
    tight = False
    for x, dx in enumerate(lp):
        if x.bit_count() > 7:
            continue
        deg = [(x & line).bit_count() for line in lines]
        minimum = sum(min(a, 3-a) for a in deg)
        if minimum > 9:
            continue
        y0 = sum(1 << i for i, a in enumerate(deg) if a >= 2)
        todo = [(0, y0, minimum)]
        while todo:
            start, y, e = todo.pop()
            check(dx + rp[y] <= 8*e, 'Tutte cut', (x, y, e))
            tight |= e == 9 and dx + rp[y] == 72
            if e < 9:
                for j in range(start, 15):
                    cost = e + abs(3-2*deg[j])
                    if cost <= 9:
                        todo.append((j+1, y ^ (1 << j), cost))
    check(tight, 'Tutte equality')
    return Q(1, 8)


def graphs(files):
    rates = dict(Heawood=(9, 32, 1, 3), Plane=(34, 171, 16, 69), Tutte=(11, 89, 1, 8),
                 Petersen=(13, 8, 5, 3), Contracted=(13, 8, 5, 3), Planar=(8, 7, 4, 3),
                 Chromatic=(3, 2, 2, 1))
    middle = dict(Heawood=Q(9, 28), Plane=Q(1795, 9018), Tutte=Q(81, 652),
                  Petersen=Q(48, 29), Contracted=Q(48, 29))
    for name, board in boards().items():
        s = files['Track85'+name]
        board_check(name, board, s)
        ed, dm, _, _ = board
        p, q, a, b = rates[name]
        if name == 'Plane':
            cut = plane_cut(ed, dm)
        elif name == 'Tutte':
            cut = tutte_cut(ed, dm)
        else:
            cut = min(Q(crossing(x, ed), d) for x in range(1 << max(max(e) for e in ed))
                      if (d := crossing(x, dm)))
        check(cut == Q(a, b), 'cut', (name, cut))
        if name == 'Chromatic':
            matrices = [(0, 0, 0, 0), (1, 0, 0, 1), (0, -1, 1, 1)]
            for m, t in it.combinations(matrices, 2):
                a0, a1, a2, a3 = (u-v for u, v in zip(m, t))
                check(a0*a3-a1*a2 == 1, 'unimodular')
            upper, method = Q(len(ed), 2*len(dm)), 'three colors'
        else:
            upper, rows = rank_sum(name, board, s)
            method = f'{rows} rank rows'
        check(upper == Q(p, q) <= middle.get(name, upper) < cut, 'rate', name)
        if name in middle:
            check(upper < middle[name], 'strict')
            method += f', comparison {middle[name]}'
        else:
            method += ', attained'
        if name in ('Chromatic', 'Planar', 'Petersen', 'Contracted'):
            block = dict(Chromatic=(6, 4), Planar=(16, 14)).get(name, (26, 16))
            key = 'tripartite' if name == 'Chromatic' else name.lower()
            check(routes(key, board, files['Track85Routing'], *block) == upper, 'attainment')
            if name in middle:
                method += ', attained'
        print(f'PASS {name} {upper} < cut {cut} ({method})')


def polymatroid(r):
    check(r[0] == 0, 'normalization')
    for a, b in it.product(range(len(r)), repeat=2):
        check(r[a] <= r[a | b] and r[a]+r[b] >= r[a | b]+r[a & b], 'polymatroid')


def kinser():
    r = [0] + [5]*31
    for i, d in enumerate([2, 3, 3, 3, 2]):
        r[1 << i] = d
    for a, b in it.combinations(range(5), 2):
        r[(1 << a) | (1 << b)] = 4
    r[17], r[10], r[18], r[21] = 3, 5, 5, 4
    polymatroid(r)
    for a, b, c, d in it.product(range(1, 32), repeat=4):
        check(r[a | b]+r[a | c]+r[a | d]+r[b | c]+r[b | d] >=
              r[a]+r[b]+r[c | d]+r[a | b | c]+r[a | b | d], 'Ingleton')
    for n in range(4, 55):
        hub, x = 1, [1 << i for i in range(1, n)]
        pos = Counter(hub | u for u in x)
        neg = Counter([hub, *x[1:-1], x[0] | x[-1]])
        diff = Counter([x[0], hub | x[-1]])
        diff.subtract([x[0] | x[-1], hub])
        for u, v in it.pairwise(x):
            pos[u | v] += 1
            neg[hub | u | v] += 1
            diff.update([hub | u, u | v])
            diff.subtract([u, hub | u | v])
        check(pos.total() == neg.total() == 2*n-3, 'Kinser terms')
        diff.subtract(pos)
        diff.update(neg)
        check(not any(diff.values()) and sum(pos[hub | u] for u in x) == n-1, 'telescoping')
        check(1 + Q(1, n-1) == Q(n, n-1) > Q(n+1, n), 'Kinser ratio')
        if n == 5:
            p, q = (sum(r[i]*v for i, v in ct.items()) for ct in (pos, neg))
            check(p-q == -1 and Q(q, p) <= Q(5, 4), 'Kinser witness')
    print('PASS Kinser telescope n=4..54, Shannon I5=-1, all 923521 nonempty subset Ingletons')


def matus():
    # Each vector is a polynomial in ascending degree, including the common factor two.
    terms = [((1, 2, 4), [0, 10, 41, 31, 6]), ((2, 4, 1), [0, 10, 39, 31, 6]),
             ((1, 2, 12), [0, 8, 28, 8]), ((1, 2, 8), [0, 4, 14, 4]),
             ((4, 8, 0), [0, 4, 14, 4]), ((4, 8, 1), [0, 4, 20, 6]),
             ((4, 8, 2), [0, 6, 19, 5]), ((1, 4, 2), [12, 46, 24, 4]),
             ((1, 8, 2), [0, 2, 11, 3]), ((2, 8, 1), [0, 4, 10, 2]),
             ((7,), [0, 0, 4]), ((11,), [0, 2, 7, 3]), ((13,), [0, 4, 8, 2]),
             ((14,), [0, 2, 9, 3])]
    residual = Counter()
    for row, polynomial in terms:
        if len(row) == 1:
            plus, minus = [15], row
        else:
            a, b, c = row
            plus, minus = [a | c, b | c], [c, a | b | c]
        for k, value in enumerate(polynomial):
            check(value >= 0, 'coefficient')
            for h in plus:
                residual[h, k] += value
            for h in minus:
                residual[h, k] -= value
    high, low = [6, 22, 6], [6, 21, 6]
    ray = [0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 4, 4, 4, 4]
    polymatroid(ray)
    for sign, poly, constant, linear, triangle, target in [
            (1, high, [3, 6], [3, 5, 6, 9, 10], [3, 5, 5, 6], low),
            (-1, low, [2, 7], [1, 2, 7, 11, 12], [1, 4, 7, 7], high)]:
        for j, slots in enumerate([constant*2, linear*2 + triangle, triangle]):
            check(sum(ray[i] for i in slots) == 2*target[j], 'Vamos')
            for h in slots:
                for k, coeff in enumerate(poly):
                    residual[h, j+k] -= sign*coeff
    check(all(not h or not x for (h, _), x in residual.items()), '14 rows')
    check([34*l-33*h for h, l in zip(high, low)] == [6, -12, 6]
          and Q(sum(high), sum(low)) == Q(34, 33), 'sharp square')
    print('PASS Matus 14 rows coefficientwise, Vamos equality, 34/33 sharp at s=1')


def geometry():
    projections = 0
    for f in it.product(range(-2, 3), repeat=4):
        weight = Counter()
        for t in range(min(f)+1, max(f)+1):
            weight[sum(1 << i for i, a in enumerate(f) if a < t)] += 1
        for sites in range(1, 16):
            vals = [a for i, a in enumerate(f) if sites >> i & 1]
            total = sum(v for cut, v in weight.items() if sites & cut and sites & ~cut)
            check(total == max(vals)-min(vals), 'Crofton')
        projections += 1
    for w, l, d in [(3, 4, 5), (5, 12, 13), (8, 15, 17)]:
        weights = {5: d-l, 3: d-w, 6: 0, **{1 << i: Q(w+l-d, 2) for i in range(4)}}
        for i, j in it.combinations(range(4), 2):
            cost = sum(v for cut, v in weights.items() if (cut >> i ^ cut >> j) & 1)
            check(cost == {1: w, 2: l, 3: d}[i ^ j], 'rectangle')
        check(sum(weights.values()) + weights[3] == l+d, 'rectangle rank sum')
    for n in range(5):
        # A row is linear. Test its complete truth table against all pairs.
        bits = range(1 << n)
        good = [row for row in bits if all(((row & i & j).bit_count() % 2) ==
                ((row & i).bit_count() % 2)*((row & j).bit_count() % 2)
                for i, j in it.product(bits, repeat=2))]
        check(good == [0]+[1 << i for i in range(n)], 'AND row')
        invertible = 0
        for matrix in it.product(good, repeat=n):
            invertible += len({tuple((x & row).bit_count() % 2 for row in matrix)
                               for x in bits}) == 1 << n
        check(invertible == math.factorial(n), 'permutations')
    for n in range(4):
        bits = range(1 << n)
        rows = {row for row in range(1 << len(bits))
                if all((row >> (i & j) & 1) == ((row >> i) & (row >> j) & 1)
                       for i, j in it.product(bits, repeat=2))}
        check(rows == {0} | {sum(1 << i for i in bits if i & s == s) for s in bits}, 'conjunctions')
    print(f'PASS {projections} four-site projections x 15 hyperedges, rectangles, AND d! for d=0..4')


def cycle_code(source):
    # Parse the printed encoding and decoder entries, independently eliminate
    # every unknown-column submatrix. A decoder only needs to cancel unknown rows.
    tables = []
    for name in ('columns', 'decoder'):
        rhs = source.split('def ' + name + ' : ')[1].split(':=', 1)[1].split('\n\n')[0]
        table = ast.literal_eval(rhs.replace('!', '').strip())
        check(len(table) == 5 and all(len(row) == 5 for row in table), 'matrix')
        check(all(0 <= x < 64 for row in table for x in row), 'six bits')
        tables.append(table)
    enc, dec = tables
    basis = {0}
    for row in enc:
        for u in row:
            basis |= {v ^ u for v in basis}
    check(len(basis) == 64, 'cycle rank')
    for j in range(5):
        unknown = [i for i in range(5) if i not in {j, (j+1) % 5}]
        span = {0}
        for r, k in it.product(unknown, range(5)):
            if k != j:
                span |= {v ^ enc[r][k] for v in span}
        check(len(span) == 8, 'interference dimension')
        for i in unknown:
            w = dec[i][j]
            for r, k in it.product(unknown, range(5)):
                check((enc[r][k] & w).bit_count() % 2 == int((r, k) == (i, j)), 'binary decoder')
            span |= {v ^ enc[i][j] for v in span}
        check(len(span) == 64, 'target independence')
    print('PASS C5 binary rank 6, all 15 targets modulo known rows, 225 decoder entries')


def products():
    for n in range(3, 18):
        rate = Q(n*(n-1)+3, n*(n+2))
        step = Q(n-1, n*(n+2)*(n-2))
        side = Counter({(i, j): rate for i, j in it.permutations(range(n), 2)})
        diag = Counter({i: Q(1, n) for i in range(n)})
        for i, j, k in it.permutations(range(n), 3):
            diag[i] += step
            for e in [(i, j), (k, j), (k, i)]:
                side[e] += step
        check(set(diag.values()) == {rate} and set(side.values()) == {1} and
              rate > Q(1, 2) > Q(1, n), 'product flow')
        for u, v in it.product(range(n), repeat=2):
            bit = int(u == v)
            for j in range(n):
                check((bit + sum(u == v == i for i in range(n) if i != j)) % 2
                      == int(u == v == j), 'diagonal decode')
    for n, best in [(4, 3), (5, 6)]:
        vals = [sum(min(p[j], p[(j+1) % n]) for j in range(n)) for p in it.permutations(range(n))]
        if n == 5:
            check(vals[0] == 6 and sum(min(p[j], p[(j+1) % 5])
                  for p in [(0, 2, 1, 3, 4)] for j in range(5)) == 5, 'order correction')
        check(max(vals) == best and Q(sum(vals), len(vals)) == Q(n*(n-2), 3), 'MAIS')
    print('PASS product loads and basis decoding n=3..17, cycle MAIS 3 and 6')


def main():
    files = sources()
    graphs(files)
    kinser()
    matus()
    geometry()
    products()
    cycle_code(files["Track85Cycle"])
    print('PASS Track 85')


if __name__ == '__main__':
    main()
