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
SOURCE_SHA = 'c4f369eab70f84e92477e07b037a50805f6471aaa8b12a266e600c095f28ea74'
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
    """Visit functions through references from module code, resolving nested scopes."""
    tree = ast.parse(text)
    functions, edges = {}, {}
    definitions = (ast.FunctionDef, ast.AsyncFunctionDef)

    def scope(node, inherited):
        body = list(node.body)
        names = dict(inherited)
        local, refs, nested = set(), set(), {}
        if isinstance(node, definitions):
            for arg in ast.walk(node.args):
                if isinstance(arg, ast.arg):
                    local.add(arg.arg)
        while body:
            item = body.pop()
            if isinstance(item, definitions):
                check(item.name not in nested, 'python duplicate', item.name)
                nested[item.name] = item
                functions[item] = item.name
            elif isinstance(item, ast.Name):
                if isinstance(item.ctx, ast.Load):
                    refs.add(item.id)
                elif isinstance(item.ctx, ast.Store):
                    local.add(item.id)
            else:
                body.extend(ast.iter_child_nodes(item))
        for name in local:
            names.pop(name, None)
        names.update(nested)
        edges[node] = {names[n] for n in refs if n in names}
        for child in nested.values():
            scope(child, names)

    scope(tree, {})
    todo, seen = [tree], set()
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(edges[node])
    unused = sorted(name for node, name in functions.items() if node not in seen)
    check(not unused, 'python unused', unused)


def blank(s):
    return re.sub(r'[^\n]', ' ', s)


def clean(t):
    """Keep positions. Remove nested comments, strings and balanced attributes."""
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

    def bind(at, i, typ='', permanent=False):
        name = tokens[i]
        skip.add(i)
        end = count
        if not permanent:
            first, depth = line_ids[at], level[at]
            for z in range(i+1, count):
                other = line_ids[z]
                if level[z] < depth or (level[z] == depth and tokens[z] in (')', '}', ']', '⟩', '⦄')):
                    end = z
                    break
                if other != first and indent[other] < indent[first]:
                    end = z
                    break
                if level[z] == depth and tokens[z] in ('|', '·') and tokens[at] != 'by_cases':
                    end = z
                    break
        intervals.setdefault(name, []).append((i, end, typ))

    for i in range(head, split):
        if not level[i] and re.fullmatch(ATOM, tokens[i]):
            bind(i, i, permanent=True)
    stops = {'by', 'exact', 'apply', 'show', 'from', 'in', 'at', 'then', 'do', 'using',
             'intro', 'simp', 'rw', 'have', 'let', 'refine', 'obtain', 'with', 'where',
             'match', 'fun', 'if', 'rfl', 'change', 'else', 'return'}
    for i, word in enumerate(tokens):
        if word == '|' and i+1 < count:
            arrow = next((j for j in range(i+1, count) if level[j] == level[i] and
                          tokens[j] in ('=>', '|', ';', ':=')), None)
            if arrow is not None and tokens[arrow] == '=>':
                for z in range(i+1, arrow):
                    if re.fullmatch(ATOM, tokens[z]):
                        bind(i, z)
        if word == '{' and i in close:
            # The base expression before "with" is a use. Field labels are not.
            till = close[i]
            for z in range(i+1, till):
                if level[z] == level[i]+1 and tokens[z-1] in ('with', ',') and tokens[z+1] in (':=', ',', '}'):
                    skip.add(z)
        if word in ('(', '{', '[', '⦃', '∀', '∃', 'fun', 'λ', 'let', 'have', 'suffices',
                    'obtain', 'intro', 'intros', 'rintro', 'rename_i', 'variable', 'if', 'by_cases',
                    '∑', '∏', '∫', 'choose', 'with', '|'):
            j = i+1
            while j < count and re.fullmatch(ATOM, tokens[j]) and tokens[j] not in stops:
                if j > i+1 and line_ids[j] != line_ids[i]:
                    break
                j += 1
            stop = tokens[j] if j < count else ''
            at = i
            header = i < split
            if word in ('(', '{', '[', '⦃'):
                prev = i-1
                while prev >= 0 and tokens[prev] == ')' and prev in close.values():
                    prev = next(x for x, y in close.items() if y == prev)-1
                lam = prev >= 0 and tokens[prev] in ('fun', 'λ', '∀', '∃')
                if stop != ':' and not ((lam or header) and stop == ')'):
                    continue
                if lam:
                    at = prev
                elif not header:
                    continue
            if word == 'if' and stop != ':':
                continue
            if word in ('with', '|') and stop not in ('=>', '|', '⟩', ',', '←'):
                continue
            typ = tokens[j+1] if stop == ':' and j+1 < count and word != 'by_cases' else ''
            for z in range(i+1, j):
                bind(at, z, typ, header)
        if word == '⟨' and i and tokens[i-1] in ('obtain', 'rintro', 'with', 'intro', 'fun', 'let', 'λ', '|'):
            for z in range(i+1, close.get(i, count)):
                if re.fullmatch(ATOM, tokens[z]):
                    bind(i-1, z)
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
                         'declRangeExt.find?', 'dependencies env roots', 'usedDefinitions env roots',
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
    reject('statement tree', inventory, dict(files, Track87=mm.replace('∧', '∨', 1)))
    reject('proof tree', inventory, dict(files, Track87=mm.replace('⟨@', '⟨id @', 1)))
    for word in ('opaque', 'instance'):
        reject('unsupported declaration', sample, word + ' h : True := trivial')
    reject('type keyword', sample, 'unparsed structure X where')
    reject('python unused', python_inventory, 'def dead(): pass\ndef g(dead): return dead()\ng(None)')
    reject('python unused', python_inventory, 'def f():\n    def f(): pass\n    return 1\nf()')
    reject('python duplicate', python_inventory, 'def f(): pass\ndef f(): pass\nf()')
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
    check(sum(rejected.values()) >= 130, 'controls')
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
    python_inventory(Path(__file__).read_text())
    audit = (HERE / 'Audit.lean').read_text()
    ds, pubs = inventory(files, audit)
    print(f'PASS 3 frozen hashes, hygiene, {len(files)} Lean files, {len(ds)} named declarations, '
          f'{len(pubs)} public components, {sum(d.kind in DEFS for d in ds)} live definitions')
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
