#!/usr/bin/env python3
"""Independent source, numerical and mutation checks. No Lean process is started."""
from collections import Counter
from hashlib import sha256
from math import comb
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONTIER = ROOT / "RhoFloor/Frontier"
BLUEPRINT = ROOT / "sketches/blueprints/alien_hunter_12c"
HASHES = {
    "ALIEN_HUNT_12C.md": "53b84e41838a24f93c8ab55eeb56e9c68bda57041d183c3f557b8b6b69d8aafd",
    "CATALYTIC_PROOFS_12C.md": "eb3e6b5805af6d7398f7aa96fc1a2ab8fa477d9ab373c1b2262f9b83aeb15975",
    "probe_alien12c.py": "a93852a4704fc30cab84647ed4a6842046e77e6342d20868687756ee491e6993",
}
BANNED = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
          "extern", "maxHeartbeats", "maxRecDepth", "linter.")
URI = "file:" + "//"
CAP = "track82_master_capstone"
IDENT = r"(?:«[^»\n]+»|[\w'₀-₉]+)"
NAME = IDENT + r"(?:\." + IDENT + r")*"
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"((?:(?:private|public|protected|noncomputable|partial|meta)\s+)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|namespace|end)\s+("
    + NAME + ")"
)


def require(test, message):
    if not test:
        raise ValueError(message)


def hashes(stage):
    for name, want in HASHES.items():
        require(sha256(stage[name]).hexdigest() == want, "Stage 1 digest " + name)


def strip(text):
    """Blank line comments, nested block comments and escaped strings."""
    out = list(text)
    pos = depth = 0
    quoted = False
    while pos < len(text):
        pair = text[pos:pos + 2]
        size = 1
        if quoted:
            if text[pos] == "\\":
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
            if pair == "--":
                size = len(text[pos:].split("\n", 1)[0])
            elif text[pos] == '"':
                quoted = True
            else:
                pos += 1
                continue
        for j in range(pos, pos + size):
            if out[j] != "\n":
                out[j] = " "
        pos += size
    require(not depth and not quoted, "unclosed comment or string")
    return "".join(out)


def declarations(text):
    scope = []
    hits = list(DECL.finditer(text))
    thm_hits = 0
    for index, match in enumerate(hits):
        mods, kind, name = match.groups()
        if kind == "namespace":
            scope.append(name)
        elif kind == "end":
            require(scope and scope.pop() == name, "namespace imbalance")
        else:
            if kind in {"theorem", "lemma"}:
                thm_hits += 1
            require(scope and scope[0] == "RhoFloor.Track82", "declaration outside Track82")
            full = ".".join(scope[1:] + [name])
            stop = hits[index + 1].start() if index + 1 < len(hits) else len(text)
            yield full, kind, "private" in mods.split(), text[match.end():stop]
    require(not scope, "open scope")
    require(thm_hits == len(re.findall(r"\b(?:theorem|lemma)\b", text)),
            "unrecognized theorem or lemma declaration")


def capstone(body, names):
    """Parse the two trees independently, allowing only direct proof leaves."""
    left, sep, right = body.partition(":=")
    require(sep and left.strip().startswith(":"), "malformed capstone")
    left = left.strip()[1:]
    leaves = []

    def parse(s, typ):
        start, split, end = ("(", "∧", ")") if typ else ("⟨", ",", "⟩")
        pos = 0

        def node():
            nonlocal pos
            if s.startswith(start, pos):
                pos += 1
                a = node()
                require(s.startswith(split, pos), "tree separator")
                pos += 1
                b = node()
                require(s.startswith(end, pos), "tree close")
                pos += 1
                return a, b
            match = re.match((r"type_of%@" if typ else "@") + "(" + NAME + ")", s[pos:])
            require(match, "nonconstant leaf")
            pos += match.end()
            if typ:
                leaves.append(match[1])
            return match[1]

        result = node()
        require(pos == len(s), "extra capstone text")
        return result

    require(parse("".join(left.split()), True) == parse("".join(right.split()), False),
            "type and proof trees differ")
    require(Counter(leaves) == Counter(names), "incomplete theorem or lemma coverage")


def sources(files):
    names, defs, bodies = [], [], []
    private = 0
    for name, raw in files.items():
        require(URI not in raw.casefold(), "local URL in " + name)
        if not name.endswith(".lean"):
            continue
        require(len(raw.splitlines()) < 1500, "LOC " + name)
        for token in BANNED:
            require(token.casefold() not in raw.casefold(), "raw token " + token)
        if name == "Audit.lean":
            continue
        clean = strip(raw)
        if name == "Track82.lean":
            imports = re.findall(r"(?m)^public import RhoFloor\.Frontier\.(Track82\w+)$", clean)
            expected = [p[:-5] for p in files if p.startswith("Track82") and
                        p.endswith(".lean") and p != name]
            require(Counter(imports) == Counter(expected), "umbrella imports")
            entries = list(declarations(clean))
            require(len(entries) == 1 and entries[0][:3] == (CAP, "theorem", False),
                    "unexpected umbrella")
            body = entries[0][3]
            continue
        for full, kind, hidden, part in declarations(clean):
            if kind in {"theorem", "lemma"}:
                if hidden:
                    private += 1
                else:
                    names.append(full)
            if kind in {"def", "abbrev"}:
                defs.append((full, hidden, name, len(bodies)))
            tokens = set(re.findall(r"(?<![.\w'₀-₉])" + IDENT, part))
            qualified = set(re.findall(r"\b" + NAME, part))
            bodies.append((name, tokens, qualified))
    require(len(names) == len(set(names)) > 0, "duplicate or empty theorem set")
    capstone(body, names)
    for full, hidden, src_file, own in defs:
        token = full.split(".")[-1]
        is_method = "." in full
        valid_quals = {full, "Track82." + full, "RhoFloor.Track82." + full}
        def referenced(other_file, tokens, qualified):
            if hidden and other_file != src_file:
                return False
            if token in tokens or not valid_quals.isdisjoint(qualified):
                return True
            if is_method and any(q.endswith("." + token) for q in qualified):
                return True
            return False
        require(any(i != own and referenced(f, toks, quals)
                    for i, (f, toks, quals) in enumerate(bodies)),
                "unused definition " + full)
    return len(names), private, len(defs)


def product_check(source):
    """Read the actual linear forms and output wiring, then test all word pairs."""
    rows = source.split("![", 1)[1].split("]", 1)[0].split(",")
    forms = [sum(1 << int(i) for i in re.findall(r"p\.coeff (\d+)", row)) for row in rows]
    require(len(forms) == 13, "form count")
    matrices = []
    for d in range(9):
        body = source.split(f"private theorem diagonal{d} ", 1)[1].split(":= by", 1)[0]
        indices = re.findall(r"forms p (\d+) \* forms q (\d+)", body)
        require(indices and all(i == j for i, j in indices), "diagonal wiring")
        matrices.append(sum(1 << int(i) for i, _ in indices))

    def evaluate(rows, x):
        return sum(((x & mask).bit_count() % 2) << i for i, mask in enumerate(rows))

    for x in range(32):
        for y in range(32):
            want = 0
            for i in range(5):
                if (x >> i) & 1:
                    want ^= y << i
            got = evaluate(matrices, evaluate(forms, x) & evaluate(forms, y))
            require(got == want, "five-bit multiplier")


def contraction(n):
    values = []
    for x in range(1 << n):
        z = [(x >> i) & 1 for i in range(n)]
        a = z[0] & z[1]
        b = (a ^ z[2]) & (a ^ z[3])
        c = (a ^ z[0] ^ z[2]) & (a ^ z[6])
        d = (b ^ c ^ z[4]) & (a ^ c ^ z[5])
        values.append(d if n == 7 else (d ^ z[7]) & (a ^ z[8]))
    for i in range(n):
        for j in range(1 << n):
            if j & (1 << i):
                values[j] ^= values[j ^ (1 << i)]
    deg = max(j.bit_count() for j, bit in enumerate(values) if bit)
    rows = {}
    for j, bit in enumerate(values):
        if bit and j.bit_count() == deg:
            for i in range(n):
                if j & (1 << i):
                    face = j ^ (1 << i)
                    rows[face] = rows.get(face, 0) ^ (1 << i)
    basis = {}
    for v in rows.values():
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return deg, len(basis)


def arithmetic():
    require([((6*n + 5) << (n-1)) - 8 for n in range(2, 6)] == [26, 84, 224, 552],
            "Tellegen ledger")
    require(7**35 < 6**30 * 2**21 and 8**88 < 7**77 * 2**48, "GV certificates")
    require(comb(512, 3) > 2**24, "row capacity")
    for n in [65536, 65537, 66047, 66048] + [2**i + j for i in range(17, 80)
                                               for j in (-1, 0, 1)]:
        q, m = n // 512, (n-1).bit_length() + 2
        b = (107*q + m + 28) // m + 1
        for k, length, w, t in ((11*q, (20*b+10)//11, (11*m+4)//5, 8),
                                (12*q, (50*b+28)//29, (5*m+1)//2, 7)):
            require(2*(k+1) < (length-b)*(w//t+1) and length <= 2**m and
                    length*w + k+1 + 2*(3*q+k+2) <= n, "code parameters")
    require([2*65536 + i*128 - 2 for i in (9, 8, 3)] == [132222, 132094, 131454],
            "endpoints")
    for n in range(29, 256):
        if n < 32:
            mu = 234 if n == 29 else 243
        elif n <= 47 or 70 <= n < 74:
            mu = (2*(n//3+1)-1)*(13 if n <= 47 else 18)
        else:
            mu = (2*(n//4+1)-1)*24
        bill = (12*n+10)*mu
        clean = 3*n**3 + 13*n**2 + 28*n
        scalar = 2*n**3 + 7*n**2 + 23*n + 12
        require(bill < clean and (n < 70 or bill < scalar), "finite comparison")
        if n == 40:
            require(bill == 171990 < 198450 < clean == 213920, "forty")
        if n == 255:
            require(5407*bill < 1000*clean < 5408*bill, "ratio")
    require([contraction(7), contraction(9)] == [(4, 7), (5, 8)], "leading ranks")
    require(17 + 27*(32+27+1) + 44 < 2**15 and 16+27 > 3*16-6, "unbalanced")
    require(2**57 < 28**12 < 2**58 and 2**64 < 2**48 * sum(28**i for i in range(13)),
            "replay tax")


def mutations(files, stage):
    tests = []

    def change(name, old, new):
        data = files[name]
        require(old in data, "mutation anchor " + old)
        changed = {**files, name: data.replace(old, new, 1)}
        tests.append(lambda: sources(changed))

    for token in BANNED:
        change("Audit.lean", "import Lean", "import Lean\n-- " + token.swapcase())
    change("Track82.lean", "module", "module\n" * 1500)
    change("Track82.lean", "module", "module\n-- " + URI)
    change("Track82.lean", "public import", "-- public import")
    change("Track82.lean", "type_of% @affine_four", "type_of% @affine_plotkin")
    change("Track82.lean", "@affine_four⟩", "@affine_plotkin⟩")
    change("Track82.lean", "@affine_plotkin,", "(@affine_plotkin),")
    close = "end RhoFloor.Track82"
    for line in ("lemma absent : True := by trivial",
                 "theorem absent : True := by trivial",
                 "public protected lemma omittedL : True := by trivial",
                 "@[simp] public protected theorem omittedT (x : ℕ) :\n    x + 0 = x := Nat.add_zero x",
                 "lemma «omitted» : True := by trivial",
                 "unknown_mod lemma badSyntax : True := by trivial",
                 "private def orphan := 23",
                 "private def scratch := 23",
                 "def scratch := 23",
                 "def lonely := 0 -- lonely",
                 "abbrev vacantAlias := B"):
        change("Track82Batch.lean", close, line + "\n" + close)
    change("Track82Cubic.lean", close, "private def scratch := 23\n" + close)
    for key in stage:
        tests.append(lambda key=key: hashes({**stage, key: stage[key] + b"\n"}))
    tests.append(lambda: product_check(files["Track82Five.lean"].replace("![p.coeff 0", "![p.coeff 1")))
    for i, test in enumerate(tests, 1):
        try:
            test()
        except ValueError:
            continue
        raise ValueError(f"mutation {i} escaped")
    return len(tests)


def main():
    os.sched_setaffinity(0, {1})
    require(os.sched_getaffinity(0) == {1}, "CPU binding")
    files = {p.name: p.read_text() for p in sorted(FRONTIER.glob("Track82*.lean"))}
    modules = len(files)
    files.update({p.name: p.read_text() for p in HERE.iterdir() if p.is_file()})
    stage = {key: (BLUEPRINT / key).read_bytes() for key in HASHES}
    hashes(stage)
    print("PASS CPU 1, three Stage 1 SHA-256 digests")
    pub, priv, defs = sources(files)
    print(f"PASS {modules} modules plus Audit, LOC < 1500, raw bans and local URL checks")
    print(f"PASS {pub} public component theorems/lemmas + capstone, {priv} private")
    print(f"PASS {defs} definitions/abbreviations, 0 unused (file-scoped lexical heuristic; Audit.lean certifies kernel reachability)")
    product_check(files["Track82Five.lean"])
    arithmetic()
    print("PASS 1024 five-bit products, cost and code parameters, ranks, ceilings, replay")
    count = mutations(files, stage)
    print(f"PASS rejected {count}/{count} negative controls")


if __name__ == "__main__":
    main()
