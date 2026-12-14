"""Independent verification suite for `modmul-mc-secp-p521` (NIST P-521 >= 1,052 & secp256k1 >= 515).

Checks:
  1. Small literal controls comparing direct 2^D enumeration against:
       - Euclidean floor sum `fs`,
       - zero-parity top-down D-vector recurrence (`strip_zero_par`),
       - P-521 single-D-loop complete 521-bit evaluator (`p521_odd_u_general`),
       - ±-pairing coprimality identity on half-faces.
  2. Sharpness witness `x_0 * ... * x_{D-2} * y_j`: explicit `MCCircuit` construction with exact
     `D + r - 2` AND gates, exhaustive simulation across all `2^{D - 1 + r}` inputs, and face-parity
     identity matrix computed directly from the simulated circuit outputs.
  3. Full NIST P-521 certificate:
       - 31-candidate small-divisor check => every y in [1, 32768) coprime to 2^521 - 1,
       - exact 521-bit quarter row r0 (Hamming weight 274) matching `ModMulMC/P521Cert.lean`,
       - exact 243-rotation identity `combine(rotations(r0), mask) == 3`,
       - exact half-face bit 0 == 1 => all-ones row => full rank 521 => MC >= 533 + 521 - 2 = 1,052.
  4. Full Bitcoin secp256k1 certificate:
       - all 1,024 w=255 strip XORs and 256 w=254 strip XORs via zero-parity D-loop,
       - exact match on all 256 face-parity rows (D >= 261) from `ModMulMC/SecpCert.lean`,
       - exact 256 x 256 left-inverse verification => full rank 256 => MC >= 261 + 256 - 2 = 515.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path


def fs(n: int, m: int, a: int, b: int = 0) -> int:
    """Exact sum_{x=0}^{n-1} floor((a*x + b)/m) via Euclidean reciprocity."""
    s = 0
    while n > 0:
        q, a = divmod(a, m)
        r, b = divmod(b, m)
        s += q * n * (n - 1) // 2 + r * n
        n, b = divmod(n * a + b, m)
        a, m = m, a
    return s


def rot_mod(y: int, mask: int, x: int, s: int) -> int:
    s %= y
    if s == 0:
        return x
    sh = x << s
    return (sh & mask) ^ (sh >> y)


def build_a(y: int, mask: int, c: int, k: int) -> int:
    if k == 0:
        return 0
    a0 = build_a(y, mask, c, k >> 1)
    a1 = a0 ^ rot_mod(y, mask, a0, ((k >> 1) * c) % y)
    if k & 1:
        a1 ^= 1 << (((k - 1) * c) % y)
    return a1


def pref_xor(y: int, mask: int, a: int) -> int:
    p = (a << 1) & mask
    sh = 1
    while sh < y:
        p = (p ^ (p << sh)) & mask
        sh <<= 1
    return p


def suff_xor_no0(y: int, mask: int, a_rev: int) -> int:
    p = a_rev >> 1
    sh = 1
    while sh < y:
        p = p ^ (p >> sh)
        sh <<= 1
    if a_rev & 1:
        p ^= mask
    return p & (mask ^ 1)


def odd_mask_rev(u: int) -> int:
    assert u >= 3 and (u & 1) == 1
    return (((1 << u) - 2) // 3) << 1


def eval_odd_d(u: int, z: int, d_init: int, n_bits: int, len_odd: int) -> int:
    if u == 1:
        return (z & (((1 << n_bits) - 1) ^ 1)) if len_odd else 0
    mask = (1 << u) - 1
    inv2 = (u + 1) >> 1
    hm = pow(2, n_bits - 1, u)
    d_vec = d_init
    z_prev = 0
    ans = 0
    for i in range(n_bits - 1, 0, -1):
        bit_d = (z >> i) & 1
        if bit_d == 1:
            d_vec = d_vec ^ rot_mod(u, mask, d_vec, hm)
            z_prev = (z_prev << 1) | 1
        else:
            if z_prev == 0:
                d_vec = d_init
                z_prev = 0
            else:
                ex = ((2 * z_prev + 1) * hm) % u
                d_vec = d_vec ^ rot_mod(u, mask, d_vec, hm) ^ rot_mod(u, mask, d_init, ex)
                z_prev = z_prev << 1
        bit_i = (d_vec & 1) ^ (len_odd & (z_prev & 1))
        ans |= bit_i << i
        hm = (hm * inv2) % u
    return ans


def strip_zero_par(p: int, y: int, w: int, n_bits: int) -> int:
    """Zero-parity top-down D-vector evaluator for XOR_{x=0}^{2^w - 1} ((x * y) % p)."""
    if y == 0:
        return 0
    assert (p & 1) == 1 and w >= 2
    L = 1 << w
    e = (y & -y).bit_length() - 1
    u = y >> e
    J = (y * (L - 1)) // p + 1
    k = J - 1
    lo_last = (k * p + y - 1) // y
    v_last = y * lo_last - k * p
    last_val = y * (L - 1) - k * p
    mask_y = (1 << y) - 1
    c_y = (-p) % y
    a_y = build_a(y, mask_y, c_y, k)
    mask_u = (1 << u) - 1
    if e == 0:
        a_u_rev = build_a(u, mask_u, p % u, k)
        pc = suff_xor_no0(u, mask_u, a_u_rev)
    else:
        p_y = pref_xor(y, mask_y, a_y)
        pc = 0
        for m in range(1, u):
            if (p_y >> (m << e)) & 1:
                pc |= 1 << (u - m)
    if u > 1:
        om_rev = odd_mask_rev(u)
        if k & 1:
            pc ^= om_rev
        v_last_hi = v_last >> e
        pl = ((((1 << (u - 1 - v_last_hi)) - 1) << 1) if v_last_hi + 1 < u else 0) ^ om_rev
    else:
        pl = 0
    n_hi = n_bits - e
    w_comp_hi = eval_odd_d(u, (p - 1) >> e, pc, n_hi, lo_last & 1)
    w_last_hi = eval_odd_d(u, last_val >> e, pl, n_hi, (L - lo_last) & 1)
    ans = (w_comp_hi ^ w_last_hi) << e
    ans |= fs(L, p, y) & 1
    for b in range(1, e + 1):
        m_b = y >> b
        for z_b, a_vec, n_str, len_o in [
            ((p - 1) >> b, a_y, k, lo_last & 1),
            (last_val >> b, 1 << v_last, 1, (L - lo_last) & 1),
        ]:
            q, r = divmod(z_b, m_b)
            const_p = ((m_b * q * (q - 1) // 2 + q * m_b + q * r) & 1) * (n_str & 1)
            acc = 0
            for v_idx in range(y):
                if (a_vec >> v_idx) & 1:
                    vp = v_idx >> b
                    acc ^= ((q & 1) * (vp & 1)) ^ ((1 if vp < r else 0) * ((r - vp) & 1))
            bit_b = ((len_o & (z_b & 1)) ^ const_p ^ acc) & 1
            ans ^= bit_b << b
    return ans


def p521_odd_u_general(n: int, u: int) -> int:
    """Single-D-loop zero-fs evaluator for XOR_{x < 2^{n-2}} ((x*u) % (2^n - 1)).

    Preconditions: `n >= 4`, `u` odd, `1 <= u < 2^{n-2}`.
    (Requires `n >= 4`: at `n = 3, u = 1`, `2^{n-2} = 2` so `XOR_{x < 2} x = 1 != 0`.)
    """
    assert n >= 4, f"p521_odd_u_general requires n >= 4 (got n={n})"
    assert (u & 1) == 1 and 1 <= u < (1 << (n - 2)), f"invalid odd u={u} for n={n}"
    if u == 1:
        return 0
    p = (1 << n) - 1
    mask = (1 << u) - 1
    om_rev = odd_mask_rev(u)
    k = u >> 2
    a_rev = build_a(u, mask, p % u, k)
    pc = suff_xor_no0(u, mask, a_rev)
    if k & 1:
        pc ^= om_rev
    lo_last = (k * p + u - 1) // u
    v_last = u * lo_last - k * p
    pl = ((((1 << (u - 1 - v_last)) - 1) << 1) if v_last + 1 < u else 0) ^ om_rev
    inv2 = (u + 1) >> 1
    hm_top = pow(2, n - 1, u)
    hm_next = (hm_top * inv2) % u
    dc_top = pc ^ rot_mod(u, mask, pc, hm_top)
    bit_top_c = (dc_top & 1) ^ (lo_last & 1)
    dc_next = dc_top ^ rot_mod(u, mask, dc_top, hm_next)
    bit_next_c = (dc_next & 1) ^ (lo_last & 1)
    r = u & 3
    if r == 1:
        bit_top_l = 0
        bit_next_l = 0
        d_vec = dc_next ^ pl
    else:
        dl_top = pl ^ rot_mod(u, mask, pl, hm_top)
        bit_top_l = (dl_top & 1) ^ (lo_last & 1)
        dl_next = pl ^ rot_mod(u, mask, pl, hm_next) ^ rot_mod(u, mask, pl, hm_top)
        bit_next_l = dl_next & 1
        d_vec = dc_next ^ dl_next
    ans = ((bit_top_c ^ bit_top_l) << 1) | (bit_next_c ^ bit_next_l)
    hm = hm_next
    for _ in range(n - 3):
        hm = (hm * inv2) % u
        d_vec = d_vec ^ rot_mod(u, mask, d_vec, hm)
        ans = (ans << 1) | (d_vec & 1)
    d0 = d_vec ^ rot_mod(u, mask, d_vec, 1)
    ex_idx = (u - (p % u)) % u
    ex_bit = (pc >> ex_idx) & 1
    bit0 = (d0 & 1) ^ ex_bit ^ (lo_last & 1) ^ (k & 1)
    return (ans << 1) | bit0


def check_small_controls() -> None:
    # 1. General odd moduli: literal enumeration vs strip_zero_par
    for p in [11, 13, 17, 19, 29, 31, 47, 61, 97, 127]:
        n_bits = p.bit_length()
        for w in range(2, n_bits):
            L = 1 << w
            for y in range(min(p, 48)):
                lit = 0
                for x in range(L):
                    lit ^= (x * y) % p
                got = strip_zero_par(p, y, w, n_bits)
                assert got == lit, f"strip_zero_par mismatch p={p}, w={w}, y={y}: {got} != {lit}"

    # 2. Small Mersenne moduli: literal enumeration vs p521_odd_u_general & ±-pairing half-face
    for n in range(5, 11):
        p = (1 << n) - 1
        L_q = 1 << (n - 2)
        L_h = 1 << (n - 1)
        for u in range(1, min(L_q, 64), 2):
            lit = 0
            for x in range(L_q):
                lit ^= (x * u) % p
            got = p521_odd_u_general(n, u)
            assert got == lit, f"Mersenne quarter mismatch n={n}, u={u}: {got} != {lit}"
        for y in range(1, min(p, 64)):
            if math.gcd(y, p) == 1:
                lit_h = 0
                for x in range(L_h):
                    lit_h ^= (x * y) % p
                expected_h = p * (fs(L_h, p, y) & 1)
                assert lit_h == expected_h, f"Mersenne half mismatch n={n}, y={y}"

    # 3. Sharpness benchmark F(x, y)_j = (prod_{i=0}^{D-2} x_i) & y_j:
    # Build and exhaustively simulate an explicit MCCircuit (AND gates over affine forms)
    # with exact AND gate count D + r - 2 on all 2^{(D - 1) + r} inputs!
    def build_sharpness_mc_circuit(
        D: int, r: int
    ) -> tuple[int, list[tuple[tuple[int, int], tuple[int, int]]], list[tuple[int, int]]]:
        """Return (n_inputs, and_gates, output_affines) matching ModMulMC/Defs.lean's MCCircuit.

        Each affine form is `(const_bit, wire_bitmask)` over the `n_inputs + t` available wires.
        """
        n_in = (D - 1) + r
        gates: list[tuple[tuple[int, int], tuple[int, int]]] = []
        # Prefix chain computing prod_{i=0}^{D-2} x_i in D - 2 AND gates:
        if D == 2:
            prefix_wire = 0
        else:
            gates.append(((0, 1 << 0), (0, 1 << 1)))  # wire n_in + 0 = x_0 & x_1
            prefix_wire = n_in
            for i in range(2, D - 1):
                gates.append(((0, 1 << prefix_wire), (0, 1 << i)))
                prefix_wire = n_in + len(gates) - 1
        # Output fan-out computing prefix & y_j in r AND gates:
        outputs: list[tuple[int, int]] = []
        for j in range(r):
            y_wire = (D - 1) + j
            gates.append(((0, 1 << prefix_wire), (0, 1 << y_wire)))
            out_wire = n_in + len(gates) - 1
            outputs.append((0, 1 << out_wire))
        return n_in, gates, outputs

    def eval_mc_circuit(
        n_in: int,
        gates: list[tuple[tuple[int, int], tuple[int, int]]],
        outputs: list[tuple[int, int]],
        inp_bits: int,
    ) -> int:
        wires = inp_bits
        for t, ((c_l, m_l), (c_r, m_r)) in enumerate(gates):
            lhs = c_l ^ ((wires & m_l).bit_count() & 1)
            rhs = c_r ^ ((wires & m_r).bit_count() & 1)
            if lhs & rhs:
                wires |= 1 << (n_in + t)
        out = 0
        for j, (c_o, m_o) in enumerate(outputs):
            bit_j = c_o ^ ((wires & m_o).bit_count() & 1)
            if bit_j:
                out |= 1 << j
        return out

    for D in range(2, 5):
        for r in range(1, 4):
            n_in, gates, outputs = build_sharpness_mc_circuit(D, r)
            assert len(gates) == D + r - 2, f"Expected {D + r - 2} AND gates, got {len(gates)}"
            x_mask = (1 << (D - 1)) - 1
            # Exhaustively check circuit evaluation against sharpTarget(D, r) on all 2^{n_in} inputs:
            table: list[int] = []
            for inp in range(1 << n_in):
                got = eval_mc_circuit(n_in, gates, outputs, inp)
                x_all_one = (inp & x_mask) == x_mask
                expected = (inp >> (D - 1)) if x_all_one else 0
                assert got == expected, f"Sharpness circuit mismatch D={D}, r={r}, inp={inp}: {got} != {expected}"
                table.append(got)
            # Compute all r D-dimensional face-parity rows directly from simulated circuit outputs:
            mat = []
            for j in range(r):
                row = 0
                for sub in range(1 << D):
                    x_bits = sub & x_mask
                    yj = (sub >> (D - 1)) & 1
                    inp = x_bits | (yj << ((D - 1) + j))
                    row ^= table[inp]
                mat.append(row)
            assert mat == [1 << j for j in range(r)]
    print("[PASS] Small literal controls (strip_zero_par, Mersenne single-D-loop, ±-pairing, sharpness MCCircuit)")


def check_p521() -> None:
    p521 = (1 << 521) - 1
    # 1. Verify 521 is prime and 31 candidate check proves all 1 <= y < 32768 coprime to 2^521 - 1
    assert all(521 % d != 0 for d in range(2, 23))
    for k in range(1, 32):
        q = 1042 * k + 1
        assert p521 % q != 0, f"Unexpected factor {q}!"
    assert 1042 * 32 + 1 > 32768

    # 2. Compute exact 521-bit quarter row r0 on x < 2^519, y < 2^14
    r0 = 0
    for u in range(1, 16384, 2):
        w = p521_odd_u_general(521, u)
        cur = u
        e = 0
        while cur < 16384:
            r0 ^= rot_mod(521, p521, w, e)
            cur <<= 1
            e += 1
    expected_q = 0x1f9772a4986bb3fcde5f51d3c5a615a44404e440118ccd7a043cd7b881a26e33779a34612d54c61e6d5ed7e28d71cfa85c1a75de7fc4f27e407ffc68f703b8a77ef
    rot_mask = 0xfa8802a8ba995d48481bd3bb3b72d949995dc515762812ee729654ba9b0fc1483a0203af917364cc96aca5c67f7f196151912281974cd247d180004599a552fbc6
    assert r0 == expected_q
    assert r0.bit_count() == 274
    assert rot_mask.bit_count() == 243

    # Cross-check constants directly against ModMulMC/P521Cert.lean
    p521_cert_text = (Path(__file__).resolve().parent / "ModMulMC" / "P521Cert.lean").read_text()
    assert f"def p521QuarterVal : Nat := {hex(expected_q)}" in p521_cert_text
    assert f"def p521RotMask : Nat := {hex(rot_mask)}" in p521_cert_text

    # 3. Verify 243-rotation identity -> 1 + X (= 3)
    comb = 0
    for i in range(521):
        if (rot_mask >> i) & 1:
            comb ^= rot_mod(521, p521, r0, i)
    assert comb == 3

    # 4. Verify half-face bit 0 == 1 on x < 2^520, 2^14 <= y < 2^15
    L520 = 1 << 520
    half_bit0 = 0
    for y in range(16384, 32768):
        half_bit0 ^= fs(L520, p521, y) & 1
    assert half_bit0 == 1
    print(f"[PASS] NIST P-521: r0 wt={r0.bit_count()}, 243-rot=3, half_bit0=1 => MC >= {533 + 521 - 2}")


def check_secp256k1() -> None:
    p_secp = (1 << 256) - (1 << 32) - 977
    vals255 = [strip_zero_par(p_secp, y, 255, 256) for y in range(1024)]
    vals254 = [strip_zero_par(p_secp, y, 254, 256) for y in range(256)]

    # Extract secp faces, rows, left inverse from ModMulMC/SecpCert.lean directly (self-contained check!)
    cert_path = Path(__file__).resolve().parent / "ModMulMC" / "SecpCert.lean"
    text = cert_path.read_text()

    def parse_tree_leaves(def_name: str) -> list[int]:
        idx = text.index(f"def {def_name} : BinTree :=")
        end = text.index("\n\n", idx)
        block = text[idx:end]
        out: list[int] = []
        pos = 0
        while True:
            j = block.find(".leaf ", pos)
            if j == -1:
                break
            k = j + len(".leaf ")
            m = k
            while m < len(block) and block[m] not in " )\n":
                m += 1
            out.append(int(block[k:m], 0))
            pos = m
        return out

    ws = parse_tree_leaves("secpFaceWTree")
    ms = parse_tree_leaves("secpFaceMTree")
    rows = parse_tree_leaves("secpRowsTree")
    invs = parse_tree_leaves("secpLeftInvTree")
    assert len(ws) == len(ms) == len(rows) == len(invs) == 256

    for i in range(256):
        w, m, r = ws[i], ms[i], rows[i]
        assert w in (254, 255)
        assert w + m.bit_count() >= 261
        arr = vals255 if w == 255 else vals254
        assert m < len(arr)
        got = 0
        for y, v in enumerate(arr):
            if (y & m) == y:
                got ^= v
        assert got == r, f"secp face {i} (w={w}, m={m}) mismatch!"

    for i, mask in enumerate(invs):
        acc = 0
        for j, r in enumerate(rows):
            if (mask >> j) & 1:
                acc ^= r
        assert acc == (1 << i), f"secp left-inverse row {i} mismatch!"

    print(f"[PASS] Bitcoin secp256k1: all 256 faces (D >= 261) + 256x256 inverse verified => MC >= {261 + 256 - 2}")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so assertions stay enabled")
    check_small_controls()
    check_p521()
    check_secp256k1()
    print("[PASS] ALL Track 28 independent verification checks succeeded!")


if __name__ == "__main__":
    main()
    sys.exit(0)
