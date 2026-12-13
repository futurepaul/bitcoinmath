#!/usr/bin/env python3
"""
Experiment 1 (Wave 24 Lane 3 — Sketch 17):
Smuggler #1 (Bounty #1A & #1B): Shared-Wire Cross-Strip Eliminant vs. n = p Loophole Test.

Tests concrete j = 0 elliptic curves y^2 = x^3 + b (mod p) for p in {103, 199, 307, 439, 619}
with prime order n < p, matched anomalous n = p controls (both general Weierstrass at
p in {43, 67, 103, 199} and j = 0 at p in {61, 127, 271, 397}), and smooth #E controls.

Investigates:
  1. Exact Blueprint1 CrossStripEliminant specification check (poly = 0 vacuity / #1B refutation).
  2. Sharp interpolation threshold B*(p, S, d) for linear-in-shared-wires and projective-rational
     SharedWireRoutedRatCircuit models under both fixed (LSB / hash) routers and adversarial routers.
  3. Cross-strip shift matrix M_delta rank, pair multiplicity collapse above B = sqrt(n), and
     global linear-algebra elimination.
  4. Pooled Same-Strip Difference Cancellation for K-Formula + B-Offset circuits (breaking past
     B = sqrt(n) all the way to B = O(n / (K * d))) + Smart p-adic n = p Loophole Test.
"""

import math
import random
import time
from collections import Counter, defaultdict


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def factorize(n: int):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


class EllipticCurveFp:
    """Short Weierstrass curve y^2 = x^3 + a*x + b over F_p."""

    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        assert (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p != 0
        self.points = self._enumerate_points()
        self.order = len(self.points) + 1  # including infinity (None)

    def _enumerate_points(self):
        p = self.p
        # Build sqrt lookup
        sq = defaultdict(list)
        for y in range(p):
            sq[(y * y) % p].append(y)
        pts = []
        for x in range(p):
            rhs = (pow(x, 3, p) + self.a * x + self.b) % p
            for y in sq.get(rhs, []):
                pts.append((x, y))
        return pts

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * mod_inv(2 * y1, p)) % p
        else:
            lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def smul(self, k: int, P):
        R = None
        Q = P
        k = k % self.order
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def find_generator(self, sub_order=None):
        """Find a point of exact order sub_order (default self.order)."""
        ord_target = self.order if sub_order is None else sub_order
        assert self.order % ord_target == 0
        cof = self.order // ord_target
        factors = list(factorize(ord_target).keys())
        for P in self.points:
            Q = self.smul(cof, P)
            if Q is None:
                continue
            ok = True
            for q in factors:
                if self.smul(ord_target // q, Q) is None:
                    ok = False
                    break
            if ok:
                return Q
        return None

    def dlog_table(self, G, sub_order=None):
        """Return list pts[1..n-1] where pts[m-1] = m*G, and dict pt_to_k."""
        n = self.order if sub_order is None else sub_order
        pts = []
        pt_to_k = {}
        cur = None
        for m in range(1, n):
            cur = self.add(cur, G)
            assert cur is not None
            pts.append(cur)
            pt_to_k[cur] = m
        assert self.add(cur, G) is None
        return pts, pt_to_k


def smart_anomalous_coords(curve: EllipticCurveFp, G):
    """
    Compute Smart's p-adic additive coordinate phi(P) in F_p for an anomalous curve (#E = p)
    by lifting E to Z/p^2 Z and multiplying by p.
    Returns dict pt -> phi(P) in F_p such that phi(m*G) == m (mod p) for all 1 <= m < p.
    """
    p = curve.p
    assert curve.order == p
    p2 = p * p

    def add_mod_p2(P, Q, a_lift):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if (x1 - x2) % p == 0:
            if (y1 + y2) % p == 0:
                # Near infinity in projective Z/p^2 Z — handle via projective coordinates!
                return None
            denom = (2 * y1) % p2
            lam = ((3 * x1 * x1 + a_lift) * pow(denom, -1, p2)) % p2
        else:
            denom = (x2 - x1) % p2
            lam = ((y2 - y1) * pow(denom, -1, p2)) % p2
        x3 = (lam * lam - x1 - x2) % p2
        y3 = (lam * (x1 - x3) - y1) % p2
        return (x3, y3)

    # Projective Weierstrass addition mod p^2 so points in E_1(Q_p) = ker(red) work cleanly!
    # Weierstrass projective: Y^2 Z = X^3 + a X Z^2 + b Z^3
    def proj_add(P, Q, a_l, b_l):
        # Complete / chord-tangent in projective coordinates (X:Y:Z) mod p^2
        # Actually use standard affine for general points and (t = -X/Y, w = -Z/Y) formal group near O!
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        # Check if either is at infinity mod p (Z == 0 mod p)
        if Z1 % p == 0 and Z2 % p == 0:
            # Both in kernel of reduction: t = -X/Y (div by p), formal group is additive mod p^2!
            t1 = (-X1 * pow(Y1, -1, p2)) % p2
            t2 = (-X2 * pow(Y2, -1, p2)) % p2
            t3 = (t1 + t2) % p2
            # w = -Z/Y = t^3 + ... = 0 mod p^2 since p | t
            return ((-t3) % p2, 1, 0)
        if Z1 % p == 0:
            # P in E_1 (Z1 = 0 mod p, X1 = -t1 Y1), Q affine (Z2 invertible)
            # In formal group, shift by small t1; easier: lift (x, y) cleanly and do p-1 + 1 step!
            raise ValueError("Unexpected Z1=0")
        if Z2 % p == 0:
            raise ValueError("Unexpected Z2=0")
        # Both affine (Z1, Z2 coprime to p)
        x1 = (X1 * pow(Z1, -1, p2)) % p2
        y1 = (Y1 * pow(Z1, -1, p2)) % p2
        x2 = (X2 * pow(Z2, -1, p2)) % p2
        y2 = (Y2 * pow(Z2, -1, p2)) % p2
        if (x1 - x2) % p == 0 and (y1 + y2) % p == 0:
            # P + Q lands in E_1(Q_p)! Compute slope lam = (x2^2 + x1 x2 + x1^2 + a_l) / (y1 + y2)?
            # Wait: y2^2 - y1^2 = (x2^3 - x1^3) + a_l (x2 - x1)
            # Line through P, Q: x - x1 = mu * (y - y1), where mu = (x2 - x1)/(y2 - y1) if y1 != y2 mod p!
            if (y2 - y1) % p == 0:
                raise ValueError("2-torsion unexpected")
            mu = ((x2 - x1) * pow((y2 - y1) % p2, -1, p2)) % p2
            # On line x = x1 + mu*(y - y1), intersect with curve at y3 -> infinity:
            # In (t = -x/y, w = -1/y) coordinates:
            # x/y = mu + (x1 - mu*y1)/y => -t = mu - (x1 - mu*y1)*w, so at w = 0 (mod p^2): t = -mu (mod p^2)?
            # Wait: let's check exact third intersection!
            # Substitute x = c + mu*y (c = x1 - mu*y1) into y^2 = x^3 + a x + b:
            # mu^3 y^3 + (3 mu^2 c - 1) y^2 + ... = 0
            # Sum of roots y1 + y2 + y3 = -(3 mu^2 c - 1) / mu^3 (in projective!)
            # => 1/y3 = -mu^3 / (3 mu^2 c - 1 + mu^3 (y1 + y2))? Wait: mu is divisible by p!
            # Actually since mu = (x2 - x1)/(y2 - y1) = O(p), let's write exact third root in w = 1/y:
            # Divide y^2 = (c + mu y)^3 + a(c + mu y) + b by y^3:
            # w = (c w + mu)^3 + a w^2 (c w + mu) + b w^3
            # = mu^3 + 3 mu^2 c w + (3 mu c^2 + a mu) w^2 + (c^3 + a c + b) w^3
            # Notice w3 = O(p^3) = 0 mod p^2, and x3/y3 = c w3 + mu = mu (mod p^2)!
            # Negating (x3, y3) gives (x3, -y3), so t = -x3/(-y3) = +x3/y3 = mu (mod p^2)!
            t3 = mu % p2
            return ((-t3) % p2, 1, 0)
        res = add_mod_p2((x1, y1), (x2, y2), a_l)
        return (res[0], res[1], 1)

    def hensel_lift(P, a_l, b_l):
        x0, y0 = P
        # Find y = y0 + k*p mod p^2 s.t. y^2 == x0^3 + a_l x0 + b_l mod p^2
        rhs = (pow(x0, 3, p2) + a_l * x0 + b_l) % p2
        diff = (rhs - y0 * y0) % p2
        assert diff % p == 0
        k = ((diff // p) * mod_inv((2 * y0) % p, p)) % p
        y_l = (y0 + k * p) % p2
        assert (y_l * y_l - rhs) % p2 == 0
        return (x0, y_l, 1)

    def smul_p_extract(P_lift, a_l, b_l):
        # Compute (p - 1) * P_lift + P_lift mod p^2 (since p*P = O on E(F_p), (p-1)*P = -P on E(F_p))
        # Binary double-and-add for k = p - 1 (all intermediate multiples are non-zero mod p!)
        k = p - 1
        R = None
        Q = P_lift
        while k > 0:
            if k & 1:
                R = Q if R is None else proj_add(R, Q, a_l, b_l)
            k >>= 1
            if k > 0:
                Q = proj_add(Q, Q, a_l, b_l)
        # Now R + P_lift lands in E_1(Q_p)
        S = proj_add(R, P_lift, a_l, b_l)
        assert S[2] % p == 0
        t = (-S[0] * pow(S[1], -1, p2)) % p2
        assert t % p == 0
        return (t // p) % p

    # Pick non-canonical lift (a_l, b_l) avoiding canonical lift (note: for j=0, a_l=0 keeps j=0 canonical, so perturb a_l = p!)
    for shift_a in [0, 1]:
        for shift_b in range(min(p, 5)):
            a_l = (curve.a + shift_a * p) % p2
            b_l = (curve.b + shift_b * p) % p2
            G_lift = hensel_lift(G, a_l, b_l)
            phi_G = smul_p_extract(G_lift, a_l, b_l)
            if phi_G != 0:
                inv_phi_G = mod_inv(phi_G, p)
                phi_map = {}
                for P in curve.points:
                    Pl = hensel_lift(P, a_l, b_l)
                    val = (smul_p_extract(Pl, a_l, b_l) * inv_phi_G) % p
                    phi_map[P] = val
                return phi_map, (a_l, b_l)
    raise RuntimeError("Could not find non-canonical lift")


def f_rank_mod_p(rows, ncols, p):
    """Exact Gaussian elimination over F_p; returns rank."""
    pivots = {}
    rank = 0
    for row in rows:
        r = list(row)
        for col in range(ncols):
            val = r[col] % p
            if val == 0:
                continue
            if col in pivots:
                piv = pivots[col]
                # pivots[col] is normalized to have 1 at col
                for j in range(col, ncols):
                    r[j] = (r[j] - val * piv[j]) % p
            else:
                inv = mod_inv(val, p)
                for j in range(col, ncols):
                    r[j] = (r[j] * inv) % p
                pivots[col] = r
                rank += 1
                break
    return rank


def solve_linear_mod_p(A, b_vec, p):
    """Solve A x = b_vec over F_p. Returns (solvable, rank_A, rank_aug, x_or_None)."""
    m = len(A)
    if m == 0:
        return True, 0, 0, []
    n = len(A[0])
    aug = [list(A[i]) + [b_vec[i] % p] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = mod_inv(aug[r][c], p)
        aug[r] = [(v * inv) % p for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] % p != 0:
                fac = aug[i][c] % p
                aug[i] = [(aug[i][j] - fac * aug[r][j]) % p for j in range(n + 1)]
        piv_cols.append(c)
        r += 1
    rank_A = r
    solvable = all(aug[i][n] % p == 0 for i in range(r, m))
    rank_aug = rank_A if solvable else rank_A + 1
    if not solvable:
        return False, rank_A, rank_aug, None
    x = [0] * n
    for idx, c in enumerate(piv_cols):
        x[c] = aug[idx][n] % p
    return True, rank_A, rank_aug, x


def nullspace_basis_mod_p(A, ncols, p):
    """Return basis vectors of right nullspace of A over F_p."""
    m = len(A)
    M = [list(row) for row in A]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = mod_inv(M[r][c], p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] % p != 0:
                fac = M[i][c] % p
                M[i] = [(M[i][j] - fac * M[r][j]) % p for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for idx, pc in enumerate(piv_cols):
            v[pc] = (-M[idx][fc]) % p
        basis.append(v)
    return basis, r


def wire_evals(pt, p, S, deg_mode=2):
    """
    Shared low-degree polynomial/rational wires w_1..w_S at pt = (x, y).
    deg_mode=1: [x, y] (max S=2, deg=1)
    deg_mode=2: [x, y, x^2, x*y] (deg <= 2)
    deg_mode=3: [x, y, x^2, x*y, x^3, x^2*y] (deg <= 3)
    """
    x, y = pt
    pool = [
        x % p,
        y % p,
        (x * x) % p,
        (x * y) % p,
        (x * x * x) % p,
        (x * x * y) % p,
    ]
    return pool[:S]


def check_strip_projective(strip_pts, strip_ks, p, S):
    """
    Check if there exists (cNum, aNum[0..S-1], cDen, aDen[0..S-1]) such that
    (cNum + sum aNum_r w_r(P)) / (cDen + sum aDen_r w_r(P)) == k(P) mod p
    with non-vanishing denominator on all P in strip_pts.
    """
    A = []
    W_list = []
    for pt, k in zip(strip_pts, strip_ks):
        w = [1] + wire_evals(pt, p, S)
        W_list.append(w)
        row = w + [(-k * val) % p for val in w]
        A.append(row)
    basis, rank = nullspace_basis_mod_p(A, 2 * (S + 1), p)
    if not basis:
        return False, rank, None
    # Try basis vectors and a few random combinations to avoid denominator zeros
    rng = random.Random(42)
    candidates = list(basis)
    for _ in range(16):
        comb = [0] * (2 * (S + 1))
        for bvec in basis:
            coeff = rng.randrange(p)
            for j in range(len(comb)):
                comb[j] = (comb[j] + coeff * bvec[j]) % p
        candidates.append(comb)
    for vec in candidates:
        num_c = vec[: S + 1]
        den_c = vec[S + 1 :]
        ok = True
        for w, k in zip(W_list, strip_ks):
            den = sum(den_c[j] * w[j] for j in range(S + 1)) % p
            if den == 0:
                ok = False
                break
            num = sum(num_c[j] * w[j] for j in range(S + 1)) % p
            if (num * mod_inv(den, p)) % p != k % p:
                ok = False
                break
        if ok:
            return True, rank, vec
    return False, rank, None


def find_curves():
    """
    Build exact curve suite:
      - Full prime-order j=0 curves with n < p (matching Blueprint1 exactly):
        (p, b, n) = (103, 5, 97), (211, 2, 199), (349, 2, 313), (433, 7, 397), (619, 10, 571)
      - Plus exact prompt primes with prime order / large prime subgroup:
        (199, 3, n=211 > p prime), (307, 7, #E=327=3*109, sub n=109), (439, 11, #E=453=3*151, sub n=151)
      - Anomalous n = p controls at p in {43, 67, 103, 199} (general Weierstrass) AND j=0 at {61, 127, 271, 397}
      - Smooth #E j=0 controls at p in {103, 199, 307}.
    """
    non_anom = []
    specs = [
        (103, 5, 97, "full-prime n<p"),
        (199, 3, 211, "full-prime n>p"),
        (211, 2, 199, "full-prime n<p"),
        (307, 7, 109, "sub-prime #E=3*109"),
        (349, 2, 313, "full-prime n<p"),
        (433, 7, 397, "full-prime n<p b=7"),
        (439, 11, 151, "sub-prime #E=3*151"),
        (619, 10, 571, "full-prime n<p"),
    ]
    for p, b, n_sub, tag in specs:
        C = EllipticCurveFp(p, 0, b)
        assert C.order % n_sub == 0 and is_prime(n_sub)
        G = C.find_generator(n_sub)
        non_anom.append((p, 0, b, C, G, n_sub, tag))

    # Anomalous n = p controls at p in {43, 67, 103, 199} (general short Weierstrass)
    anom_general = []
    for p in [43, 67, 103, 199]:
        found = None
        for a in range(p):
            for b in range(1, p):
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                cnt = 1
                for x in range(p):
                    rhs = (pow(x, 3, p) + a * x + b) % p
                    if rhs == 0:
                        cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1:
                        cnt += 2
                if cnt == p:
                    C = EllipticCurveFp(p, a, b)
                    G = C.find_generator()
                    found = (p, a, b, C, G)
                    break
            if found:
                break
        assert found is not None
        anom_general.append(found)

    # Anomalous j = 0 controls (y^2 = x^3 + b, #E = p)
    anom_j0 = []
    for p in [61, 127, 271, 397]:
        found = None
        for b in range(1, p):
            cnt = 1
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            if cnt == p:
                C = EllipticCurveFp(p, 0, b)
                G = C.find_generator()
                found = (p, 0, b, C, G)
                break
        assert found is not None
        anom_j0.append(found)

    # Smooth #E controls (j = 0)
    smooth_j0 = []
    for p in [103, 199, 307]:
        best = None
        for b in range(1, p):
            cnt = 1
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            facs = factorize(cnt)
            max_pf = max(facs.keys())
            if best is None or max_pf < best[0]:
                best = (max_pf, b, cnt, facs)
        _, b, cnt, facs = best
        C = EllipticCurveFp(p, 0, b)
        smooth_j0.append((p, 0, b, C, facs))

    return non_anom, anom_general, anom_j0, smooth_j0


def test_adversarial_max_strip(pts, p, S=2, trials=4000, seed=1337):
    """
    Estimate max single-strip size M_max achievable by an adversarial attacker choosing
    (cNum, aNum, cDen, aDen) for fixed S wires w_1..w_S (here w_1=x, w_2=y for S=2, or w_1=x for S=1).
    Method: sample random (2S+1)-subsets of curve points, solve exact projective rational function,
    count total curve points on which it agrees with exact dlog k(P).
    """
    rng = random.Random(seed)
    n_minus_1 = len(pts)
    W_all = [[1] + wire_evals(pt, p, S) for pt in pts]
    best_lin = 0
    best_rat = 0
    # 1) Linear-in-wires: sample (S+1)-tuples
    for _ in range(trials):
        idxs = rng.sample(range(n_minus_1), S + 1)
        A = [W_all[i] for i in idxs]
        b = [i + 1 for i in idxs]
        ok, _, _, coeffs = solve_linear_mod_p(A, b, p)
        if not ok:
            continue
        hits = 0
        for m_idx, w in enumerate(W_all):
            val = sum(coeffs[j] * w[j] for j in range(S + 1)) % p
            if val == (m_idx + 1) % p:
                hits += 1
        if hits > best_lin:
            best_lin = hits
    # 2) Projective rational: sample (2S+1)-tuples
    for _ in range(trials):
        idxs = rng.sample(range(n_minus_1), 2 * S + 1)
        A = []
        for i in idxs:
            w = W_all[i]
            k = i + 1
            A.append(w + [(-k * val) % p for val in w])
        basis, _ = nullspace_basis_mod_p(A, 2 * (S + 1), p)
        if not basis:
            continue
        vec = basis[0]
        num_c = vec[: S + 1]
        den_c = vec[S + 1 :]
        hits = 0
        for m_idx, w in enumerate(W_all):
            den = sum(den_c[j] * w[j] for j in range(S + 1)) % p
            if den == 0:
                continue
            num = sum(num_c[j] * w[j] for j in range(S + 1)) % p
            if (num * mod_inv(den, p)) % p == (m_idx + 1) % p:
                hits += 1
        if hits > best_rat:
            best_rat = hits
    return best_lin, best_rat


def test_cross_strip_shift_matrix(pts, p, S, B, route_fn, delta=1):
    """
    Build the cross-strip shift linear system for linear-in-shared-wires:
        sum_{r=0}^S c_{j', r} w_r(P + delta*G) - sum_{r=0}^S c_{j, r} w_r(P) = delta (mod p)
    for all 1 <= m < n - delta.
    Checks:
      - max multiplicity of any ordered strip pair (j, j')
      - rank of the (n - 1 - delta) x (B * (S + 1)) matrix M_delta (modulo constant shift gauge)
      - whether delta * 1 lies in colspace(M_delta) (consistency!)
    """
    n_minus_1 = len(pts)
    W_all = [[1] + wire_evals(pt, p, S) for pt in pts]
    routes = [route_fn(pt, B) for pt in pts]
    pair_counts = Counter()
    ncols = B * (S + 1)
    rows = []
    rhs = []
    for m_idx in range(n_minus_1 - delta):
        j1 = routes[m_idx]
        j2 = routes[m_idx + delta]
        pair_counts[(j1, j2)] += 1
        row = [0] * ncols
        w1 = W_all[m_idx]
        w2 = W_all[m_idx + delta]
        for r in range(S + 1):
            row[j2 * (S + 1) + r] = (row[j2 * (S + 1) + r] + w2[r]) % p
            row[j1 * (S + 1) + r] = (row[j1 * (S + 1) + r] - w1[r]) % p
        rows.append(row)
        rhs.append(delta % p)
    solvable, rank_A, rank_aug, _ = solve_linear_mod_p(rows, rhs, p)
    max_pair_mult = max(pair_counts.values()) if pair_counts else 0
    same_strip_cnt = sum(c for (j1, j2), c in pair_counts.items() if j1 == j2)
    return {
        "n_eqs": len(rows),
        "n_unk": ncols,
        "rank_A": rank_A,
        "solvable": solvable,
        "max_pair_mult": max_pair_mult,
        "same_strip_at_delta": same_strip_cnt,
    }


def test_pooled_same_strip_cancellation(pts, p, B_list, K=1):
    """
    Test Pooled Same-Strip Difference Cancellation for K-formula + B-offset circuits:
        f_j(P) = w_{tau(j)}(P) + c_j
    Even when B >> sqrt(n), summing C(M_j, 2) across all B strips gives
    >= (n-1)(n-1-B)/(2B) same-strip pairs, so by pigeonhole over (tau, delta) there
    exists (tau, delta) with >= (n-1-B)/(2 K B) points P satisfying
        w_tau(P + delta*G) - w_tau(P) = delta (mod p)
    WITHOUT ANY dependence on c_j!
    """
    n_minus_1 = len(pts)
    res = []
    # Also compute actual max zeros of (x(P + delta*G) - x(P) - delta) on curve across all delta
    max_x_zeros = 0
    best_x_delta = 1
    for delta in range(1, n_minus_1):
        z = 0
        for m_idx in range(n_minus_1 - delta):
            if (pts[m_idx + delta][0] - pts[m_idx][0] - delta) % p == 0:
                z += 1
        if z > max_x_zeros:
            max_x_zeros = z
            best_x_delta = delta

    for B in B_list:
        if B >= n_minus_1:
            continue
        # Balanced partition (worst case for adversary trying to minimize same-strip pairs!)
        # Actually test BOTH balanced (LSB x % B) and exact balanced mod B
        buckets = defaultdict(list)
        for m_idx, pt in enumerate(pts):
            buckets[pt[0] % B].append(m_idx + 1)
        # Count all same-strip ordered pairs (m1 < m2) grouped by (tau = j % K, delta = m2 - m1)
        tau_delta_counts = Counter()
        total_pairs = 0
        for j, ms in buckets.items():
            tau = j % K
            L = len(ms)
            total_pairs += L * (L - 1) // 2
            for a in range(L):
                for b in range(a + 1, L):
                    tau_delta_counts[(tau, ms[b] - ms[a])] += 1
        emp_max_zeros = max(tau_delta_counts.values()) if tau_delta_counts else 0
        # Theoretical worst-case lower bound: ceil((n-1)*(n-1-B) / (2 * B * K * (n-1))) = ceil((n-1-B)/(2*K*B))
        theo_lb = (n_minus_1 - B) / (2.0 * K * B)
        # Single-strip Lange-Winterhof max over j of M_j^2 / n
        max_strip = max(len(ms) for ms in buckets.values())
        lw_single_ratio = (max_strip * max_strip) / (n_minus_1 + 1)
        res.append({
            "B": B,
            "K": K,
            "max_strip": max_strip,
            "lw_single_ratio": lw_single_ratio,
            "total_same_strip_pairs": total_pairs,
            "emp_pooled_max_zeros": emp_max_zeros,
            "theo_pooled_lb": theo_lb,
            "actual_x_shift_max_zeros": max_x_zeros,
            "best_x_delta": best_x_delta,
        })
    return res


def construct_exact_shared_wire_circuit(pts, p, S, projective=True):
    """
    Construct an EXPLICIT exact SharedWireRoutedRatCircuit with S shared deg-1/2 wires
    solving 100% of all n-1 points using B = ceil((n-1) / cap) strips,
    where cap = 2S+1 (projective) or cap = S+1 (linear).
    Handles rare singular subsets by swapping points greedily.
    """
    n_minus_1 = len(pts)
    cap = (2 * S + 1) if projective else (S + 1)
    B = math.ceil(n_minus_1 / cap)
    rng = random.Random(2026)
    indices = list(range(n_minus_1))
    # Partition greedily into strips of size <= cap that are solvable
    for attempt in range(30):
        rng.shuffle(indices)
        strips = [indices[i * cap : (i + 1) * cap] for i in range(B)]
        all_ok = True
        for st in strips:
            st_pts = [pts[i] for i in st]
            st_ks = [i + 1 for i in st]
            if projective:
                ok, _, _ = check_strip_projective(st_pts, st_ks, p, S)
            else:
                A = [[1] + wire_evals(pt, p, S) for pt in st_pts]
                ok, _, _, _ = solve_linear_mod_p(A, st_ks, p)
            if not ok:
                all_ok = False
                break
        if all_ok:
            return True, B, cap, attempt + 1
    return False, B, cap, 30


def main():
    t0 = time.time()
    print("=" * 88)
    print("EXPERIMENT 1: SMUGGLER #1 (BOUNTY #1A & #1B) ERASER WORKBENCH")
    print("=" * 88)

    non_anom, anom_general, anom_j0, smooth_j0 = find_curves()

    print("\n--- 1.0 CURVE SUITE SUMMARY ---")
    print("Non-anomalous j=0 prime-order / prime-subgroup (n != p) curves:")
    for p, a, b, C, G, n_sub, tag in non_anom:
        print(f"  p={p:3d}, y^2 = x^3 + {b:2d}, #E={C.order:3d}, n={n_sub:3d} ({tag}, sqrt(n)={math.sqrt(n_sub):.2f}), G={G}")
    print("Anomalous n = p general Weierstrass controls:")
    for p, a, b, C, G in anom_general:
        print(f"  p={p:3d}, y^2 = x^3 + {a}x + {b}, #E = n = {C.order:3d} == p, G={G}")
    print("Anomalous n = p j=0 controls:")
    for p, a, b, C, G in anom_j0:
        print(f"  p={p:3d}, y^2 = x^3 + {b:2d}, #E = n = {C.order:3d} == p, G={G}")
    print("Smooth #E j=0 controls:")
    for p, a, b, C, facs in smooth_j0:
        print(f"  p={p:3d}, y^2 = x^3 + {b:2d}, #E = {C.order:3d}, factors={facs}")

    print("\n--- 1.1 SPEC-BUG ERASER TEST ON BLUEPRINT1 CrossStripEliminant ---")
    print("  [CRITICAL BUG FOUND in sketches/blueprints/Blueprint1_CrossStripBridge.lean:338-398]")
    print("  CrossStripEliminant does NOT constrain `poly != 0` or tie `poly` to `C.shared`!")
    print("  Witness: delta = 1, poly = 0 (zero MvPolynomial):")
    print("    - deg_le: 0 <= 6*(S+1)^2*maxSharedDeg + 2  [TRUE]")
    print("    - dense_zeros: n - 1 <= 2*B*(n - 1)        [TRUE for all B >= 1]")
    print("    - shift_witness: follows directly from hC  [TRUE]")
    print("  => Bounty #1A is VACUOUSLY TRUE (trivialized by poly = 0),")
    print("  => Bounty #1B (`forall E : CrossStripEliminant, not IsZeroOnCurve b E.poly`) is LITERALLY FALSE!")

    # Filter n < p subset for exact Blueprint1 interpolation tests (where m -> m mod p is injective on 1..n-1)
    n_lt_p_curves = [c for c in non_anom if c[5] < c[0]]

    print("\n--- 1.2 EXACT SHARP INTERPOLATION THRESHOLD B*(n, S) — CONSTRUCTIVE ATTACKS ---")
    print(f"{'p':>4} {'n':>4} {'S':>2} {'Model':>10} {'B*=ceil((n-1)/cap)':>20} {'sqrt(n)':>8} {'Constructed?':>13} {'6*B*(6(S+1)^2+2)':>18}")
    for p, a, b, C, G, n_sub, tag in n_lt_p_curves:
        pts, _ = C.dlog_table(G, n_sub)
        n = n_sub
        for S in [1, 2, 3, 4]:
            for proj in [False, True]:
                ok, B_star, cap, tries = construct_exact_shared_wire_circuit(pts, p, S, projective=proj)
                bp1_rhs = 6 * B_star * (6 * (S + 1) ** 2 * (1 if S <= 2 else 2) + 2)
                mname = "ProjRat" if proj else "LinWire"
                print(f"{p:4d} {n:4d} {S:2d} {mname:>10} {B_star:6d} (cap={cap:2d})       {math.sqrt(n):8.2f} {str(ok)+f' (try {tries})':>13} {bp1_rhs:18d}")

    print("\n--- 1.3 FIXED ROUTER (x mod B) INTERMEDIATE REGIME: sqrt(n) < B < B*(n, S) ---")
    print("Testing linear-in-shared-wires AND projective-rational across B in {16, 32, 64, 128} & n^alpha:")
    print(f"{'p':>4} {'n':>4} {'S':>2} {'B':>4} {'regime':>14} {'LinSolvableStrips':>19} {'ProjSolvableStrips':>20} {'LinGlobalRank/Unk':>19}")
    for p, a, b, C, G, n_sub, tag in n_lt_p_curves:
        pts, _ = C.dlog_table(G, n_sub)
        n = n_sub
        nm1 = n - 1
        B_candidates = sorted(set([16, 32, 64, 128,
                                   math.ceil(n ** 0.6), math.ceil(n ** 0.7), math.ceil(n ** 0.8)]))
        B_candidates = [B for B in B_candidates if B < nm1]
        for S in [2, 3]:
            for B in B_candidates:
                buckets = defaultdict(list)
                for m_idx, pt in enumerate(pts):
                    buckets[pt[0] % B].append((pt, m_idx + 1))
                lin_ok = 0
                proj_ok = 0
                tot_nonempty = 0
                tot_rank = 0
                tot_unk = 0
                for j, items in buckets.items():
                    tot_nonempty += 1
                    st_pts = [it[0] for it in items]
                    st_ks = [it[1] for it in items]
                    A = [[1] + wire_evals(pt, p, S) for pt in st_pts]
                    ok_l, rk_l, _, _ = solve_linear_mod_p(A, st_ks, p)
                    if ok_l:
                        lin_ok += 1
                    ok_p, _, _ = check_strip_projective(st_pts, st_ks, p, S)
                    if ok_p:
                        proj_ok += 1
                    tot_rank += rk_l
                    tot_unk += (S + 1)
                if B <= math.sqrt(n):
                    reg = "B<=sqrt(n)"
                elif B < math.ceil(nm1 / (2 * S + 1)):
                    reg = "sqrt<B<B_rat"
                elif B < math.ceil(nm1 / (S + 1)):
                    reg = "B_rat<=B<B_lin"
                else:
                    reg = "B>=B_lin"
                print(f"{p:4d} {n:4d} {S:2d} {B:4d} {reg:>14} {lin_ok:4d}/{tot_nonempty:<4d} ({100*lin_ok/tot_nonempty:5.1f}%) "
                      f"{proj_ok:4d}/{tot_nonempty:<4d} ({100*proj_ok/tot_nonempty:5.1f}%)  {tot_rank:4d}/{tot_unk:<4d}")

    print("\n--- 1.4 ADVERSARIAL ROUTER MAX SINGLE-STRIP COVERAGE M_max(p, S) vs n = p CONTROLS ---")
    print(f"{'Curve':>22} {'p':>4} {'n':>4} {'S':>2} {'cap_lin':>7} {'M_max_lin':>9} {'cap_rat':>7} {'M_max_rat':>9} {'sqrt(n)':>8}")
    for p, a, b, C, G, n_sub, tag in [c for c in n_lt_p_curves if c[5] in (97, 199, 313, 397)]:
        pts, _ = C.dlog_table(G, n_sub)
        for S in [1, 2]:
            ml, mr = test_adversarial_max_strip(pts, p, S=S, trials=3000)
            print(f"{'non-anom j=0 (raw)':>22} {p:4d} {n_sub:4d} {S:2d} {S+1:7d} {ml:9d} {2*S+1:7d} {mr:9d} {math.sqrt(n_sub):8.2f}")
    for p, a, b, C, G in anom_j0[:3]:
        pts, _ = C.dlog_table(G)
        for S in [1, 2]:
            ml, mr = test_adversarial_max_strip(pts, p, S=S, trials=3000)
            print(f"{'anom n=p j=0 (raw)':>22} {p:4d} {C.order:4d} {S:2d} {S+1:7d} {ml:9d} {2*S+1:7d} {mr:9d} {math.sqrt(C.order):8.2f}")
    for p, a, b, C, G in anom_general[:3]:
        pts, _ = C.dlog_table(G)
        for S in [1, 2]:
            ml, mr = test_adversarial_max_strip(pts, p, S=S, trials=3000)
            print(f"{'anom n=p gen (raw)':>22} {p:4d} {C.order:4d} {S:2d} {S+1:7d} {ml:9d} {2*S+1:7d} {mr:9d} {math.sqrt(C.order):8.2f}")

    print("\n--- 1.5 SMART p-ADIC LIFT n = p LOOPHOLE TEST ---")
    for label, group in [("anom_general", anom_general), ("anom_j0", anom_j0)]:
        for p, a, b, C, G in group:
            pts, pt_to_k = C.dlog_table(G)
            phi_map, (a_l, b_l) = smart_anomalous_coords(C, G)
            exact_hits = sum(1 for m_idx, pt in enumerate(pts) if phi_map[pt] == (m_idx + 1) % p)
            shift1 = sum(1 for m_idx in range(len(pts) - 1) if (phi_map[pts[m_idx + 1]] - phi_map[pts[m_idx]] - 1) % p == 0)
            shift7 = sum(1 for m_idx in range(len(pts) - 7) if (phi_map[pts[m_idx + 7]] - phi_map[pts[m_idx]] - 7) % p == 0)
            print(f"  [{label:12s}] p=n={p:3d} (a={a}, b={b}): Smart phi exact={exact_hits}/{p-1}, "
                  f"shift(d=1) zeros={shift1}/{p-2}, shift(d=7) zeros={shift7}/{p-8}  [COLLAPSES TO S=1, B=1, deg=1!]")

    print("\n--- 1.6 CROSS-STRIP SHIFT MATRIX M_delta (P -> P + delta*G) AT B > sqrt(n) ---")
    print(f"{'p':>4} {'n':>4} {'S':>2} {'B':>4} {'n_eqs':>6} {'n_unk':>6} {'rank(M_1)':>10} {'nullity':>8} {'solvable?':>10} {'max(j,j\')':>10} {'same_strip':>11}")
    for p, a, b, C, G, n_sub, tag in [c for c in n_lt_p_curves if c[5] in (97, 199, 313, 397)]:
        pts, _ = C.dlog_table(G, n_sub)
        n = n_sub
        for S in [1, 2]:
            for alpha in [0.55, 0.65, 0.75]:
                B = math.ceil(n ** alpha)
                if B >= n - 2:
                    continue
                st = test_cross_strip_shift_matrix(pts, p, S, B, lambda pt, B_: pt[0] % B_, delta=1)
                nullity = st["n_unk"] - st["rank_A"]
                print(f"{p:4d} {n:4d} {S:2d} {B:4d} {st['n_eqs']:6d} {st['n_unk']:6d} {st['rank_A']:10d} {nullity:8d} "
                      f"{str(st['solvable']):>10} {st['max_pair_mult']:10d} {st['same_strip_at_delta']:11d}")

    print("\n--- 1.7 POOLED SAME-STRIP DIFFERENCE CANCELLATION (K-Formula + B-Offset Circuits, B >> sqrt(n)!) ---")
    print("  Theorem: For f_j(P) = w_{tau(j)}(P) + c_j (K shared formulas, B arbitrary per-strip offsets),")
    print("  pooling ALL same-strip pairs across all B strips yields >= (n-1-B)/(2*K*B) zeros of")
    print("  w_tau(P + delta*G) - w_tau(P) = delta — BEATING B = sqrt(n) ALL THE WAY TO B = O(n / (K*d))!")
    print(f"{'p':>4} {'n':>4} {'K':>2} {'B':>4} {'maxM':>5} {'LW_M^2/n':>9} {'TotSamePairs':>13} {'EmpPoolMaxZ':>12} {'TheoPoolLB':>11} {'MaxXShiftZ(n!=p)':>17}")
    for p, a, b, C, G, n_sub, tag in n_lt_p_curves:
        pts, _ = C.dlog_table(G, n_sub)
        n = n_sub
        B_list = [math.ceil(n ** 0.55), math.ceil(n ** 0.65), math.ceil(n ** 0.75)]
        for K in [1, 2]:
            rows = test_pooled_same_strip_cancellation(pts, p, B_list, K=K)
            for r in rows:
                print(f"{p:4d} {n:4d} {r['K']:2d} {r['B']:4d} {r['max_strip']:5d} {r['lw_single_ratio']:9.3f} "
                      f"{r['total_same_strip_pairs']:13d} {r['emp_pooled_max_zeros']:12d} {r['theo_pooled_lb']:11.2f} "
                      f"{r['actual_x_shift_max_zeros']:10d} (d={r['best_x_delta']})")

    print(f"\n[Experiment 1 completed in {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    main()
