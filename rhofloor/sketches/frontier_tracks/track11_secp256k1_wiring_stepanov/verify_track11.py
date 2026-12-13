#!/usr/bin/env python3
"""
Track 11 independent numerical spot-check script (all universal theorems are proved in Track11.lean):
1. secp256k1 Hasse cofactor-1 inequality 4p < (2n - p - 1)^2.
2. Four-example spot-check of the Q_4 doubling/chord polynomial identities F(xR) and Q4(xR).
3. Concrete toy elliptic curves y^2 = x^3 + 7 over F_13 (n = 7) and F_43 (n = 31):
   - group order, generator orbit, and 4-element shift fiber size <= 4 (including P = R doubling hits).
4. Lang-Frobenius-Trace exact sequence over F_{13^2} (m = 2, n = 7, n ∤ m):
   - Bombieri bound |#E(F_{169}) - 170| <= 3*13, |ker L| = 7, and im(Frob - id) == ker(Tr_2).
5. Bombieri (1973) dimension inequality for g in {1, 2, 4, 37}.
6. Pure-abscissa E1 (3*sqrt(p)), G4 (12*sqrt(p)), and 2-shift point count (9*sqrt(p)) on F_43.
"""
import cmath
import math

# 1. secp256k1 Hasse cofactor-1 certificate
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
assert p_secp + 1 <= 2 * n_secp
lhs = 4 * p_secp
rhs = (2 * n_secp - (p_secp + 1)) ** 2
assert lhs < rhs, "Hasse cofactor-1 failed!"
print(f"[PASS] secp256k1 Hasse cofactor-1: 4p < (2n - p - 1)^2 (bit gap: {rhs.bit_length() - lhs.bit_length()} bits)")

# 2. Four-example spot-check of Q_4 identities at doubling point x = xR and F(xR) (proved universally in Track11.lean)
for xR, a, b, c in [(2, 3, 5, 7), (-1, 0, 7, 11), (4, -3, 19, -5), (0, 0, 7, 1)]:
    yR2 = xR**3 + a*xR + b
    F_xR = -xR**3 + (3*xR - c)*xR**2 + (2*c*xR + a)*xR + (2*b + a*xR - c*xR**2)
    assert F_xR == 2 * yR2
    Q4_xR = (xR**4
             + (2*c - 4*xR)*xR**3
             + (c**2 - 2*a - 6*c*xR)*xR**2
             - (2*c**2*xR + 4*a*xR + 2*a*c + 8*b)*xR
             + (c**2*xR**2 - 2*a*c*xR - 4*b*xR + a**2 - 4*b*c))
    doubling_poly = (3*xR**2 + a)**2 - 4*yR2*(3*xR + c)
    assert Q4_xR == doubling_poly
print("[PASS] 4-example spot-check of F(xR) = 2*f(xR) and Q4(xR) = (3xR^2+a)^2 - 4f(xR)(3xR+c)")

# 3. Toy elliptic curves y^2 = x^3 + 7 over F_13 (n = 7) and F_43 (n = 31)
def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y1 - y2) * pow(x1 - x2, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

for p, n_expected in [(13, 7), (43, 31)]:
    pts = [None]
    for x in range(p):
        rhs = (x**3 + 7) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    assert len(pts) == n_expected
    G = pts[1]
    cur = None
    orbit = []
    for k in range(n_expected):
        orbit.append(cur)
        cur = ec_add(cur, G, 0, p)
    assert cur is None and len(set(orbit)) == n_expected
    doubling_hits = 0
    max_fiber = 0
    for c in range(1, p):
        for d in range(1, n_expected):
            S = []
            for k1 in range(1, n_expected):
                k2 = (k1 + d) % n_expected
                if k2 == 0:
                    continue
                if orbit[k2][0] == (orbit[k1][0] + c) % p:
                    S.append(k1)
                    if k1 == d:
                        doubling_hits += 1
            assert len(S) <= 4
            max_fiber = max(max_fiber, len(S))
    print(f"[PASS] y^2=x^3+7 over F_{p} (n={n_expected}): |E|={len(pts)}, max_fiber={max_fiber}, doubling_hits={doubling_hits}")

# 4. Exact Lang-Frobenius-Trace sequence over F_{13^2} = F_13[t]/(t^2 - 2) (2 is non-square mod 13)
p = 13
def fq_add(u, v): return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)
def fq_sub(u, v): return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)
def fq_mul(u, v): return ((u[0]*v[0] + 2*u[1]*v[1]) % p, (u[0]*v[1] + u[1]*v[0]) % p)
def fq_inv(u):
    den = (u[0]*u[0] - 2*u[1]*u[1]) % p
    invd = pow(den, -1, p)
    return ((u[0]*invd) % p, (-u[1]*invd) % p)
def fq_frob(u): return (u[0], (-u[1]) % p)  # since t^13 = t * (t^2)^6 = t * 2^6 = -t mod 13

def ec2_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if fq_add(y1, y2) == (0, 0): return None
        num = fq_mul((3, 0), fq_mul(x1, x1))
        den = fq_mul((2, 0), y1)
        lam = fq_mul(num, fq_inv(den))
    else:
        lam = fq_mul(fq_sub(y1, y2), fq_inv(fq_sub(x1, x2)))
    x3 = fq_sub(fq_sub(fq_mul(lam, lam), x1), x2)
    y3 = fq_sub(fq_mul(lam, fq_sub(x1, x3)), y1)
    return (x3, y3)

def ec2_neg(P):
    if P is None: return None
    return (P[0], ((-P[1][0]) % p, (-P[1][1]) % p))

def ec2_frob(P):
    if P is None: return None
    return (fq_frob(P[0]), fq_frob(P[1]))

fq_elems = [(a, b) for a in range(p) for b in range(p)]
sq_map = {}
for y in fq_elems:
    sq_map.setdefault(fq_mul(y, y), []).append(y)
E_fq2 = [None]
for x in fq_elems:
    rhs = fq_add(fq_mul(fq_mul(x, x), x), (7, 0))
    for y in sq_map.get(rhs, []):
        E_fq2.append((x, y))

# Verify Bombieri bound |#E(F_{13^2}) - (13^2 + 1)| <= 3 * 13 = 39 (actual deviation: |147 - 170| = 23)
assert abs(len(E_fq2) - (p*p + 1)) <= 3 * p
ker_lang = [P for P in E_fq2 if ec2_add(ec2_frob(P), ec2_neg(P)) is None]
im_lang = set(ec2_add(ec2_frob(P), ec2_neg(P)) for P in E_fq2)
ker_tr = set(P for P in E_fq2 if ec2_add(P, ec2_frob(P)) is None)
assert len(ker_lang) == 7
assert im_lang == ker_tr
assert len(im_lang) * 7 == len(E_fq2)
print(f"[PASS] F_{{13^2}} Lang-Trace exact sequence: |E(F_{{169}})|={len(E_fq2)}, |ker L|={len(ker_lang)}, im(L)==ker(Tr_2) (size {len(im_lang)})")

# 5. Bombieri (1973) dimension inequality for genera g = 1, 2, 4, 37
for g in [1, 2, 4, 37]:
    Q = g*g + 3*g + 2
    D = Q - 1
    L = Q + 2*g
    unknowns = (D + 1 - g) * (L + 1 - g)
    eqns = Q * D + L + 1
    assert unknowns > eqns
    assert D + Q * L == Q*Q + (2*g + 1)*Q - 1
print("[PASS] Bombieri (1973) dimension inequality verified for g in {1, 2, 4, 37}")

# 6. Pure-abscissa E1 (3*sqrt(p)), G4 (12*sqrt(p)), and 2-shift point count (9*sqrt(p)) on F_43
p = 43
pts43 = []
for x in range(p):
    rhs = (x**3 + 7) % p
    for y in range(p):
        if (y * y) % p == rhs:
            pts43.append((x, y))
max_e1_xi = max(abs(sum(cmath.exp(2j*math.pi*((xi*x)%p)/p) for x, _ in pts43)) for xi in range(1, p))
assert max_e1_xi <= 3 * math.sqrt(p)
max_g4_xi = 0.0
max_g4_cnt = 0.0
for c in range(1, p):
    cnt = sum(1 for x1, _ in pts43 for x2, _ in pts43 if x2 == (x1 + c) % p)
    max_g4_cnt = max(max_g4_cnt, abs(cnt - p))
    for xi in range(1, p):
        tot = sum(cmath.exp(2j*math.pi*((xi*x1)%p)/p)
                  for x1, _ in pts43 for x2, _ in pts43 if x2 == (x1 + c) % p)
        max_g4_xi = max(max_g4_xi, abs(tot))
assert max_g4_xi <= 12 * math.sqrt(p)
assert max_g4_cnt <= 9 * math.sqrt(p)
print(f"[PASS] F_43 pure-abscissa: E1 max={max_e1_xi:.2f}<=3sqrt(43), G4 max={max_g4_xi:.2f}<=12sqrt(43), |N_c-p| max={max_g4_cnt:.0f}<=9sqrt(43)")
