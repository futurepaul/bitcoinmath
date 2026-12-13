#!/usr/bin/env python3
"""
RhoFloor — Ephemeral Colab GPU "Watch Circuits Choke" Attack-Toy Microscope
===========================================================================
Puts a real PyTorch GPU microscope onto differentiable TC^0, B_2 (DiffLogicNet),
and group-equivariant neural circuits attempting to invert toy secp-shaped
elliptic curves (secp6k1..secp12k1) vs. NIST r1, anomalous, smooth, affine,
and random controls.

Phases:
  0. Exact elliptic-curve & control ladder verification (b = 6..12)
  1. Model 1 — Differentiable Depth-2 TC^0 (Soft-LTF -> exact discrete THR o THR):
       1A: Minimum memorization width W_mem*(b) across curves & controls
       1B: 80/20 held-out generalization (both x-disjoint & point-random splits)
       1C: Task 2 curve membership isValidSecpX(x) (b = 7..12)
  2. Model 2 — Differentiable 16-Gate B_2 Logic Gate Network (DiffLogicNet):
       Depth D in {2,3,4,6,8} x Width W in {16,32,64,128} on b = 6..10
       (block-diagonal multi-width GPU vectorization, mathematically identical!)
       Exact hard-argmax B_2 evaluation, Gate-Type Census (XOR vs nonlinear),
       layer-by-layer SVD effective rank, exact F_2 rank, and max gate correlation.
  3. Model 3 — Group-Equivariance Self-Supervision Stress Test (Q1 + Sketch 02):
       10% labeled anchors + 100% unlabeled group law f(P+Q)=f(P)+f(Q) (+ GLV)
       comparing MLP-256, Soft-TC0-256, Multi-Harmonic MLP-256, and DirectTable
       (batched across S seeds on GPU) across Prime, r1, Anom, Smooth, Aff_shift,
       and Aff_full (b = 7, 8, 9), with full Fourier character-spectrum diagnostics.

Usage:
  python3 attack_microscope.py --verify-only
  python3 attack_microscope.py --output results.json
  python3 attack_microscope.py --resume results.json --output results.json
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import sys
import time
import zlib
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple


def det_hash(s: str) -> int:
    return zlib.crc32(s.encode("utf-8")) & 0xFFFFFFFF


# =============================================================================
# Phase 0: Pure-Python Exact Elliptic Curve & Control Ladder (Zero External Deps)
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def ec_add(
    P: Optional[Tuple[int, int]],
    Q: Optional[Tuple[int, int]],
    a: int,
    p: int,
) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * modinv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * modinv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(
    k: int,
    P: Optional[Tuple[int, int]],
    a: int,
    p: int,
) -> Optional[Tuple[int, int]]:
    R: Optional[Tuple[int, int]] = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_curve_points(a: int, b_coef: int, p: int) -> List[Tuple[int, int]]:
    """Return all affine points (x, y) on y^2 = x^3 + a*x + b_coef (mod p)."""
    sq: Dict[int, List[int]] = {}
    for y in range(p):
        y2 = (y * y) % p
        sq.setdefault(y2, []).append(y)
    pts: List[Tuple[int, int]] = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b_coef) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts


def find_generator(pts: List[Tuple[int, int]], a: int, p: int) -> Tuple[int, int]:
    """Find deterministic smallest (x, y) generator of full order n = len(pts) + 1."""
    n = len(pts) + 1
    factors: List[int] = []
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)

    for P in sorted(pts):
        if ec_mul(n, P, a, p) is not None:
            continue
        ok = True
        for q in factors:
            if ec_mul(n // q, P, a, p) is None:
                ok = False
                break
        if ok:
            return P
    raise RuntimeError(f"Curve a={a}, p={p} of order {n} is not cyclic!")


def find_glv_params(
    p: int,
    n: int,
    G: Tuple[int, int],
    k_of_pt: Dict[Tuple[int, int], int],
) -> Optional[Tuple[int, int]]:
    """Find smallest nontrivial cube root beta mod p and matching lambda mod n."""
    if p % 3 != 1:
        return None
    betas = [x for x in range(2, p) if pow(x, 3, p) == 1]
    if not betas:
        return None
    beta = min(betas)
    gx, gy = G
    phi_G = ((beta * gx) % p, gy)
    if phi_G not in k_of_pt:
        return None
    lam = k_of_pt[phi_G]
    if (lam * lam + lam + 1) % n != 0:
        return None
    for (x, y), k in k_of_pt.items():
        phi_P = ((beta * x) % p, y)
        if k_of_pt[phi_P] != (lam * k) % n:
            return None
    return (beta, lam)


def discover_prime_k1_b12() -> Tuple[int, int]:
    """Discover smallest 12-bit prime p in [2053..4093], p == 1 mod 3, y^2 = x^3 + 7 prime n != p."""
    for p in range(2053, 4094, 2):
        if p % 3 != 1 or not is_prime(p):
            continue
        pts = enumerate_curve_points(0, 7, p)
        n = len(pts) + 1
        if n != p and is_prime(n):
            return (p, n)
    raise RuntimeError("No 12-bit prime-order secp12k1 curve found!")


@dataclass
class CurveInstance:
    name: str
    family: str  # "prime", "r1", "anom", "smooth"
    b: int
    p: int
    a: int
    b_coef: int
    n: int
    G: Tuple[int, int]
    glv: Optional[Tuple[int, int]]
    pts_by_k: List[Optional[Tuple[int, int]]]
    k_of_pt: Dict[Tuple[int, int], int]
    smooth_legendre_exact: Optional[bool] = None
    two_torsion_x: Optional[int] = None


def build_curve(name: str, family: str, b: int, p: int, a: int, b_coef: int, expected_n: Optional[int] = None) -> CurveInstance:
    pts = enumerate_curve_points(a % p, b_coef % p, p)
    n = len(pts) + 1
    if expected_n is not None and n != expected_n:
        raise AssertionError(f"{name}: expected n={expected_n}, got {n}")
    G = find_generator(pts, a % p, p)
    pts_by_k: List[Optional[Tuple[int, int]]] = [None] * n
    k_of_pt: Dict[Tuple[int, int], int] = {}
    cur: Optional[Tuple[int, int]] = None
    for k in range(1, n):
        cur = ec_add(cur, G, a % p, p)
        assert cur is not None, f"Premature O at k={k} for {name}"
        pts_by_k[k] = cur
        k_of_pt[cur] = k
    assert ec_add(cur, G, a % p, p) is None, f"Order check failed for {name}"
    assert len(k_of_pt) == n - 1, f"Duplicate point in cyclic orbit for {name}"

    glv = find_glv_params(p, n, G, k_of_pt) if (a == 0 and p % 3 == 1 and family == "prime") else None
    if family == "prime":
        assert glv is not None, f"GLV verification failed for {name}"

    smooth_leg = None
    x0 = None
    if family == "smooth" and n % 2 == 0:
        T = pts_by_k[n // 2]
        assert T is not None and T[1] == 0
        x0 = T[0]
        ok = True
        for k in range(1, n):
            if k == n // 2:
                continue
            x, _ = pts_by_k[k]  # type: ignore
            leg = pow((x - x0) % p, (p - 1) // 2, p)
            is_nr = 1 if leg == p - 1 else 0
            if (k & 1) != is_nr:
                ok = False
                break
        smooth_leg = ok

    return CurveInstance(
        name=name,
        family=family,
        b=b,
        p=p,
        a=a % p,
        b_coef=b_coef % p,
        n=n,
        G=G,
        glv=glv,
        pts_by_k=pts_by_k,
        k_of_pt=k_of_pt,
        smooth_legendre_exact=smooth_leg,
        two_torsion_x=x0,
    )


def build_all_curves() -> Dict[str, Dict[int, CurveInstance]]:
    p12, n12 = discover_prime_k1_b12()
    prime_specs = [
        (6, 43, 0, 7, 31),
        (7, 97, 0, 7, 79),
        (8, 211, 0, 7, 199),
        (9, 433, 0, 7, 397),
        (10, 907, 0, 7, 967),
        (11, 1669, 0, 7, 1663),
        (12, p12, 0, 7, n12),
    ]
    # Matched-p NIST r1-shaped prime-order curves: y^2 = x^3 - 3x + c (mod p), non-Koblitz (j != 0)
    r1_specs = [
        (6, 43, -3, 10, 37),
        (7, 97, -3, 6, 107),
        (8, 211, -3, 5, 197),
        (9, 433, -3, 12, 409),
        (10, 907, -3, 5, 883),
    ]
    anom_specs = [
        (6, 61, 0, 7, 61),
        (7, 127, 0, 7, 127),
        (8, 251, 1, 48, 251),
        (9, 397, 0, 7, 397),
        (10, 547, 0, 7, 547),
    ]
    smooth_specs = [
        (6, 47, 0, 7, 48),
        (7, 107, 0, 7, 108),
        (8, 191, 0, 7, 192),
        (9, 383, 0, 7, 384),
        (10, 863, 0, 7, 864),
    ]
    curves: Dict[str, Dict[int, CurveInstance]] = {"prime": {}, "r1": {}, "anom": {}, "smooth": {}}
    for b, p, a, bc, n_exp in prime_specs:
        curves["prime"][b] = build_curve(f"secp{b}k1", "prime", b, p, a, bc, n_exp)
    for b, p, a, bc, n_exp in r1_specs:
        curves["r1"][b] = build_curve(f"secp{b}r1", "r1", b, p, a, bc, n_exp)
    for b, p, a, bc, n_exp in anom_specs:
        curves["anom"][b] = build_curve(f"anom{b}", "anom", b, p, a, bc, n_exp)
    for b, p, a, bc, n_exp in smooth_specs:
        curves["smooth"][b] = build_curve(f"smooth{b}", "smooth", b, p, a, bc, n_exp)
    return curves


def int_to_bits(val: int, width: int) -> List[int]:
    return [(val >> i) & 1 for i in range(width)]


def affine_params(p: int, mode: str) -> Tuple[int, int]:
    """Deterministic single-clock affine parameters matching eraser-results.md."""
    c = int(round(0.314159265 * p)) % p
    if c == 0:
        c = 1
    if mode == "shift":
        return (1, c)
    a = int(round(0.6180339887 * p)) | 1
    while math.gcd(a, p) != 1 or a <= 1 or a >= p - 1:
        a = (a + 2) % p
        if a == 0:
            a = 3
    return (a, c)


def make_task1_dataset(
    family: str,
    b: int,
    curves: Dict[str, Dict[int, CurveInstance]],
    seed: int = 1337,
) -> Dict[str, Any]:
    if family in ("prime", "r1", "anom", "smooth"):
        c = curves[family][b]
        X_01: List[List[int]] = []
        y: List[int] = []
        x_groups: List[int] = []
        for k in range(1, c.n):
            px, py = c.pts_by_k[k]  # type: ignore
            X_01.append(int_to_bits(px, b) + [py & 1])
            y.append(k & 1)
            x_groups.append(px)
        return {
            "X_01": X_01,
            "y": y,
            "x_groups": x_groups,
            "has_twins": True,
            "N": len(y),
            "d": b + 1,
            "p": c.p,
            "n": c.n,
        }

    p_ref = curves["prime"][b].p
    c_ref = curves["prime"][b]

    if family in ("aff_shift", "aff_full"):
        mode = "shift" if family == "aff_shift" else "full"
        a_aff, c_aff = affine_params(p_ref, mode)
        X_01 = []
        y = []
        x_groups = []
        for k in range(1, p_ref):
            val = (a_aff * k + c_aff) % p_ref
            X_01.append(int_to_bits(val, b))
            y.append(k & 1)
            x_groups.append(val)
        return {
            "X_01": X_01,
            "y": y,
            "x_groups": x_groups,
            "has_twins": False,
            "N": len(y),
            "d": b,
            "p": p_ref,
            "n": p_ref,
            "aff_a": a_aff,
            "aff_c": c_aff,
        }

    if family == "rand_perm":
        rng = random.Random(seed + 1009 * b)
        perm = list(range(1, c_ref.n))
        rng.shuffle(perm)
        X_01 = []
        y = []
        x_groups = []
        for idx, k_real in enumerate(range(1, c_ref.n)):
            px, py = c_ref.pts_by_k[k_real]  # type: ignore
            X_01.append(int_to_bits(px, b) + [py & 1])
            y.append(perm[idx] & 1)
            x_groups.append(idx)
        return {
            "X_01": X_01,
            "y": y,
            "x_groups": x_groups,
            "has_twins": False,
            "N": len(y),
            "d": b + 1,
            "p": c_ref.p,
            "n": c_ref.n,
        }

    if family == "rand_sym":
        rng = random.Random(seed + 2027 * b)
        uniq_xs = sorted({c_ref.pts_by_k[k][0] for k in range(1, c_ref.n)})  # type: ignore
        half = len(uniq_xs)
        g_bits = [0] * (half // 2) + [1] * (half - half // 2)
        rng.shuffle(g_bits)
        g_map = dict(zip(uniq_xs, g_bits))
        X_01 = []
        y = []
        x_groups = []
        for k_real in range(1, c_ref.n):
            px, py = c_ref.pts_by_k[k_real]  # type: ignore
            X_01.append(int_to_bits(px, b) + [py & 1])
            y.append(g_map[px] ^ (py & 1))
            x_groups.append(px)
        return {
            "X_01": X_01,
            "y": y,
            "x_groups": x_groups,
            "has_twins": True,
            "N": len(y),
            "d": b + 1,
            "p": c_ref.p,
            "n": c_ref.n,
        }

    raise ValueError(f"Unknown family: {family}")


def make_task2_dataset(b: int, curves: Dict[str, Dict[int, CurveInstance]]) -> Dict[str, Any]:
    c = curves["prime"][b]
    valid_xs = {c.pts_by_k[k][0] for k in range(1, c.n)}  # type: ignore
    X_01 = [int_to_bits(x, b) for x in range(c.p)]
    y = [1 if x in valid_xs else 0 for x in range(c.p)]
    return {
        "X_01": X_01,
        "y": y,
        "x_groups": list(range(c.p)),
        "has_twins": False,
        "N": c.p,
        "d": b,
        "p": c.p,
        "n": c.n,
        "pos_frac": sum(y) / len(y),
    }


def make_split_indices(
    N: int,
    x_groups: List[int],
    split_mode: str,
    train_frac: float = 0.8,
    seed: int = 42,
) -> Tuple[List[int], List[int]]:
    rng = random.Random(seed)
    if split_mode == "point_random":
        idxs = list(range(N))
        rng.shuffle(idxs)
        cut = int(round(train_frac * N))
        return sorted(idxs[:cut]), sorted(idxs[cut:])
    elif split_mode == "x_disjoint":
        groups: Dict[int, List[int]] = {}
        for i, g in enumerate(x_groups):
            groups.setdefault(g, []).append(i)
        gkeys = sorted(groups.keys())
        rng.shuffle(gkeys)
        cut = int(round(train_frac * len(gkeys)))
        train_idx: List[int] = []
        test_idx: List[int] = []
        for g in gkeys[:cut]:
            train_idx.extend(groups[g])
        for g in gkeys[cut:]:
            test_idx.extend(groups[g])
        return sorted(train_idx), sorted(test_idx)
    else:
        raise ValueError(f"Unknown split_mode: {split_mode}")


def gf2_rank_bits(matrix_01: List[List[int]]) -> int:
    if not matrix_01:
        return 0
    W = len(matrix_01[0])
    basis: Dict[int, int] = {}
    for row in matrix_01:
        mask = 0
        for j, bit in enumerate(row):
            if bit:
                mask |= (1 << j)
        while mask:
            msb = mask.bit_length() - 1
            if msb in basis:
                mask ^= basis[msb]
            else:
                basis[msb] = mask
                break
        if len(basis) == W:
            return W
    return len(basis)


# =============================================================================
# 16-Gate B_2 Exact Multilinear Specification (Petersen et al. 2022)
# =============================================================================

GATE_NAMES = [
    "FALSE", "AND", "A_AND_NOT_B", "A",
    "NOT_A_AND_B", "B", "XOR", "OR",
    "NOR", "XNOR", "NOT_B", "A_OR_NOT_B",
    "NOT_A", "NOT_A_OR_B", "NAND", "TRUE",
]

GATE_POLY_COEFFS = [
    [0.0,  0.0,  0.0,  0.0],  # 0  FALSE
    [0.0,  0.0,  0.0,  1.0],  # 1  AND
    [0.0,  1.0,  0.0, -1.0],  # 2  A_AND_NOT_B
    [0.0,  1.0,  0.0,  0.0],  # 3  A
    [0.0,  0.0,  1.0, -1.0],  # 4  NOT_A_AND_B
    [0.0,  0.0,  1.0,  0.0],  # 5  B
    [0.0,  1.0,  1.0, -2.0],  # 6  XOR
    [0.0,  1.0,  1.0, -1.0],  # 7  OR
    [1.0, -1.0, -1.0,  1.0],  # 8  NOR
    [1.0, -1.0, -1.0,  2.0],  # 9  XNOR
    [1.0,  0.0, -1.0,  0.0],  # 10 NOT_B
    [1.0,  0.0, -1.0,  1.0],  # 11 A_OR_NOT_B
    [1.0, -1.0,  0.0,  0.0],  # 12 NOT_A
    [1.0, -1.0,  0.0,  1.0],  # 13 NOT_A_OR_B
    [1.0,  0.0,  0.0, -1.0],  # 14 NAND
    [1.0,  0.0,  0.0,  0.0],  # 15 TRUE
]

GATE_CATEGORY = {
    0: "const", 1: "nonlinear", 2: "nonlinear", 3: "wire",
    4: "nonlinear", 5: "wire", 6: "linear_xor", 7: "nonlinear",
    8: "nonlinear", 9: "linear_xor", 10: "wire", 11: "nonlinear",
    12: "wire", 13: "nonlinear", 14: "nonlinear", 15: "const",
}


def verify_b2_gate_table() -> None:
    seen = set()
    for gid, (c0, ca, cb, cab) in enumerate(GATE_POLY_COEFFS):
        tt = tuple(int(round(c0 + ca * a + cb * b + cab * a * b)) for a in (0, 1) for b in (0, 1))
        assert all(v in (0, 1) for v in tt), f"Bad truth table for gate {gid}: {tt}"
        seen.add(tt)
    assert len(seen) == 16


def print_curve_verification(curves: Dict[str, Dict[int, CurveInstance]]) -> Dict[str, Any]:
    summary: Dict[str, Any] = {"prime": {}, "r1": {}, "anom": {}, "smooth": {}}
    print("=" * 78, flush=True)
    print("PHASE 0 — VERIFIED ELLIPTIC CURVE & CONTROL LADDER", flush=True)
    print("=" * 78, flush=True)
    for fam in ("prime", "r1", "anom", "smooth"):
        for b, c in sorted(curves[fam].items()):
            glv_s = f"GLV={c.glv}" if c.glv else ""
            leg_s = f"2-descent Legendre==LSB: {c.smooth_legendre_exact} (x0={c.two_torsion_x})" if c.smooth_legendre_exact is not None else ""
            print(
                f"  [{fam:6s} b={b:2d}] p={c.p:4d} n={c.n:4d} "
                f"y^2=x^3+{c.a}x+{c.b_coef} G={c.G} {glv_s} {leg_s}",
                flush=True,
            )
            summary[fam][str(b)] = {
                "name": c.name, "p": c.p, "n": c.n, "a": c.a, "b_coef": c.b_coef,
                "G": list(c.G), "glv": list(c.glv) if c.glv else None,
                "smooth_legendre_exact": c.smooth_legendre_exact,
                "two_torsion_x": c.two_torsion_x,
            }
    return summary


# =============================================================================
# PyTorch GPU Experiments
# =============================================================================

def run_gpu_experiments(
    curves: Dict[str, Dict[int, CurveInstance]],
    output_path: str,
    resume_path: Optional[str] = None,
    fast_mode: bool = False,
) -> None:
    import torch
    import torch.nn.functional as F

    t_start = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"
    use_fused = torch.cuda.is_available()
    torch.manual_seed(2026)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(2026)
        torch.backends.cuda.matmul.allow_tf32 = False

    print(f"\n[GPU] Device: {device} | Name: {gpu_name} | PyTorch: {torch.__version__}", flush=True)
    curve_summary = print_curve_verification(curves)

    if resume_path and os.path.exists(resume_path):
        print(f"[RESUME] Loading existing checkpoint from {resume_path}", flush=True)
        with open(resume_path) as f:
            results = json.load(f)
        prior_elapsed = float(results.get("meta", {}).get("elapsed_sec", 0.0))
        results["curves"] = curve_summary
        for key in (
            "model1_tc0_memorization", "model1_tc0_generalization",
            "model1_task2_membership", "model2_difflogic",
            "model2_difflogic_twin_check", "model2_task2_membership",
            "model3_equivariance",
        ):
            results.setdefault(key, {})
    else:
        prior_elapsed = 0.0
        results = {
            "meta": {
                "device": str(device),
                "gpu_name": gpu_name,
                "torch_version": torch.__version__,
                "fast_mode": fast_mode,
                "timestamp_start": time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()),
            },
            "curves": curve_summary,
            "model1_tc0_memorization": {},
            "model1_tc0_generalization": {},
            "model1_task2_membership": {},
            "model2_difflogic": {},
            "model2_difflogic_twin_check": {},
            "model2_task2_membership": {},
            "model3_equivariance": {},
        }

    def save_checkpoint() -> None:
        results["meta"]["elapsed_sec_this_run"] = round(time.time() - t_start, 2)
        results["meta"]["elapsed_sec"] = round(prior_elapsed + (time.time() - t_start), 2)
        with open(output_path, "w") as f:
            json.dump(results, f, indent=2)

    # -------------------------------------------------------------------------
    # Helper: Model 1 — Batched Depth-2 Soft-LTF -> Exact Discrete THR o THR
    # -------------------------------------------------------------------------
    def train_depth2_tc0_batched(
        X_train_pm1: torch.Tensor,
        y_train: torch.Tensor,
        X_eval_pm1: Optional[torch.Tensor],
        y_eval: Optional[torch.Tensor],
        width: int,
        n_seeds: int = 4,
        steps: int = 1400,
        lr: float = 0.05,
        seed_offset: int = 0,
    ) -> Dict[str, Any]:
        d = X_train_pm1.shape[1]
        gen = torch.Generator(device=device)
        gen.manual_seed(10000 + seed_offset + width * 31)

        W1 = torch.randn((n_seeds, width, d), generator=gen, device=device) * (1.0 / math.sqrt(d))
        theta1 = torch.randn((n_seeds, width, 1), generator=gen, device=device) * 0.25
        W2 = torch.randn((n_seeds, 1, width), generator=gen, device=device) * (1.0 / math.sqrt(width))
        b2 = torch.zeros((n_seeds, 1, 1), device=device)
        for t in (W1, theta1, W2, b2):
            t.requires_grad_(True)

        opt = torch.optim.Adam([W1, theta1, W2, b2], lr=lr, fused=use_fused)
        pg0 = opt.param_groups[0]
        ste_start = int(steps * 0.75)
        X_tr_T = X_train_pm1.T
        y_tr_exp = y_train.unsqueeze(0).expand(n_seeds, -1)

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.06 + 0.94 * cos_f)

            W1_hat = F.normalize(W1, dim=-1, eps=1e-8)
            pre = torch.matmul(W1_hat, X_tr_T) - theta1
            if step < ste_start:
                beta = 1.0 * (25.0 ** (step / max(1, ste_start - 1)))
                h = torch.tanh(beta * pre)
            else:
                h_soft = torch.tanh(25.0 * pre)
                h_hard = torch.where(pre >= 0.0, 1.0, -1.0)
                h = h_hard + (h_soft - h_soft.detach())

            logits = torch.matmul(W2, h).squeeze(1) - b2.squeeze(-1)
            loss = F.binary_cross_entropy_with_logits(logits, y_tr_exp, reduction="mean")
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        with torch.no_grad():
            W1_hat = F.normalize(W1, dim=-1, eps=1e-8)

            def eval_split(X_pm1: torch.Tensor, y_true: torch.Tensor) -> Tuple[List[float], List[float]]:
                pre = torch.matmul(W1_hat, X_pm1.T) - theta1
                h_hard = torch.where(pre >= 0.0, 1.0, -1.0)
                h_soft = torch.tanh(25.0 * pre)
                pred_hard = (torch.matmul(W2, h_hard).squeeze(1) - b2.squeeze(-1) >= 0.0).float()
                pred_soft = (torch.matmul(W2, h_soft).squeeze(1) - b2.squeeze(-1) >= 0.0).float()
                acc_hard = (pred_hard == y_true.unsqueeze(0)).float().mean(dim=-1).tolist()
                acc_soft = (pred_soft == y_true.unsqueeze(0)).float().mean(dim=-1).tolist()
                return acc_hard, acc_soft

            tr_hard, tr_soft = eval_split(X_train_pm1, y_train)
            out: Dict[str, Any] = {
                "width": width,
                "train_hard_best": max(tr_hard),
                "train_hard_mean": sum(tr_hard) / len(tr_hard),
                "train_soft_best": max(tr_soft),
                "train_hard_seeds": [round(v, 5) for v in tr_hard],
            }
            if X_eval_pm1 is not None and y_eval is not None:
                te_hard, te_soft = eval_split(X_eval_pm1, y_eval)
                mean_te = sum(te_hard) / len(te_hard)
                std_te = math.sqrt(sum((v - mean_te) ** 2 for v in te_hard) / len(te_hard))
                out.update({
                    "test_hard_best": max(te_hard),
                    "test_hard_mean": mean_te,
                    "test_hard_std": std_te,
                    "test_soft_mean": sum(te_soft) / len(te_soft),
                    "test_hard_seeds": [round(v, 5) for v in te_hard],
                })
            return out

    # -------------------------------------------------------------------------
    # PHASE 1A / 1C / 1B (Resumable — skips already completed entries!)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("PHASE 1 — MODEL 1 (DEPTH-2 TC^0) MEMORIZATION & GENERALIZATION", flush=True)
    print("=" * 78, flush=True)

    mem_steps_base = 1000 if fast_mode else 1400
    mem_seeds = 3 if fast_mode else 4

    def run_mem_ladder(label: str, ds: Dict[str, Any], max_w: int, steps: int) -> Dict[str, Any]:
        X_pm1 = torch.tensor(ds["X_01"], dtype=torch.float32, device=device) * 2.0 - 1.0
        y_t = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        core_widths = [w for w in [2, 4, 8, 16, 32, 64, 128, 256, 512] if w <= max_w]
        by_w: Dict[int, Dict[str, Any]] = {}
        hit_100 = False
        for w in core_widths:
            res = train_depth2_tc0_batched(X_pm1, y_t, None, None, width=w, n_seeds=mem_seeds, steps=steps, seed_offset=det_hash(label) % 997)
            by_w[w] = res
            if res["train_hard_best"] >= 0.99999 and res["train_hard_mean"] >= 0.995:
                if hit_100 or w >= 8:
                    break
                hit_100 = True

        sorted_ws = sorted(by_w.keys())
        for idx in range(len(sorted_ws) - 1):
            w_lo, w_hi = sorted_ws[idx], sorted_ws[idx + 1]
            if by_w[w_lo]["train_hard_best"] < 0.99 and by_w[w_hi]["train_hard_best"] >= 0.99:
                w_mid = (w_lo + w_hi) // 2
                if w_mid not in by_w and w_mid > w_lo:
                    by_w[w_mid] = train_depth2_tc0_batched(
                        X_pm1, y_t, None, None, width=w_mid, n_seeds=mem_seeds, steps=steps, seed_offset=det_hash(label) % 997
                    )
                break

        ws_final = sorted(by_w.keys())
        w_100 = next((w for w in ws_final if by_w[w]["train_hard_best"] >= 0.99999), None)
        w_99 = next((w for w in ws_final if by_w[w]["train_hard_best"] >= 0.99), None)
        w_95 = next((w for w in ws_final if by_w[w]["train_hard_best"] >= 0.95), None)
        max_acc = max(by_w[w]["train_hard_best"] for w in ws_final)
        print(
            f"  [TC0-Mem {label:16s}] N={ds['N']:4d} d={ds['d']:2d} | "
            f"W_95={str(w_95):>4s} W_99={str(w_99):>4s} W_100={str(w_100):>4s} | "
            f"max_hard={max_acc:.4f} | dt={time.time()-t_start:.1f}s",
            flush=True,
        )
        return {
            "N": ds["N"], "d": ds["d"], "p": ds["p"], "n": ds["n"],
            "W_mem_95": w_95, "W_mem_99": w_99, "W_mem_100": w_100,
            "max_hard_acc": max_acc, "by_width": {str(w): by_w[w] for w in ws_final},
        }

    families_t1 = ["prime", "r1", "anom", "smooth", "aff_shift", "aff_full", "rand_perm", "rand_sym"]
    for fam in families_t1:
        results["model1_tc0_memorization"].setdefault(fam, {})
        bs = [6, 7, 8, 9, 10, 11, 12] if fam == "prime" else [6, 7, 8, 9, 10]
        changed = False
        for b in bs:
            if str(b) in results["model1_tc0_memorization"][fam]:
                continue
            ds = make_task1_dataset(fam, b, curves)
            max_w = 512 if b >= 11 else 256
            steps = mem_steps_base + (400 if b >= 11 else 0)
            results["model1_tc0_memorization"][fam][str(b)] = run_mem_ladder(f"{fam}_b{b}", ds, max_w, steps)
            changed = True
        if changed:
            save_checkpoint()

    for b in [7, 8, 9, 10, 11, 12]:
        if str(b) in results["model1_task2_membership"]:
            continue
        ds = make_task2_dataset(b, curves)
        max_w = 512 if b >= 11 else 256
        steps = mem_steps_base + (400 if b >= 11 else 0)
        mem_res = run_mem_ladder(f"validX_b{b}", ds, max_w, steps)
        tr_idx, te_idx = make_split_indices(ds["N"], ds["x_groups"], "point_random", 0.8, seed=100 + b)
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device) * 2.0 - 1.0
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        gen_by_w = {}
        for w in [8, 32, 128, 256]:
            gen_by_w[str(w)] = train_depth2_tc0_batched(
                X_all[tr_idx], y_all[tr_idx], X_all[te_idx], y_all[te_idx],
                width=w, n_seeds=mem_seeds, steps=mem_steps_base, seed_offset=500 + b,
            )
        best_te = max(v["test_hard_mean"] for v in gen_by_w.values())
        results["model1_task2_membership"][str(b)] = {
            "memorization": mem_res, "generalization": gen_by_w, "best_test_hard_mean": best_te,
        }
        save_checkpoint()

    gen_widths = [4, 16, 64, 256] if fast_mode else [4, 8, 16, 32, 64, 128, 256]
    gen_steps = 900 if fast_mode else 1200
    for fam in families_t1:
        results["model1_tc0_generalization"].setdefault(fam, {})
        bs = [6, 7, 8, 9, 10, 11] if fam == "prime" else [6, 7, 8, 9, 10]
        changed = False
        for b in bs:
            if str(b) in results["model1_tc0_generalization"][fam]:
                continue
            ds = make_task1_dataset(fam, b, curves)
            X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device) * 2.0 - 1.0
            y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
            split_modes = ["x_disjoint", "point_random"] if ds["has_twins"] else ["point_random"]
            fam_b_out: Dict[str, Any] = {}
            for sm in split_modes:
                tr_idx, te_idx = make_split_indices(ds["N"], ds["x_groups"], sm, 0.8, seed=200 + b)
                by_w = {}
                for w in gen_widths:
                    by_w[str(w)] = train_depth2_tc0_batched(
                        X_all[tr_idx], y_all[tr_idx], X_all[te_idx], y_all[te_idx],
                        width=w, n_seeds=mem_seeds, steps=gen_steps, seed_offset=700 + b,
                    )
                best_w = max(by_w.keys(), key=lambda wk: by_w[wk]["test_hard_mean"])
                fam_b_out[sm] = {
                    "n_train": len(tr_idx), "n_test": len(te_idx), "best_width": int(best_w),
                    "best_test_hard_mean": by_w[best_w]["test_hard_mean"],
                    "best_test_hard_std": by_w[best_w]["test_hard_std"],
                    "best_test_hard_best": by_w[best_w]["test_hard_best"],
                    "w256_train_hard_mean": by_w["256"]["train_hard_mean"],
                    "w256_test_hard_mean": by_w["256"]["test_hard_mean"],
                    "by_width": by_w,
                }
                print(
                    f"  [TC0-Gen {fam:9s} b={b:2d} {sm:12s}] "
                    f"best_test={by_w[best_w]['test_hard_mean']:.4f}±{by_w[best_w]['test_hard_std']:.3f} (W={best_w}) | "
                    f"W256 tr={by_w['256']['train_hard_mean']:.3f} te={by_w['256']['test_hard_mean']:.4f}",
                    flush=True,
                )
            results["model1_tc0_generalization"][fam][str(b)] = fam_b_out
            changed = True
        if changed:
            save_checkpoint()

    # -------------------------------------------------------------------------
    # PHASE 2: Model 2 — Block-Diagonal Multi-Width DiffLogicNet (4x GPU Speedup!)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("PHASE 2 — MODEL 2: DIFFERENTIABLE 16-GATE B_2 NETWORK (DiffLogicNet)", flush=True)
    print("=" * 78, flush=True)

    C_GATE = torch.tensor(GATE_POLY_COEFFS, dtype=torch.float32, device=device)  # (16, 4)

    def make_single_wiring_lists(d_in: int, width: int, depth: int, seed: int) -> List[Tuple[List[int], List[int]]]:
        rng = random.Random(seed)
        wiring: List[Tuple[List[int], List[int]]] = []
        for ell in range(depth):
            prev_w = d_in if ell == 0 else width
            if ell == 0:
                all_pairs = [(i, j) for i in range(prev_w) for j in range(i + 1, prev_w)]
                rng.shuffle(all_pairs)
                idx_a, idx_b = [], []
                for g in range(width):
                    a_i, b_i = all_pairs[g % len(all_pairs)]
                    if (g // len(all_pairs)) % 2 == 1:
                        a_i, b_i = b_i, a_i
                    idx_a.append(a_i)
                    idx_b.append(b_i)
            else:
                perm1 = list(range(prev_w))
                perm2 = list(range(prev_w))
                rng.shuffle(perm1)
                rng.shuffle(perm2)
                for i in range(prev_w):
                    if perm1[i] == perm2[i]:
                        j = (i + 1) % prev_w
                        perm2[i], perm2[j] = perm2[j], perm2[i]
                idx_a, idx_b = perm1, perm2
            wiring.append((idx_a, idx_b))
        return wiring

    def train_and_xray_difflogic_multiwidth(
        X_train_01: torch.Tensor,
        y_train: torch.Tensor,
        X_test_01: torch.Tensor,
        y_test: torch.Tensor,
        X_all_01: torch.Tensor,
        y_all: torch.Tensor,
        depth: int,
        widths: List[int],
        n_seeds: int = 3,
        steps: int = 750,
        lr: float = 0.05,
        seed_offset: int = 0,
        full_xray_min_w: int = 64,
    ) -> Dict[int, Dict[str, Any]]:
        """
        Block-diagonal multi-width DiffLogicNet: trains all widths in `widths`
        simultaneously in ONE fused tensor with ZERO cross-width connections.
        Mathematically identical to running each width separately, ~4x faster on GPU!
        """
        d_in = X_train_01.shape[1]
        W_tot = sum(widths)
        offsets: List[Tuple[int, int, int]] = []  # (w, start, end)
        cur = 0
        for w in widths:
            offsets.append((w, cur, cur + w))
            cur += w

        # Build strict block-diagonal wiring across all widths
        wiring_t: List[Tuple[torch.Tensor, torch.Tensor]] = []
        sub_wirings = [
            make_single_wiring_lists(d_in, w, depth, seed=30000 + seed_offset + depth * 17 + w)
            for w in widths
        ]
        for ell in range(depth):
            comb_a: List[int] = []
            comb_b: List[int] = []
            for k_idx, (w, off, _) in enumerate(offsets):
                ia, ib = sub_wirings[k_idx][ell]
                if ell == 0:
                    comb_a.extend(ia)
                    comb_b.extend(ib)
                else:
                    comb_a.extend(x + off for x in ia)
                    comb_b.extend(x + off for x in ib)
            wiring_t.append((
                torch.tensor(comb_a, dtype=torch.long, device=device),
                torch.tensor(comb_b, dtype=torch.long, device=device),
            ))

        # Per-block unbiased N(0, 0.5) init matching exact per-width seed
        logit_blocks = []
        for w, _, _ in offsets:
            gen = torch.Generator(device=device)
            gen.manual_seed(40000 + seed_offset + depth * 131 + w)
            logit_blocks.append(torch.randn((depth, n_seeds, w, 16), generator=gen, device=device) * 0.5)
        gate_logits = torch.cat(logit_blocks, dim=2).detach().requires_grad_(True)  # (D, S, W_tot, 16)

        opt = torch.optim.Adam([gate_logits], lr=lr, fused=use_fused)
        pg0 = opt.param_groups[0]
        y_tr_exp = y_train.unsqueeze(0).expand(n_seeds, -1)
        X_tr_exp = X_train_01.unsqueeze(0).expand(n_seeds, -1, -1)
        ste_start = int(steps * 0.85)
        tau_outs = [max(1.0, math.sqrt(w / 4.0)) for w in widths]

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.1 + 0.9 * cos_f)
            frac = step / max(1, ste_start - 1)
            tau = 1.0 * (0.15 ** min(1.0, frac))

            all_probs = F.softmax(gate_logits / tau, dim=-1)
            if step >= ste_start:
                hard_oh = F.one_hot(gate_logits.argmax(dim=-1), num_classes=16).float()
                all_probs = hard_oh + (all_probs - all_probs.detach())
            all_coef = torch.matmul(all_probs, C_GATE)  # (D, S, W_tot, 4)

            h = X_tr_exp
            for ell in range(depth):
                ia, ib = wiring_t[ell]
                a = h[:, :, ia]
                b = h[:, :, ib]
                coef = all_coef[ell]
                c0 = coef[:, :, 0].unsqueeze(1)
                ca = coef[:, :, 1].unsqueeze(1)
                cb = coef[:, :, 2].unsqueeze(1)
                cab = coef[:, :, 3].unsqueeze(1)
                h = c0 + ca * a + cb * b + cab * (a * b)

            # Sum independent block losses (zero gradient coupling between blocks!)
            loss = torch.tensor(0.0, device=device)
            for k_idx, (w, off, end) in enumerate(offsets):
                hw = w // 2
                s0 = h[:, :, off : off + hw].sum(dim=-1)
                s1 = h[:, :, off + hw : end].sum(dim=-1)
                out_logit = (s1 - s0) / tau_outs[k_idx]
                loss = loss + F.binary_cross_entropy_with_logits(out_logit, y_tr_exp, reduction="mean")

            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        # Exact Discrete Hard-Argmax Evaluation & X-Ray per width block
        out_by_w: Dict[int, Dict[str, Any]] = {}
        with torch.no_grad():
            def hard_forward_layers(X_01: torch.Tensor) -> List[torch.Tensor]:
                h = X_01.unsqueeze(0).expand(n_seeds, -1, -1).float()
                layers = [h]
                for ell in range(depth):
                    ia, ib = wiring_t[ell]
                    a = h[:, :, ia]
                    b = h[:, :, ib]
                    gids = gate_logits[ell].argmax(dim=-1)
                    coef = C_GATE[gids]
                    c0 = coef[:, :, 0].unsqueeze(1)
                    ca = coef[:, :, 1].unsqueeze(1)
                    cb = coef[:, :, 2].unsqueeze(1)
                    cab = coef[:, :, 3].unsqueeze(1)
                    h = (c0 + ca * a + cb * b + cab * (a * b)).round()
                    layers.append(h)
                return layers

            tr_layers = hard_forward_layers(X_train_01)
            te_layers = hard_forward_layers(X_test_01)
            all_layers = hard_forward_layers(X_all_01)

            y_tr_3 = y_train.view(1, -1, 1)
            y_te_3 = y_test.view(1, -1, 1)

            for w, off, end in offsets:
                hw = w // 2
                h_tr_last = tr_layers[-1][:, :, off:end]
                h_te_last = te_layers[-1][:, :, off:end]

                tr_pred = (h_tr_last[:, :, hw:].sum(dim=-1) >= h_tr_last[:, :, :hw].sum(dim=-1)).float()
                te_pred = (h_te_last[:, :, hw:].sum(dim=-1) >= h_te_last[:, :, :hw].sum(dim=-1)).float()
                tr_accs = (tr_pred == y_train.unsqueeze(0)).float().mean(dim=-1).tolist()
                te_accs = (te_pred == y_test.unsqueeze(0)).float().mean(dim=-1).tolist()
                best_s = max(range(n_seeds), key=lambda s: tr_accs[s])

                tr_match = (h_tr_last == y_tr_3).float().mean(dim=1)
                te_match = (h_te_last == y_te_3).float().mean(dim=1)
                tr_sg_acc = torch.maximum(tr_match, 1.0 - tr_match).max(dim=-1).values.tolist()
                te_sg_acc = torch.maximum(te_match, 1.0 - te_match).max(dim=-1).values.tolist()

                cat_counts = {"linear_xor": 0, "nonlinear": 0, "wire": 0, "const": 0}
                gate_hist = [0] * 16
                per_layer_census: List[Dict[str, float]] = []
                for ell in range(depth):
                    gids_cpu = gate_logits[ell, :, off:end, :].argmax(dim=-1).cpu().tolist()
                    lc = {"linear_xor": 0, "nonlinear": 0, "wire": 0, "const": 0}
                    total_l = 0
                    for row in gids_cpu:
                        for gid in row:
                            cat = GATE_CATEGORY[gid]
                            cat_counts[cat] += 1
                            lc[cat] += 1
                            gate_hist[gid] += 1
                            total_l += 1
                    per_layer_census.append({k: round(v / total_l, 4) for k, v in lc.items()})

                total_gates = sum(cat_counts.values())
                census = {k: round(v / total_gates, 4) for k, v in cat_counts.items()}

                res_dict: Dict[str, Any] = {
                    "depth": depth, "width": w,
                    "train_hard_mean": round(sum(tr_accs) / n_seeds, 5),
                    "train_hard_best": round(max(tr_accs), 5),
                    "test_hard_mean": round(sum(te_accs) / n_seeds, 5),
                    "test_hard_best": round(max(te_accs), 5),
                    "best_single_gate_train_mean": round(sum(tr_sg_acc) / n_seeds, 5),
                    "best_single_gate_test_mean": round(sum(te_sg_acc) / n_seeds, 5),
                    "census": census,
                    "per_layer_census": per_layer_census,
                    "gate_hist": {GATE_NAMES[i]: gate_hist[i] for i in range(16)},
                }

                if w >= full_xray_min_w:
                    xray_layers: List[Dict[str, Any]] = []
                    for ell in range(depth + 1):
                        if ell == 0:
                            H_all = all_layers[0][best_s]
                            H_tr = tr_layers[0][best_s]
                            H_te = te_layers[0][best_s]
                        else:
                            H_all = all_layers[ell][best_s, :, off:end]
                            H_tr = tr_layers[ell][best_s, :, off:end]
                            H_te = te_layers[ell][best_s, :, off:end]
                        Hc = H_all - H_all.mean(dim=0, keepdim=True)
                        sv = torch.linalg.svdvals(Hc)
                        sv2 = sv * sv
                        sv2_sum = sv2.sum().item()
                        if sv2_sum > 1e-12:
                            p_sv = sv2 / sv2_sum
                            p_pos = p_sv[p_sv > 1e-12]
                            erank = math.exp(-(p_pos * torch.log(p_pos)).sum().item())
                            rank_r = int((sv > 1e-5 * sv[0]).sum().item())
                        else:
                            erank, rank_r = 0.0, 0
                        rank_f2 = gf2_rank_bits(H_all.to(torch.int64).cpu().tolist())
                        corr_tr = (2.0 * (H_tr == y_train.unsqueeze(1)).float().mean(dim=0) - 1.0).abs()
                        corr_te = (2.0 * (H_te == y_test.unsqueeze(1)).float().mean(dim=0) - 1.0).abs()
                        xray_layers.append({
                            "layer": ell,
                            "erank": round(erank, 3),
                            "rank_R": rank_r,
                            "rank_F2": rank_f2,
                            "max_corr_train": round(corr_tr.max().item(), 4),
                            "mean_corr_train": round(corr_tr.mean().item(), 4),
                            "max_corr_test": round(corr_te.max().item(), 4),
                            "mean_corr_test": round(corr_te.mean().item(), 4),
                        })
                    res_dict["xray_layers"] = xray_layers
                out_by_w[w] = res_dict
        return out_by_w

    dl_steps = 550 if fast_mode else 750
    dl_seeds = 2 if fast_mode else 3
    dl_families = ["prime", "r1", "anom", "smooth", "aff_shift", "aff_full", "rand_perm"]
    dl_depths = [2, 3, 4, 6, 8]
    dl_widths = [16, 32, 64, 128]

    for fam in dl_families:
        results["model2_difflogic"].setdefault(fam, {})
        for b in [6, 7, 8, 9, 10]:
            if str(b) in results["model2_difflogic"][fam]:
                continue
            ds = make_task1_dataset(fam, b, curves)
            sm = "x_disjoint" if ds["has_twins"] else "point_random"
            tr_idx, te_idx = make_split_indices(ds["N"], ds["x_groups"], sm, 0.8, seed=300 + b)
            X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
            y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
            grid: Dict[str, Any] = {}
            best_te_acc = 0.0
            best_tr_acc = 0.0
            best_cfg = ""
            for D in dl_depths:
                by_w = train_and_xray_difflogic_multiwidth(
                    X_all[tr_idx], y_all[tr_idx], X_all[te_idx], y_all[te_idx], X_all, y_all,
                    depth=D, widths=dl_widths, n_seeds=dl_seeds, steps=dl_steps,
                    seed_offset=det_hash(f"{fam}_{b}") % 997,
                    full_xray_min_w=32 if b == 8 else 64,
                )
                for W, out in by_w.items():
                    key = f"D{D}_W{W}"
                    grid[key] = out
                    if out["test_hard_mean"] > best_te_acc:
                        best_te_acc = out["test_hard_mean"]
                        best_cfg = key
                    if out["train_hard_mean"] > best_tr_acc:
                        best_tr_acc = out["train_hard_mean"]
            d6w128 = grid["D6_W128"]
            print(
                f"  [DiffLogic {fam:9s} b={b:2d} ({sm:12s})] "
                f"best_test={best_te_acc:.4f} ({best_cfg}) | max_tr={best_tr_acc:.4f} | "
                f"D6W128 xor={d6w128['census']['linear_xor']:.3f} nl={d6w128['census']['nonlinear']:.3f} "
                f"wire={d6w128['census']['wire']:.3f} | dt={time.time()-t_start:.1f}s",
                flush=True,
            )
            results["model2_difflogic"][fam][str(b)] = {
                "split_mode": sm,
                "best_test_hard_mean": round(best_te_acc, 5),
                "best_cfg": best_cfg,
                "max_train_hard_mean": round(best_tr_acc, 5),
                "grid": grid,
            }
            save_checkpoint()

    # Targeted point_random twin-transfer check on DiffLogicNet (b = 8, 9)
    for fam in ["prime", "r1", "anom", "smooth"]:
        results["model2_difflogic_twin_check"].setdefault(fam, {})
        for b in [8, 9]:
            if str(b) in results["model2_difflogic_twin_check"][fam]:
                continue
            ds = make_task1_dataset(fam, b, curves)
            tr_idx, te_idx = make_split_indices(ds["N"], ds["x_groups"], "point_random", 0.8, seed=300 + b)
            X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
            y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
            out = train_and_xray_difflogic_multiwidth(
                X_all[tr_idx], y_all[tr_idx], X_all[te_idx], y_all[te_idx], X_all, y_all,
                depth=6, widths=[128], n_seeds=dl_seeds, steps=dl_steps, seed_offset=888 + b, full_xray_min_w=128,
            )[128]
            results["model2_difflogic_twin_check"][fam][str(b)] = out
            print(
                f"  [DiffLogic Twin-Check {fam:6s} b={b}] point_random D6W128: "
                f"tr={out['train_hard_mean']:.4f} te={out['test_hard_mean']:.4f}",
                flush=True,
            )
        save_checkpoint()

    # Task 2 Curve Membership isValidSecpX(x) on DiffLogicNet (b = 7..10)
    for b in [7, 8, 9, 10]:
        if str(b) in results["model2_task2_membership"]:
            continue
        ds = make_task2_dataset(b, curves)
        tr_idx, te_idx = make_split_indices(ds["N"], ds["x_groups"], "point_random", 0.8, seed=400 + b)
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        sub: Dict[str, Any] = {}
        for D in [2, 4, 6, 8]:
            by_w = train_and_xray_difflogic_multiwidth(
                X_all[tr_idx], y_all[tr_idx], X_all[te_idx], y_all[te_idx], X_all, y_all,
                depth=D, widths=[32, 64, 128], n_seeds=dl_seeds, steps=dl_steps,
                seed_offset=999 + b, full_xray_min_w=128,
            )
            for W, out in by_w.items():
                sub[f"D{D}_W{W}"] = out
        results["model2_task2_membership"][str(b)] = sub
        print(
            f"  [DiffLogic ValidX b={b:2d}] D6W128 tr={sub['D6_W128']['train_hard_mean']:.4f} "
            f"te={sub['D6_W128']['test_hard_mean']:.4f} xor={sub['D6_W128']['census']['linear_xor']:.3f} | dt={time.time()-t_start:.1f}s",
            flush=True,
        )
        save_checkpoint()

    # -------------------------------------------------------------------------
    # PHASE 3: Model 3 — Batched-Seed Group-Equivariance Stress Test (3x GPU Speedup!)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("PHASE 3 — MODEL 3: GROUP-EQUIVARIANCE SELF-SUPERVISION STRESS TEST", flush=True)
    print("=" * 78, flush=True)

    def build_group_task(fam: str, b: int) -> Dict[str, Any]:
        if fam in ("prime", "r1", "anom", "smooth"):
            c = curves[fam][b]
            n = c.n
            M = n - 1
            X_01 = [int_to_bits(c.pts_by_k[k][0], b) + [c.pts_by_k[k][1] & 1] for k in range(1, n)]  # type: ignore
            d = b + 1
            glv_lam = c.glv[1] if c.glv else None
            glv_idx = [((glv_lam * k) % n) - 1 for k in range(1, n)] if glv_lam is not None else None
            glv2_idx = [((glv_lam * glv_lam * k) % n) - 1 for k in range(1, n)] if glv_lam is not None else None
        elif fam in ("aff_shift", "aff_full"):
            p = curves["prime"][b].p
            n = p
            M = n - 1
            a_aff, c_aff = affine_params(p, "shift" if fam == "aff_shift" else "full")
            X_01 = [int_to_bits((a_aff * k + c_aff) % p, b) for k in range(1, n)]
            d = b
            glv_lam, glv_idx, glv2_idx = None, None, None
        else:
            raise ValueError(fam)

        b_n = n.bit_length()
        ks = list(range(1, n))
        bits_k = [int_to_bits(k, b_n) for k in ks]
        k_vec = torch.arange(1, n, device=device, dtype=torch.long)
        sum_k = (k_vec.unsqueeze(1) + k_vec.unsqueeze(0)) % n
        dbl_k = (2 * k_vec) % n
        return {
            "fam": fam, "b": b, "n": n, "M": M, "d": d, "b_n": b_n,
            "X_pm1": torch.tensor(X_01, dtype=torch.float32, device=device) * 2.0 - 1.0,
            "ks": k_vec,
            "bits_k": torch.tensor(bits_k, dtype=torch.float32, device=device),
            "sum_k": sum_k, "dbl_k": dbl_k,
            "glv_lam": glv_lam,
            "glv_idx": torch.tensor(glv_idx, dtype=torch.long, device=device) if glv_idx is not None else None,
            "glv2_idx": torch.tensor(glv2_idx, dtype=torch.long, device=device) if glv2_idx is not None else None,
        }

    def cmul(z1: torch.Tensor, z2: torch.Tensor) -> torch.Tensor:
        c1, s1 = z1[..., 0], z1[..., 1]
        c2, s2 = z2[..., 0], z2[..., 1]
        return torch.stack([c1 * c2 - s1 * s2, c1 * s2 + s1 * c2], dim=-1)

    def run_equiv_batched(
        task: Dict[str, Any],
        arch: str,
        regime: str,
        n_harmonics: int = 1,
        n_seeds: int = 3,
        steps: int = 1800,
    ) -> Dict[str, Any]:
        """Runs ALL `n_seeds` in parallel on GPU with leading batch dim S."""
        M, n, d, b_n = task["M"], task["n"], task["d"], task["b_n"]
        X_pm1 = task["X_pm1"]  # (M, d)
        X_exp = X_pm1.unsqueeze(0).expand(n_seeds, -1, -1)  # (S, M, d)
        ks = task["ks"]
        bits_k = task["bits_k"]
        bits_exp = bits_k.unsqueeze(0).expand(n_seeds, -1, -1)

        harm_list = []
        for m in range(n_harmonics):
            ang_m = (2.0 * math.pi * ((1 << m) * ks.float()) / n)
            harm_list.append(torch.stack([torch.cos(ang_m), torch.sin(ang_m)], dim=-1))
        psi_true_H = torch.stack(harm_list, dim=1)  # (M, H, 2)
        psi_true_exp = psi_true_H.unsqueeze(0).expand(n_seeds, -1, -1, -1)

        rng = random.Random(555 + task["b"] * 17)
        rest = list(range(1, M))
        rng.shuffle(rest)
        n_lab = max(4, int(round(0.10 * M)))
        lab_idx_list = sorted([0] + rest[: n_lab - 1])
        unlab_idx_list = sorted(rest[n_lab - 1 :])
        lab_idx = torch.tensor(lab_idx_list, dtype=torch.long, device=device)
        unlab_idx = torch.tensor(unlab_idx_list, dtype=torch.long, device=device)

        sum_k, dbl_k = task["sum_k"], task["dbl_k"]
        eye_psi = torch.tensor([1.0, 0.0], dtype=torch.float32, device=device).view(1, 1, 1, 2)

        gen = torch.Generator(device=device)
        gen.manual_seed(7000 + task["b"] * 13 + det_hash(f"{task['fam']}_{arch}_{regime}_{n_harmonics}") % 997)

        # Parameter initialization batched over S seeds
        params: List[torch.Tensor] = []
        if arch == "mlp256":
            H = 256
            W1 = (torch.randn((n_seeds, d, H), generator=gen, device=device) / math.sqrt(d)).requires_grad_(True)
            B1 = torch.zeros((n_seeds, 1, H), device=device, requires_grad=True)
            W2 = (torch.randn((n_seeds, H, H), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            B2 = torch.zeros((n_seeds, 1, H), device=device, requires_grad=True)
            W3 = (torch.randn((n_seeds, H, H), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            B3 = torch.zeros((n_seeds, 1, H), device=device, requires_grad=True)
            Wa = (torch.randn((n_seeds, H, 2 * n_harmonics), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            Ba = torch.zeros((n_seeds, 1, 2 * n_harmonics), device=device, requires_grad=True)
            Wb = (torch.randn((n_seeds, H, b_n), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            Bb = torch.zeros((n_seeds, 1, b_n), device=device, requires_grad=True)
            params = [W1, B1, W2, B2, W3, B3, Wa, Ba, Wb, Bb]
        elif arch == "soft_tc0_256":
            H = 256
            W1 = (torch.randn((n_seeds, d, H), generator=gen, device=device) / math.sqrt(d)).requires_grad_(True)
            Th1 = (torch.randn((n_seeds, 1, H), generator=gen, device=device) * 0.25).requires_grad_(True)
            Wa = (torch.randn((n_seeds, H, 2 * n_harmonics), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            Ba = torch.zeros((n_seeds, 1, 2 * n_harmonics), device=device, requires_grad=True)
            Wb = (torch.randn((n_seeds, H, b_n), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
            Bb = torch.zeros((n_seeds, 1, b_n), device=device, requires_grad=True)
            params = [W1, Th1, Wa, Ba, Wb, Bb]
        elif arch == "direct_table":
            Ang = (torch.randn((n_seeds, M, n_harmonics), generator=gen, device=device) * 0.5).requires_grad_(True)
            Blog = torch.zeros((n_seeds, M, b_n), device=device, requires_grad=True)
            params = [Ang, Blog]
        else:
            raise ValueError(arch)

        def forward_batched(beta: float) -> Tuple[torch.Tensor, torch.Tensor]:
            if arch == "direct_table":
                psi = torch.stack([torch.cos(Ang), torch.sin(Ang)], dim=-1)  # (S, M, H, 2)
                return psi, Blog
            if arch == "mlp256":
                h = F.silu(torch.bmm(X_exp, W1) + B1)
                h = F.silu(torch.bmm(h, W2) + B2)
                h = F.silu(torch.bmm(h, W3) + B3)
            else:
                w_hat = F.normalize(W1, dim=1, eps=1e-8)
                h = torch.tanh(beta * (torch.bmm(X_exp, w_hat) - Th1))
            raw_ang = (torch.bmm(h, Wa) + Ba).view(n_seeds, M, n_harmonics, 2)
            psi = F.normalize(raw_ang, dim=-1, eps=1e-6)
            bit_logits = torch.bmm(h, Wb) + Bb
            return psi, bit_logits

        lr = 0.05 if arch == "direct_table" else 3e-3
        opt = torch.optim.Adam(params, lr=lr, fused=use_fused)
        pg0 = opt.param_groups[0]
        use_add = regime in ("sup_add", "sup_add_glv")
        use_glv = (regime == "sup_add_glv") and (task["glv_idx"] is not None)
        pair_batch = min(2048, M * M)
        n_uni = max(128, (pair_batch * 3) // 4)
        n_la = max(32, pair_batch // 8)
        n_ll = max(32, pair_batch - n_uni - n_la)

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.04 + 0.96 * cos_f)
            beta = 1.0 * (20.0 ** (step / max(1, steps - 1)))

            psi, bit_logits = forward_batched(beta)  # (S, M, H, 2), (S, M, b_n)
            loss_sup_ang = ((psi[:, lab_idx] - psi_true_exp[:, lab_idx]) ** 2).sum(dim=-1).mean()
            loss_sup_bits = F.binary_cross_entropy_with_logits(bit_logits[:, lab_idx], bits_exp[:, lab_idx])
            loss = 2.0 * loss_sup_ang + 1.0 * loss_sup_bits

            if use_add:
                pi_u = torch.randint(0, M, (n_uni,), device=device)
                pj_u = torch.randint(0, M, (n_uni,), device=device)
                pi_la = lab_idx[torch.randint(0, len(lab_idx_list), (n_la,), device=device)]
                pj_la = torch.randint(0, M, (n_la,), device=device)
                pi_ll = lab_idx[torch.randint(0, len(lab_idx_list), (n_ll,), device=device)]
                pj_ll = lab_idx[torch.randint(0, len(lab_idx_list), (n_ll,), device=device)]
                pi = torch.cat([pi_u, pi_la, pi_ll], dim=0)
                pj = torch.cat([pj_u, pj_la, pj_ll], dim=0)
                sk = sum_k[pi, pj]
                prod = cmul(psi[:, pi], psi[:, pj])  # (S, B, H, 2)
                target_sum = torch.where(
                    (sk == 0).view(1, -1, 1, 1),
                    eye_psi.expand(n_seeds, len(pi), n_harmonics, 2),
                    psi[:, (sk - 1).clamp(min=0)],
                )
                loss_add = ((target_sum - prod) ** 2).sum(dim=-1).mean()

                psi_sq = cmul(psi, psi)
                target_dbl = torch.where(
                    (dbl_k == 0).view(1, -1, 1, 1),
                    eye_psi.expand(n_seeds, M, n_harmonics, 2),
                    psi[:, (dbl_k - 1).clamp(min=0)],
                )
                loss_dbl = ((target_dbl - psi_sq) ** 2).sum(dim=-1).mean()

                loss_harm = torch.tensor(0.0, device=device)
                if n_harmonics > 1:
                    loss_harm = ((psi[:, :, 1:, :] - cmul(psi[:, :, :-1, :], psi[:, :, :-1, :])) ** 2).sum(dim=-1).mean()

                w_eq = 1.0 * min(1.0, (step + 1) / max(1, int(0.05 * steps)))
                loss = loss + w_eq * (loss_add + 0.5 * loss_dbl + 0.5 * loss_harm)

            if use_glv:
                g1, g2, lam = task["glv_idx"], task["glv2_idx"], task["glv_lam"]
                triple = cmul(cmul(psi, psi[:, g1]), psi[:, g2])
                loss_glv_cubic = ((triple - eye_psi) ** 2).sum(dim=-1).mean()
                phi0 = torch.atan2(psi[:, :, 0, 1], psi[:, :, 0, 0])
                psi_lam = torch.stack([torch.cos(lam * phi0), torch.sin(lam * phi0)], dim=-1)
                loss_glv_direct = ((psi[:, g1, 0, :] - psi_lam.detach()) ** 2).sum(dim=-1).mean()
                loss = loss + 0.75 * loss_glv_cubic + 0.25 * loss_glv_direct

            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 5.0)
            opt.step()

        # Evaluation & Fourier character spectrum diagnostics per seed
        r_vec = torch.arange(n, device=device, dtype=torch.float32)
        ang_mat = (2.0 * math.pi / n) * (r_vec.unsqueeze(1) * ks.float().unsqueeze(0))  # (n, M)
        dft_cos, dft_sin = torch.cos(ang_mat), torch.sin(ang_mat)

        seed_metrics: List[Dict[str, Any]] = []
        with torch.no_grad():
            psi_all, bl_all = forward_batched(20.0)
            ri = torch.randint(0, M, (8192,), device=device)
            rj = torch.randint(0, M, (8192,), device=device)
            rsk = sum_k[ri, rj]
            true_ang = (2.0 * math.pi * ks.float() / n) % (2.0 * math.pi)
            for s in range(n_seeds):
                psi0 = psi_all[s, :, 0, :]  # (M, 2)
                bit_logits = bl_all[s]
                pred_ang = torch.atan2(psi0[:, 1], psi0[:, 0]) % (2.0 * math.pi)
                ang_diff = torch.abs(pred_ang - true_ang)
                ang_diff = torch.minimum(ang_diff, 2.0 * math.pi - ang_diff)

                pred_k = torch.round(pred_ang * n / (2.0 * math.pi)).long() % n
                exact_k_match = (pred_k == ks).float()
                lsb_from_ang = ((pred_k & 1) == (ks & 1)).float()
                bit_match = ((bit_logits >= 0.0).float() == bits_k).float()
                lsb_from_bits = bit_match[:, 0]

                rprod = cmul(psi0[ri], psi0[rj])
                rtarget = torch.where(
                    (rsk == 0).unsqueeze(-1),
                    torch.tensor([1.0, 0.0], device=device).unsqueeze(0).expand(8192, 2),
                    psi0[(rsk - 1).clamp(min=0)],
                )
                equiv_defect_add = ((rtarget - rprod) ** 2).sum(dim=-1).mean().item()

                equiv_defect_glv = None
                if task["glv_idx"] is not None:
                    g1, lam = task["glv_idx"], task["glv_lam"]
                    phi0 = torch.atan2(psi0[:, 1], psi0[:, 0])
                    psi_lam = torch.stack([torch.cos(lam * phi0), torch.sin(lam * phi0)], dim=-1)
                    equiv_defect_glv = ((psi0[g1] - psi_lam) ** 2).sum(dim=-1).mean().item()

                re_spec = (dft_cos @ psi0[:, 0] + dft_sin @ psi0[:, 1]) / M
                im_spec = (dft_cos @ psi0[:, 1] - dft_sin @ psi0[:, 0]) / M
                mag_spec = torch.sqrt(re_spec * re_spec + im_spec * im_spec)
                r0_val = mag_spec[0].item()
                r1_val = mag_spec[1].item()
                nz_spec = mag_spec[1:]
                max_nz_idx = int(nz_spec.argmax().item()) + 1
                max_nz_val = nz_spec[max_nz_idx - 1].item()

                seed_metrics.append({
                    "labeled_exact_k_acc": exact_k_match[lab_idx].mean().item(),
                    "labeled_lsb_bits": lsb_from_bits[lab_idx].mean().item(),
                    "unlabeled_angle_mae_deg": math.degrees(ang_diff[unlab_idx].mean().item()),
                    "unlabeled_exact_k_acc": exact_k_match[unlab_idx].mean().item(),
                    "unlabeled_lsb_from_angle": lsb_from_ang[unlab_idx].mean().item(),
                    "unlabeled_lsb_from_bits": lsb_from_bits[unlab_idx].mean().item(),
                    "unlabeled_mean_bit_acc": bit_match[unlab_idx].mean().item(),
                    "equiv_defect_add": equiv_defect_add,
                    "equiv_defect_glv": equiv_defect_glv,
                    "fourier_r0_const": r0_val,
                    "fourier_r1_true": r1_val,
                    "fourier_max_r": max_nz_idx,
                    "fourier_max_val": max_nz_val,
                })

        def avg(key: str) -> Optional[float]:
            vals = [m[key] for m in seed_metrics if m[key] is not None]
            return round(sum(vals) / len(vals), 5) if vals else None

        best_seed = max(seed_metrics, key=lambda m: m["unlabeled_exact_k_acc"])
        return {
            "arch": arch, "regime": regime, "n_harmonics": n_harmonics,
            "n_labeled": n_lab, "n_unlabeled": len(unlab_idx_list),
            "labeled_exact_k_mean": avg("labeled_exact_k_acc"),
            "unlabeled_angle_mae_deg_mean": avg("unlabeled_angle_mae_deg"),
            "unlabeled_exact_k_mean": avg("unlabeled_exact_k_acc"),
            "unlabeled_exact_k_best": round(best_seed["unlabeled_exact_k_acc"], 5),
            "unlabeled_lsb_ang_mean": avg("unlabeled_lsb_from_angle"),
            "unlabeled_lsb_bits_mean": avg("unlabeled_lsb_from_bits"),
            "unlabeled_mean_bit_acc": avg("unlabeled_mean_bit_acc"),
            "equiv_defect_add_mean": avg("equiv_defect_add"),
            "equiv_defect_glv_mean": avg("equiv_defect_glv"),
            "fourier_r0_const_mean": avg("fourier_r0_const"),
            "fourier_r1_true_mean": avg("fourier_r1_true"),
            "best_seed_fourier_max_r": best_seed["fourier_max_r"],
            "best_seed_fourier_max_val": round(best_seed["fourier_max_val"], 5),
            "seeds": seed_metrics,
        }

    eq_steps = 1200 if fast_mode else 1800
    eq_seeds = 2 if fast_mode else 3
    eq_fams = ["prime", "r1", "anom", "smooth", "aff_shift", "aff_full"]

    for fam in eq_fams:
        results["model3_equivariance"].setdefault(fam, {})
        for b in [7, 8, 9]:
            if str(b) in results["model3_equivariance"][fam]:
                continue
            task = build_group_task(fam, b)
            regimes = ["sup_only", "sup_add", "sup_add_glv"] if fam == "prime" else ["sup_only", "sup_add"]
            configs = []
            for arch in ["mlp256", "soft_tc0_256", "direct_table"]:
                for reg in regimes:
                    if arch == "direct_table" and reg == "sup_only":
                        continue
                    configs.append((arch, reg, 1))
            mh_reg = "sup_add_glv" if fam == "prime" else "sup_add"
            configs.append(("mlp256", mh_reg, 4))
            configs.append(("direct_table", mh_reg, 4))

            b_out: Dict[str, Any] = {"n": task["n"], "M": task["M"]}
            for arch, reg, nh in configs:
                cname = f"{arch}__{reg}__H{nh}"
                res = run_equiv_batched(task, arch, reg, n_harmonics=nh, n_seeds=eq_seeds, steps=eq_steps)
                b_out[cname] = res
                print(
                    f"  [Equiv {fam:9s} b={b} {cname:32s}] "
                    f"unlab_k={res['unlabeled_exact_k_mean']:.3f} (best={res['unlabeled_exact_k_best']:.3f}) "
                    f"mae={res['unlabeled_angle_mae_deg_mean']:5.1f}° "
                    f"lsb_ang={res['unlabeled_lsb_ang_mean']:.3f} lsb_bit={res['unlabeled_lsb_bits_mean']:.3f} "
                    f"def={res['equiv_defect_add_mean']:.4f} "
                    f"F[0]={res['fourier_r0_const_mean']:.2f} F[1]={res['fourier_r1_true_mean']:.2f} "
                    f"F[max r={res['best_seed_fourier_max_r']}]={res['best_seed_fourier_max_val']:.2f} | dt={time.time()-t_start:.1f}s",
                    flush=True,
                )
            results["model3_equivariance"][fam][str(b)] = b_out
            save_checkpoint()

    results["meta"]["timestamp_end"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
    results["meta"]["total_elapsed_sec"] = round(prior_elapsed + (time.time() - t_start), 2)
    save_checkpoint()
    print(f"\n[DONE] Saved complete results to {output_path}! Total elapsed: {results['meta']['total_elapsed_sec']:.1f}s", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="RhoFloor Colab GPU Attack-Toy Microscope")
    parser.add_argument("--verify-only", action="store_true", help="Only verify curves and B_2 gate table (pure Python)")
    parser.add_argument("--fast", action="store_true", help="Shorter step counts for quick smoke test")
    parser.add_argument("--resume", type=str, default=None, help="Existing checkpoint JSON to resume from")
    parser.add_argument("--output", type=str, default="results.json", help="Output JSON file path")
    args = parser.parse_args()

    verify_b2_gate_table()
    curves = build_all_curves()
    if args.verify_only:
        print_curve_verification(curves)
        for fam in ("prime", "r1", "anom", "smooth", "aff_shift", "aff_full", "rand_perm", "rand_sym"):
            ds = make_task1_dataset(fam, 8, curves)
            tr, te = make_split_indices(ds["N"], ds["x_groups"], "x_disjoint" if ds["has_twins"] else "point_random")
            if ds["has_twins"]:
                assert {ds["x_groups"][i] for i in tr}.isdisjoint({ds["x_groups"][i] for i in te})
            print(f"  [Dataset OK] {fam:9s} b=8: N={ds['N']:3d} d={ds['d']:2d} tr={len(tr):3d} te={len(te):2d}", flush=True)
        print("[VERIFY-ONLY PASSED]", flush=True)
        return

    run_gpu_experiments(curves, output_path=args.output, resume_path=args.resume, fast_mode=args.fast)


if __name__ == "__main__":
    main()
