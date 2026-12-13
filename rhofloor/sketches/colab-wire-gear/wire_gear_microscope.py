#!/usr/bin/env python3
"""
RhoFloor — Sketch 12 Ephemeral Colab GPU Microscope
"The Vibrating Wire & The Red-Marked Gear"
(+G / 2P / λP Resonance Cooling & Closed-Loop ZMod n Gear Holonomy)
====================================================================

Self-contained PyTorch GPU microscope testing Paul's two physical intuitions
across verified toy secp curves (secp6k1..secp10k1) and three scientific controls:
  - Control A0: aff_shift   (k -> k + c mod p, clean single-clock baseline)
  - Control A : aff_full    (k -> a*k + c mod p, scrambled single-clock)
  - Control B : anom        (anomalous elliptic curve with #E(F_p) = n = p)
  - Control C : rand_perm   (Haar-random permutation on prime's exact coordinates)

Experiments:
  Exp 1 — The Vibrating Wire (+G, 2P, λP Layer-by-Layer Resonance-Cooling Profile):
          DiffLogicNet (D=6, W=128, exact discrete hard B_2) AND ResMLP-4 (W=256)
          on 80/20 strict x_disjoint splits. Measures per-layer V_l, R_max_active,
          R_max_corr, R_max_alt, R_mean_corr, plus XOR vs. nonlinear AND cooling
          jump attribution on held-out points.
  Exp 2 — The Red-Marked Gear (f(P) in S^1 subset C Closed-Loop Holonomy Slip):
          Modes 2a_local (+G + 1 anchor), 2a_dyadic (+2^j G + 1 anchor),
          2b_shortcuts (+G + 2P + λP + chords + 1 anchor),
          2c_10pct / 2c_30pct / 2c_50pct (partial labels + full gear transport),
          2d_p_gear (wrong-gear-size p-tooth vs n-tooth mismatch, incl. aff_shift_mismatch).
          Measures 1-step tooth slip, tooth velocity, 6-step GLV loop holonomy,
          3-step GLV closure, addition-triangle chord holonomy, F[0]/F[1], and exit drift.
  Exp 3 — "Keep Your Hands on the Wire" (Smooth-Cooling / Vibration-Budget Sweeps):
          Batched penalty-weight sweeps gamma in {0, 0.05, 0.2, 0.5, 1.0, 2.5, 5.0}
          for Sweep 3A (WireAmp: layer-to-layer +G vibration amplification penalty)
          and Sweep 3B (ResonanceLock: anti-static + smooth-cooling penalty) on
          ResMLP-4 and DiffLogicNet (b = 8, 9).
  Exp 4 — Automated Compass-Test Scorecard (secp vs. aff_full vs. anom vs. rand_perm).

Usage:
  python3 wire_gear_microscope.py --verify-only
  python3 wire_gear_microscope.py --output results.json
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
# Phase 0: Pure-Python Verified Elliptic Curve & Control Ladder (Zero Deps)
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
    sq: Dict[int, List[int]] = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts: List[Tuple[int, int]] = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b_coef) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts


def find_generator(pts: List[Tuple[int, int]], a: int, p: int) -> Tuple[int, int]:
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
        if all(ec_mul(n // q, P, a, p) is not None for q in factors):
            return P
    raise RuntimeError(f"Curve a={a}, p={p}, n={n} is not cyclic")


def find_glv_params(
    p: int,
    n: int,
    G: Tuple[int, int],
    k_of_pt: Dict[Tuple[int, int], int],
) -> Optional[Tuple[int, int]]:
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
        if k_of_pt[((beta * x) % p, y)] != (lam * k) % n:
            return None
    return (beta, lam)


@dataclass
class CurveInstance:
    name: str
    family: str
    b: int
    p: int
    a: int
    b_coef: int
    n: int
    G: Tuple[int, int]
    glv: Optional[Tuple[int, int]]
    pts_by_k: List[Optional[Tuple[int, int]]]
    k_of_pt: Dict[Tuple[int, int], int]


def build_curve(
    name: str, family: str, b: int, p: int, a: int, b_coef: int, expected_n: int
) -> CurveInstance:
    pts = enumerate_curve_points(a % p, b_coef % p, p)
    n = len(pts) + 1
    assert n == expected_n, f"{name}: expected n={expected_n}, got {n}"
    assert is_prime(p) and is_prime(n), f"{name}: p={p}, n={n} must be prime"
    G = find_generator(pts, a % p, p)
    pts_by_k: List[Optional[Tuple[int, int]]] = [None] * n
    k_of_pt: Dict[Tuple[int, int], int] = {}
    cur: Optional[Tuple[int, int]] = None
    for k in range(1, n):
        cur = ec_add(cur, G, a % p, p)
        assert cur is not None
        pts_by_k[k] = cur
        k_of_pt[cur] = k
    assert ec_add(cur, G, a % p, p) is None
    assert len(k_of_pt) == n - 1
    glv = find_glv_params(p, n, G, k_of_pt) if (a % p == 0 and p % 3 == 1) else None
    if family == "prime":
        assert glv is not None, f"{name} missing GLV!"
    return CurveInstance(
        name=name, family=family, b=b, p=p, a=a % p, b_coef=b_coef % p,
        n=n, G=G, glv=glv, pts_by_k=pts_by_k, k_of_pt=k_of_pt,
    )


def build_all_curves() -> Dict[str, Dict[int, CurveInstance]]:
    """Exact verified toy curve ladder matching sketches/colab-attack-results.md."""
    prime_specs = [
        (6, 43, 0, 7, 31),
        (7, 97, 0, 7, 79),
        (8, 211, 0, 7, 199),
        (9, 433, 0, 7, 397),
        (10, 907, 0, 7, 967),
    ]
    anom_specs = [
        (6, 61, 0, 7, 61),
        (7, 127, 0, 7, 127),
        (8, 251, 1, 48, 251),
        (9, 397, 0, 7, 397),   # Exact head-to-head n=397, lam=362 match with secp9k1!
        (10, 547, 0, 7, 547),
    ]
    curves: Dict[str, Dict[int, CurveInstance]] = {"prime": {}, "anom": {}}
    for b, p, a, bc, ne in prime_specs:
        curves["prime"][b] = build_curve(f"secp{b}k1", "prime", b, p, a, bc, ne)
    for b, p, a, bc, ne in anom_specs:
        curves["anom"][b] = build_curve(f"anom{b}", "anom", b, p, a, bc, ne)
    return curves


def int_to_bits(val: int, width: int) -> List[int]:
    return [(val >> i) & 1 for i in range(width)]


def affine_params(p: int, mode: str) -> Tuple[int, int]:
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


def make_family_dataset(
    family: str,
    b: int,
    curves: Dict[str, Dict[int, CurveInstance]],
    seed: int = 1337,
) -> Dict[str, Any]:
    """
    Canonical scalar-ordered dataset: row idx = k - 1 ALWAYS corresponds to scalar
    k in {1, ..., n - 1}. Thus +G, 2P, λP, -P, and P+Q share identical exact
    index maps across all 5 families!
    """
    c_prime = curves["prime"][b]
    if family in ("prime", "anom"):
        c = curves[family][b]
        n, p = c.n, c.p
        X_01 = [
            int_to_bits(c.pts_by_k[k][0], b) + [c.pts_by_k[k][1] & 1]  # type: ignore
            for k in range(1, n)
        ]
        y = [k & 1 for k in range(1, n)]
        x_groups = [c.pts_by_k[k][0] for k in range(1, n)]  # type: ignore
        has_twins = True
        has_glv = c.glv is not None
        lam = c.glv[1] if c.glv is not None else (c_prime.glv[1] % n)  # type: ignore
        beta = c.glv[0] if c.glv is not None else None
        d = b + 1
    elif family in ("aff_shift", "aff_full"):
        p = c_prime.p
        n = p
        mode = "shift" if family == "aff_shift" else "full"
        a_aff, c_aff = affine_params(p, mode)
        X_01 = [int_to_bits((a_aff * k + c_aff) % p, b) for k in range(1, n)]
        y = [k & 1 for k in range(1, n)]
        x_groups = list(range(n - 1))
        has_twins = False
        # p == 1 mod 3 has exact order-3 scalar multiplier beta mod p!
        beta = c_prime.glv[0]  # type: ignore
        lam = beta
        has_glv = True
        assert (lam * lam + lam + 1) % n == 0
        d = b
    elif family == "rand_perm":
        p, n = c_prime.p, c_prime.n
        rng = random.Random(seed + 1009 * b)
        raw_pts = [
            int_to_bits(c_prime.pts_by_k[k][0], b) + [c_prime.pts_by_k[k][1] & 1]  # type: ignore
            for k in range(1, n)
        ]
        perm_idx = list(range(n - 1))
        rng.shuffle(perm_idx)
        X_01 = [raw_pts[i] for i in perm_idx]
        y = [k & 1 for k in range(1, n)]
        x_groups = list(range(n - 1))
        has_twins = False
        lam = c_prime.glv[1]  # type: ignore
        beta = None
        has_glv = True  # Order-3 scalar multiplier lambda mod n exists on Z_n!
        d = b + 1
    else:
        raise ValueError(f"Unknown family: {family}")

    M = n - 1
    # Exact canonical index maps on idx in 0..M-1 (representing k = idx + 1)
    plus1_src = list(range(M - 1))            # k = 1 .. n - 2
    plus1_dst = list(range(1, M))             # k + 1
    dbl_dst = [((2 * k) % n) - 1 for k in range(1, n)]
    lam_dst = [((lam * k) % n) - 1 for k in range(1, n)]
    lam2_dst = [((lam * lam * k) % n) - 1 for k in range(1, n)]
    neg_dst = [(n - k) - 1 for k in range(1, n)]

    return {
        "family": family,
        "b": b,
        "p": p,
        "n": n,
        "M": M,
        "d": d,
        "X_01": X_01,
        "y": y,
        "x_groups": x_groups,
        "has_twins": has_twins,
        "has_glv": has_glv,
        "glv_is_coord_endo": (family in ("prime", "anom") and beta is not None),
        "lam": lam,
        "beta": beta,
        "plus1_src": plus1_src,
        "plus1_dst": plus1_dst,
        "dbl_dst": dbl_dst,
        "lam_dst": lam_dst,
        "lam2_dst": lam2_dst,
        "neg_dst": neg_dst,
    }


def make_split_indices(
    N: int,
    x_groups: List[int],
    has_twins: bool,
    train_frac: float = 0.8,
    seed: int = 42,
) -> Tuple[List[int], List[int]]:
    rng = random.Random(seed)
    if not has_twins:
        idxs = list(range(N))
        rng.shuffle(idxs)
        cut = int(round(train_frac * N))
        return sorted(idxs[:cut]), sorted(idxs[cut:])
    groups: Dict[int, List[int]] = {}
    for i, g in enumerate(x_groups):
        groups.setdefault(g, []).append(i)
    gkeys = sorted(groups.keys())
    rng.shuffle(gkeys)
    cut = int(round(train_frac * len(gkeys)))
    tr, te = [], []
    for g in gkeys[:cut]:
        tr.extend(groups[g])
    for g in gkeys[cut:]:
        te.extend(groups[g])
    return sorted(tr), sorted(te)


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


def verify_all_math(curves: Dict[str, Dict[int, CurveInstance]]) -> Dict[str, Any]:
    # Verify B_2 gate table
    seen = set()
    for gid, (c0, ca, cb, cab) in enumerate(GATE_POLY_COEFFS):
        tt = tuple(int(round(c0 + ca * a + cb * b + cab * a * b)) for a in (0, 1) for b in (0, 1))
        assert all(v in (0, 1) for v in tt)
        seen.add(tt)
    assert len(seen) == 16

    summary: Dict[str, Any] = {"prime": {}, "anom": {}}
    print("=" * 78, flush=True)
    print("PHASE 0 — VERIFIED CURVE LADDER & EXACT 6-STEP GLV HOLONOMY CHECK", flush=True)
    print("=" * 78, flush=True)
    for b in [6, 7, 8, 9, 10]:
        cp = curves["prime"][b]
        ca = curves["anom"][b]
        summary["prime"][str(b)] = {
            "name": cp.name, "p": cp.p, "n": cp.n, "a": cp.a, "b_coef": cp.b_coef,
            "G": list(cp.G), "glv": list(cp.glv) if cp.glv else None,
            "p_minus_n": cp.p - cp.n,
            "exact_p_gear_exit_drift_chord": round(abs(complex(math.cos(2 * math.pi * cp.n / cp.p) - 1.0, math.sin(2 * math.pi * cp.n / cp.p))), 6),
            "exact_p_gear_exit_drift_deg": round(abs(((cp.n % cp.p) * 360.0 / cp.p + 180.0) % 360.0 - 180.0), 3),
        }
        summary["anom"][str(b)] = {
            "name": ca.name, "p": ca.p, "n": ca.n, "a": ca.a, "b_coef": ca.b_coef,
            "G": list(ca.G), "glv": list(ca.glv) if ca.glv else None,
            "p_minus_n": ca.p - ca.n,
            "exact_p_gear_exit_drift_chord": 0.0,
            "exact_p_gear_exit_drift_deg": 0.0,
        }
        print(
            f"  b={b:2d} | {cp.name:8s}: p={cp.p:3d}, n={cp.n:3d} (p-n={cp.p-cp.n:+3d}), "
            f"GLV={cp.glv} | {ca.name:6s}: p=n={ca.p:3d}, a={ca.a}, GLV={ca.glv}",
            flush=True,
        )
        # Verify exact 6-step GLV holonomy identity on true gear f(k)=exp(2pi i k/n)
        for fam in ("prime", "anom", "aff_full", "aff_shift", "rand_perm"):
            ds = make_family_dataset(fam, b, curves)
            tr, te = make_split_indices(ds["M"], ds["x_groups"], ds["has_twins"], 0.8, seed=300 + b)
            if ds["has_twins"]:
                assert {ds["x_groups"][i] for i in tr}.isdisjoint({ds["x_groups"][i] for i in te})
            if ds["has_glv"]:
                n = ds["n"]
                lam = ds["lam"]
                assert (lam * lam + lam + 1) % n == 0
                for idx in range(min(20, ds["M"])):
                    k = idx + 1
                    f0 = complex(math.cos(2 * math.pi * k / n), math.sin(2 * math.pi * k / n))
                    i1 = ds["lam_dst"][idx]
                    i2 = ds["lam2_dst"][idx]
                    in0 = ds["neg_dst"][idx]
                    in1 = ds["lam_dst"][in0]
                    in2 = ds["lam2_dst"][in0]
                    f1 = complex(math.cos(2 * math.pi * (i1 + 1) / n), math.sin(2 * math.pi * (i1 + 1) / n))
                    f2 = complex(math.cos(2 * math.pi * (i2 + 1) / n), math.sin(2 * math.pi * (i2 + 1) / n))
                    fn0 = complex(math.cos(2 * math.pi * (in0 + 1) / n), math.sin(2 * math.pi * (in0 + 1) / n))
                    fn1 = complex(math.cos(2 * math.pi * (in1 + 1) / n), math.sin(2 * math.pi * (in1 + 1) / n))
                    fn2 = complex(math.cos(2 * math.pi * (in2 + 1) / n), math.sin(2 * math.pi * (in2 + 1) / n))
                    assert abs(f0 * f1 * f2 - 1.0) < 1e-9
                    assert abs(f0 * fn0 - 1.0) < 1e-9
                    e1 = f1 * (f0 ** (-lam))
                    e2 = f2 * (f1 ** (-lam))
                    e3 = fn0 * (f2 ** lam)
                    e4 = fn1 * (fn0 ** (-lam))
                    e5 = fn2 * (fn1 ** (-lam))
                    e6 = f0 * (fn2 ** lam)
                    assert max(abs(e - 1.0) for e in (e1, e2, e3, e4, e5, e6)) < 1e-7
    print("  [ALL CURVE, SPLIT, B_2, AND 6-STEP GLV HOLONOMY CHECKS PASSED]", flush=True)
    return summary


# =============================================================================
# GPU Experiments (PyTorch CUDA)
# =============================================================================

def run_gpu_experiments(
    curves: Dict[str, Dict[int, CurveInstance]],
    output_path: str,
    resume_path: Optional[str] = None,
    fast_mode: bool = False,
) -> None:
    import torch
    import torch.nn.functional as F

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    use_fused = device.type == "cuda"
    gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "CPU"
    print(f"\n[Runtime] device={device} ({gpu_name}) | torch={torch.__version__} | fast={fast_mode}", flush=True)

    t0 = time.time()
    curve_summary = verify_all_math(curves)

    prior_elapsed = 0.0
    if resume_path and os.path.exists(resume_path):
        with open(resume_path, "r", encoding="utf-8") as f:
            results: Dict[str, Any] = json.load(f)
        prior_elapsed = float(results.get("meta", {}).get("total_elapsed_sec", 0.0))
        results.setdefault("exp1_vibrating_wire", {"difflogic": {}, "resmlp": {}})
        results.setdefault("exp2_red_gear", {})
        results.setdefault("exp2_wrong_gear_mismatch", {})
        results.setdefault("exp3_hands_on_wire", {"resmlp": {}, "difflogic": {}})
        results.setdefault("exp4_compass_scorecard", {})
        print(f"[Resume] Loaded checkpoint from {resume_path}", flush=True)
    else:
        results = {
            "meta": {
                "device": str(device),
                "gpu_name": gpu_name,
                "torch_version": torch.__version__,
                "fast_mode": fast_mode,
                "timestamp_start": time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()),
            },
            "curves": curve_summary,
            "exp1_vibrating_wire": {"difflogic": {}, "resmlp": {}},
            "exp2_red_gear": {},
            "exp2_wrong_gear_mismatch": {},
            "exp3_hands_on_wire": {"resmlp": {}, "difflogic": {}},
            "exp4_compass_scorecard": {},
        }

    def save_results() -> None:
        out_dir = os.path.dirname(os.path.abspath(output_path))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        tmp = output_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=2)
        os.replace(tmp, output_path)

    C_GATE = torch.tensor(GATE_POLY_COEFFS, dtype=torch.float32, device=device)  # (16, 4)

    # -------------------------------------------------------------------------
    # Shared Vibration & Resonance Metric Engine (Strict Zero-Artifact Math)
    # -------------------------------------------------------------------------
    def compute_layer_vibration_stats(
        B_src: torch.Tensor,  # (N_eval, W) in {0, 1}
        B_dst: torch.Tensor,  # (N_eval, W) in {0, 1}
        H_cont_src: Optional[torch.Tensor] = None,
        H_cont_dst: Optional[torch.Tensor] = None,
    ) -> Tuple[Dict[str, float], torch.Tensor, torch.Tensor]:
        """
        Computes exact vibration and resonance statistics for one layer on held-out pairs.
        Returns (summary_dict, per_gate_R_corr, per_gate_R_alt).
        Excludes dead constant/skewed gates (mu not in [0.15, 0.85]) from R_max_active
        so FALSE/TRUE gates NEVER fake R = 1.0!
        """
        v = (B_src != B_dst).float().mean(dim=0)  # (W,)
        mu = 0.5 * (B_src.mean(dim=0) + B_dst.mean(dim=0))
        active = (mu >= 0.15) & (mu <= 0.85)
        r_raw = (2.0 * v - 1.0).abs()
        r_alt = (2.0 * v - 1.0).clamp(min=0.0)  # Pure 0-1-0-1 alternating lockstep

        # Exact Pearson correlation magnitude (strictly 0 for constant wires!)
        x1 = B_src - B_src.mean(dim=0, keepdim=True)
        x2 = B_dst - B_dst.mean(dim=0, keepdim=True)
        num = (x1 * x2).mean(dim=0)
        den = torch.sqrt((x1 * x1).mean(dim=0) * (x2 * x2).mean(dim=0))
        r_corr = torch.where(den > 1e-5, (num / den.clamp(min=1e-8)).abs(), torch.zeros_like(num))

        if active.any():
            v_mean = v[active].mean().item()
            r_max_active = r_raw[active].max().item()
            r_mean_active = r_raw[active].mean().item()
        else:
            v_mean = v.mean().item()
            r_max_active = 0.0
            r_mean_active = 0.0

        out = {
            "V_mean": round(v_mean, 4),
            "V_mean_all": round(v.mean().item(), 4),
            "R_max_active": round(r_max_active, 4),
            "R_mean_active": round(r_mean_active, 4),
            "R_max_corr": round(r_corr.max().item(), 4),
            "R_mean_corr": round(r_corr.mean().item(), 4),
            "R_max_alt": round(r_alt.max().item(), 4),
            "R_mean_alt": round(r_alt.mean().item(), 4),
            "active_frac": round(active.float().mean().item(), 4),
        }
        if H_cont_src is not None and H_cont_dst is not None:
            c1 = H_cont_src - H_cont_src.mean(dim=0, keepdim=True)
            c2 = H_cont_dst - H_cont_dst.mean(dim=0, keepdim=True)
            cnum = (c1 * c2).mean(dim=0)
            cden = torch.sqrt((c1 * c1).mean(dim=0) * (c2 * c2).mean(dim=0))
            rc = torch.where(cden > 1e-6, (cnum / cden.clamp(min=1e-8)).abs(), torch.zeros_like(cnum))
            out["R_max_cont_corr"] = round(rc.max().item(), 4)
            out["R_mean_cont_corr"] = round(rc.mean().item(), 4)
        return out, r_corr, r_alt

    def get_shift_eval_pairs(
        ds: Dict[str, Any], eval_idx_list: List[int], shift_name: str
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        M = ds["M"]
        if shift_name == "+G":
            src = [i for i in eval_idx_list if i < M - 1]
            dst = [i + 1 for i in src]
        elif shift_name == "2P":
            src = list(eval_idx_list)
            dst = [ds["dbl_dst"][i] for i in src]
        elif shift_name == "lamP":
            src = list(eval_idx_list)
            dst = [ds["lam_dst"][i] for i in src]
        else:
            raise ValueError(shift_name)
        return (
            torch.tensor(src, dtype=torch.long, device=device),
            torch.tensor(dst, dtype=torch.long, device=device),
        )

    # =========================================================================
    # EXP 1 — THE VIBRATING WIRE (+G, 2P, λP Layer-by-Layer Resonance Cooling)
    # =========================================================================
    print("\n" + "=" * 78, flush=True)
    print("EXP 1 — THE VIBRATING WIRE (DiffLogicNet B_2 & ResMLP-4 Resonance Cooling)", flush=True)
    print("=" * 78, flush=True)

    def make_difflogic_wiring(d_in: int, width: int, depth: int, seed: int) -> List[Tuple[torch.Tensor, torch.Tensor]]:
        rng = random.Random(seed)
        wiring: List[Tuple[torch.Tensor, torch.Tensor]] = []
        for ell in range(depth):
            prev_w = d_in if ell == 0 else width
            if ell == 0:
                all_pairs = [(i, j) for i in range(prev_w) for j in range(i + 1, prev_w)]
                rng.shuffle(all_pairs)
                ia, ib = [], []
                for g in range(width):
                    ai, bi = all_pairs[g % len(all_pairs)]
                    if (g // len(all_pairs)) % 2 == 1:
                        ai, bi = bi, ai
                    ia.append(ai)
                    ib.append(bi)
            else:
                p1 = list(range(prev_w))
                p2 = list(range(prev_w))
                rng.shuffle(p1)
                rng.shuffle(p2)
                for i in range(prev_w):
                    if p1[i] == p2[i]:
                        j = (i + 1) % prev_w
                        p2[i], p2[j] = p2[j], p2[i]
                ia, ib = p1, p2
            wiring.append((
                torch.tensor(ia, dtype=torch.long, device=device),
                torch.tensor(ib, dtype=torch.long, device=device),
            ))
        return wiring

    def run_exp1_difflogic(
        ds: Dict[str, Any],
        tr_idx: List[int],
        te_idx: List[int],
        depth: int = 6,
        width: int = 128,
        n_seeds: int = 3,
        steps: int = 1000,
    ) -> Dict[str, Any]:
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        tr_t = torch.tensor(tr_idx, dtype=torch.long, device=device)
        te_t = torch.tensor(te_idx, dtype=torch.long, device=device)
        X_tr, y_tr = X_all[tr_t], y_all[tr_t]
        d_in = ds["d"]

        seed_base = det_hash(f"exp1_dl_{ds['family']}_{ds['b']}") % 10000
        wiring = make_difflogic_wiring(d_in, width, depth, seed=30000 + seed_base)

        gen = torch.Generator(device=device)
        gen.manual_seed(40000 + seed_base)
        gate_logits = (torch.randn((depth, n_seeds, width, 16), generator=gen, device=device) * 0.5).requires_grad_(True)

        lr = 0.05
        opt = torch.optim.Adam([gate_logits], lr=lr, fused=use_fused)
        pg0 = opt.param_groups[0]
        y_tr_exp = y_tr.unsqueeze(0).expand(n_seeds, -1)
        X_tr_exp = X_tr.unsqueeze(0).expand(n_seeds, -1, -1)
        ste_start = int(steps * 0.85)
        tau_out = max(1.0, math.sqrt(width / 4.0))
        hw = width // 2

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.1 + 0.9 * cos_f)
            frac = step / max(1, ste_start - 1)
            tau = 1.0 * (0.15 ** min(1.0, frac))

            probs = F.softmax(gate_logits / tau, dim=-1)
            if step >= ste_start:
                hard_oh = F.one_hot(gate_logits.argmax(dim=-1), num_classes=16).float()
                probs = hard_oh + (probs - probs.detach())
            all_coef = torch.matmul(probs, C_GATE)  # (D, S, W, 4)

            h = X_tr_exp
            for ell in range(depth):
                ia, ib = wiring[ell]
                a, b_in = h[:, :, ia], h[:, :, ib]
                coef = all_coef[ell]
                h = (
                    coef[:, :, 0].unsqueeze(1)
                    + coef[:, :, 1].unsqueeze(1) * a
                    + coef[:, :, 2].unsqueeze(1) * b_in
                    + coef[:, :, 3].unsqueeze(1) * (a * b_in)
                )
            out_logit = (h[:, :, hw:].sum(dim=-1) - h[:, :, :hw].sum(dim=-1)) / tau_out
            loss = F.binary_cross_entropy_with_logits(out_logit, y_tr_exp, reduction="mean")
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        # Exact Discrete Hard-Argmax Evaluation & Layer-by-Layer Vibration X-Ray
        with torch.no_grad():
            h = X_all.unsqueeze(0).expand(n_seeds, -1, -1).float()
            layers = [h]  # layers[0]: (S, M, d_in), layers[ell]: (S, M, W)
            hard_gids: List[torch.Tensor] = []
            for ell in range(depth):
                ia, ib = wiring[ell]
                a, b_in = h[:, :, ia], h[:, :, ib]
                gids = gate_logits[ell].argmax(dim=-1)  # (S, W)
                hard_gids.append(gids)
                coef = C_GATE[gids]
                h = (
                    coef[:, :, 0].unsqueeze(1)
                    + coef[:, :, 1].unsqueeze(1) * a
                    + coef[:, :, 2].unsqueeze(1) * b_in
                    + coef[:, :, 3].unsqueeze(1) * (a * b_in)
                ).round()
                layers.append(h)

            preds = (layers[-1][:, :, hw:].sum(dim=-1) >= layers[-1][:, :, :hw].sum(dim=-1)).float()  # (S, M)
            tr_accs = (preds[:, tr_t] == y_all[tr_t].unsqueeze(0)).float().mean(dim=-1).tolist()
            te_accs = (preds[:, te_t] == y_all[te_t].unsqueeze(0)).float().mean(dim=-1).tolist()
            best_s = max(range(n_seeds), key=lambda s: te_accs[s])

            shifts = ["+G", "2P", "lamP"]
            per_shift: Dict[str, Any] = {}
            gate_attribution_plusG: Dict[str, Any] = {}

            for sh in shifts:
                src_te, dst_te = get_shift_eval_pairs(ds, te_idx, sh)
                src_tr, dst_tr = get_shift_eval_pairs(ds, tr_idx, sh)

                # Average across all seeds for stable curves!
                layer_profiles_te: List[Dict[str, float]] = []
                layer_profiles_tr: List[Dict[str, float]] = []
                # Track per-seed gate R_corr & R_alt for +G attribution
                per_seed_rcorr: List[List[torch.Tensor]] = [[] for _ in range(n_seeds)]
                per_seed_ralt: List[List[torch.Tensor]] = [[] for _ in range(n_seeds)]

                for ell in range(depth + 1):
                    te_list, tr_list = [], []
                    for s in range(n_seeds):
                        H_s = layers[ell][s]
                        st_te, rc_te, ra_te = compute_layer_vibration_stats(H_s[src_te], H_s[dst_te])
                        st_tr, _, _ = compute_layer_vibration_stats(H_s[src_tr], H_s[dst_tr])
                        te_list.append(st_te)
                        tr_list.append(st_tr)
                        per_seed_rcorr[s].append(rc_te)
                        per_seed_ralt[s].append(ra_te)

                    avg_te = {
                        k: round(sum(d[k] for d in te_list) / n_seeds, 4)
                        for k in te_list[0].keys()
                    }
                    avg_te["layer"] = ell
                    avg_tr = {
                        k: round(sum(d[k] for d in tr_list) / n_seeds, 4)
                        for k in tr_list[0].keys()
                    }
                    avg_tr["layer"] = ell
                    layer_profiles_te.append(avg_te)
                    layer_profiles_tr.append(avg_tr)

                # Output prediction vibration on held-out
                out_v_list, out_ralt_list, out_rcorr_list = [], [], []
                for s in range(n_seeds):
                    p_s = preds[s].unsqueeze(-1)
                    st_out, _, _ = compute_layer_vibration_stats(p_s[src_te], p_s[dst_te])
                    out_v_list.append(st_out["V_mean_all"])
                    out_ralt_list.append(st_out["R_max_alt"])
                    out_rcorr_list.append(st_out["R_max_corr"])

                per_shift[sh] = {
                    "heldout_layers": layer_profiles_te,
                    "train_layers": layer_profiles_tr,
                    "out_V_heldout": round(sum(out_v_list) / n_seeds, 4),
                    "out_R_alt_heldout": round(sum(out_ralt_list) / n_seeds, 4),
                    "out_R_corr_heldout": round(sum(out_rcorr_list) / n_seeds, 4),
                }

                # Gate-Type Vibration-Cooling Attribution on held-out +G!
                if sh == "+G":
                    cats = ["linear_xor", "nonlinear", "wire", "const"]
                    cat_cnt = {c: 0 for c in cats}
                    cat_dcorr_sum = {c: 0.0 for c in cats}
                    cat_dalt_sum = {c: 0.0 for c in cats}
                    cat_pos_jump_cnt = {c: 0 for c in cats}     # dR_alt > 0.05
                    cat_pos_mass_alt = {c: 0.0 for c in cats}
                    cat_pos_mass_corr = {c: 0.0 for c in cats}
                    cat_top10_cnt = {c: 0 for c in cats}
                    per_layer_jump: List[Dict[str, Any]] = []

                    for ell in range(1, depth + 1):
                        ia_cpu = wiring[ell - 1][0].cpu().tolist()
                        ib_cpu = wiring[ell - 1][1].cpu().tolist()
                        l_cnt = {c: 0 for c in cats}
                        l_dalt = {c: 0.0 for c in cats}
                        for s in range(n_seeds):
                            gids_l = hard_gids[ell - 1][s].cpu().tolist()
                            rc_cur = per_seed_rcorr[s][ell].cpu().tolist()
                            ra_cur = per_seed_ralt[s][ell].cpu().tolist()
                            rc_prev = per_seed_rcorr[s][ell - 1].cpu().tolist()
                            ra_prev = per_seed_ralt[s][ell - 1].cpu().tolist()

                            # Top-10% gates by R_alt in this layer
                            order = sorted(range(width), key=lambda idx: ra_cur[idx], reverse=True)
                            top_set = set(order[: max(1, width // 10)])

                            for j in range(width):
                                cat = GATE_CATEGORY[gids_l[j]]
                                dc = rc_cur[j] - max(rc_prev[ia_cpu[j]], rc_prev[ib_cpu[j]])
                                da = ra_cur[j] - max(ra_prev[ia_cpu[j]], ra_prev[ib_cpu[j]])
                                cat_cnt[cat] += 1
                                cat_dcorr_sum[cat] += dc
                                cat_dalt_sum[cat] += da
                                l_cnt[cat] += 1
                                l_dalt[cat] += da
                                if da > 0.05:
                                    cat_pos_jump_cnt[cat] += 1
                                if da > 0.0:
                                    cat_pos_mass_alt[cat] += da
                                if dc > 0.0:
                                    cat_pos_mass_corr[cat] += dc
                                if j in top_set:
                                    cat_top10_cnt[cat] += 1
                        per_layer_jump.append({
                            "layer": ell,
                            "frac": {c: round(l_cnt[c] / (n_seeds * width), 4) for c in cats},
                            "mean_dR_alt": {
                                c: round(l_dalt[c] / max(1, l_cnt[c]), 4) for c in cats
                            },
                        })

                    tot_g = sum(cat_cnt.values())
                    tot_pos_cnt = sum(cat_pos_jump_cnt.values())
                    tot_mass_alt = sum(cat_pos_mass_alt.values())
                    tot_mass_corr = sum(cat_pos_mass_corr.values())
                    tot_top10 = sum(cat_top10_cnt.values())
                    gate_attribution_plusG = {
                        "gate_frac": {c: round(cat_cnt[c] / max(1, tot_g), 4) for c in cats},
                        "mean_dR_corr": {c: round(cat_dcorr_sum[c] / max(1, cat_cnt[c]), 4) for c in cats},
                        "mean_dR_alt": {c: round(cat_dalt_sum[c] / max(1, cat_cnt[c]), 4) for c in cats},
                        "pos_jump_gt005_share": {
                            c: round(cat_pos_jump_cnt[c] / max(1, tot_pos_cnt), 4) for c in cats
                        },
                        "pos_jump_gt005_total": tot_pos_cnt,
                        "pos_cooling_mass_alt_share": {
                            c: round(cat_pos_mass_alt[c] / max(1e-9, tot_mass_alt), 4) for c in cats
                        },
                        "pos_cooling_mass_corr_share": {
                            c: round(cat_pos_mass_corr[c] / max(1e-9, tot_mass_corr), 4) for c in cats
                        },
                        "top10pct_coolest_gate_share": {
                            c: round(cat_top10_cnt[c] / max(1, tot_top10), 4) for c in cats
                        },
                        "per_layer": per_layer_jump,
                    }

            return {
                "depth": depth,
                "width": width,
                "train_acc_mean": round(sum(tr_accs) / n_seeds, 4),
                "test_acc_mean": round(sum(te_accs) / n_seeds, 4),
                "test_acc_best": round(te_accs[best_s], 4),
                "shifts": per_shift,
                "gate_cooling_attribution_plusG": gate_attribution_plusG,
            }

    def run_exp1_resmlp(
        ds: Dict[str, Any],
        tr_idx: List[int],
        te_idx: List[int],
        depth: int = 4,
        width: int = 256,
        n_seeds: int = 3,
        steps: int = 1200,
    ) -> Dict[str, Any]:
        """Depth-4 Residual MLP (batched over n_seeds on GPU) with per-layer vibration X-ray."""
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
        X_pm1 = X_all * 2.0 - 1.0
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        tr_t = torch.tensor(tr_idx, dtype=torch.long, device=device)
        te_t = torch.tensor(te_idx, dtype=torch.long, device=device)
        d_in = ds["d"]

        seed_base = det_hash(f"exp1_mlp_{ds['family']}_{ds['b']}") % 10000
        gen = torch.Generator(device=device)
        gen.manual_seed(50000 + seed_base)

        Ws, Bs = [], []
        for ell in range(depth):
            din = d_in if ell == 0 else width
            W = (torch.randn((n_seeds, din, width), generator=gen, device=device) / math.sqrt(din)).requires_grad_(True)
            B = torch.zeros((n_seeds, 1, width), device=device, requires_grad=True)
            Ws.append(W)
            Bs.append(B)
        W_out = (torch.randn((n_seeds, width, 1), generator=gen, device=device) / math.sqrt(width)).requires_grad_(True)
        B_out = torch.zeros((n_seeds, 1, 1), device=device, requires_grad=True)
        params = Ws + Bs + [W_out, B_out]

        lr = 3e-3
        opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-4, fused=use_fused)
        pg0 = opt.param_groups[0]
        X_tr_exp = X_pm1[tr_t].unsqueeze(0).expand(n_seeds, -1, -1)
        y_tr_exp = y_all[tr_t].unsqueeze(0).expand(n_seeds, -1)

        def forward_layers(X_in: torch.Tensor) -> Tuple[List[torch.Tensor], torch.Tensor]:
            # X_in: (S, N, d_in)
            h_list = [X_in]
            h = F.silu(torch.bmm(X_in, Ws[0]) + Bs[0])
            h = (h - h.mean(dim=-1, keepdim=True)) / (h.std(dim=-1, keepdim=True) + 1e-5)
            h_list.append(h)
            for ell in range(1, depth):
                dh = F.silu(torch.bmm(h, Ws[ell]) + Bs[ell])
                h = h + 0.5 * dh
                h = (h - h.mean(dim=-1, keepdim=True)) / (h.std(dim=-1, keepdim=True) + 1e-5)
                h_list.append(h)
            logits = (torch.bmm(h, W_out) + B_out).squeeze(-1)  # (S, N)
            return h_list, logits

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.05 + 0.95 * cos_f)
            _, logits = forward_layers(X_tr_exp)
            loss = F.binary_cross_entropy_with_logits(logits, y_tr_exp)
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        with torch.no_grad():
            X_all_exp = X_pm1.unsqueeze(0).expand(n_seeds, -1, -1)
            h_layers, logits_all = forward_layers(X_all_exp)
            preds = (logits_all >= 0.0).float()
            tr_accs = (preds[:, tr_t] == y_all[tr_t].unsqueeze(0)).float().mean(dim=-1).tolist()
            te_accs = (preds[:, te_t] == y_all[te_t].unsqueeze(0)).float().mean(dim=-1).tolist()

            # Median-binarize hidden layers across all M points; Layer 0 uses exact {0,1} bits
            bin_layers = [X_all.unsqueeze(0).expand(n_seeds, -1, -1)]
            for ell in range(1, depth + 1):
                med = h_layers[ell].median(dim=1, keepdim=True).values
                bin_layers.append((h_layers[ell] >= med).float())

            per_shift: Dict[str, Any] = {}
            for sh in ("+G", "2P", "lamP"):
                src_te, dst_te = get_shift_eval_pairs(ds, te_idx, sh)
                src_tr, dst_tr = get_shift_eval_pairs(ds, tr_idx, sh)
                layer_profiles_te, layer_profiles_tr = [], []
                for ell in range(depth + 1):
                    te_list, tr_list = [], []
                    for s in range(n_seeds):
                        B_s = bin_layers[ell][s]
                        H_s = h_layers[ell][s] if ell >= 1 else None
                        st_te, _, _ = compute_layer_vibration_stats(
                            B_s[src_te], B_s[dst_te],
                            H_s[src_te] if H_s is not None else None,
                            H_s[dst_te] if H_s is not None else None,
                        )
                        st_tr, _, _ = compute_layer_vibration_stats(
                            B_s[src_tr], B_s[dst_tr],
                            H_s[src_tr] if H_s is not None else None,
                            H_s[dst_tr] if H_s is not None else None,
                        )
                        te_list.append(st_te)
                        tr_list.append(st_tr)
                    avg_te = {k: round(sum(d[k] for d in te_list) / n_seeds, 4) for k in te_list[0]}
                    avg_te["layer"] = ell
                    avg_tr = {k: round(sum(d[k] for d in tr_list) / n_seeds, 4) for k in tr_list[0]}
                    avg_tr["layer"] = ell
                    layer_profiles_te.append(avg_te)
                    layer_profiles_tr.append(avg_tr)

                out_v, out_ra, out_rc = [], [], []
                for s in range(n_seeds):
                    p_s = preds[s].unsqueeze(-1)
                    st_o, _, _ = compute_layer_vibration_stats(p_s[src_te], p_s[dst_te])
                    out_v.append(st_o["V_mean_all"])
                    out_ra.append(st_o["R_max_alt"])
                    out_rc.append(st_o["R_max_corr"])

                per_shift[sh] = {
                    "heldout_layers": layer_profiles_te,
                    "train_layers": layer_profiles_tr,
                    "out_V_heldout": round(sum(out_v) / n_seeds, 4),
                    "out_R_alt_heldout": round(sum(out_ra) / n_seeds, 4),
                    "out_R_corr_heldout": round(sum(out_rc) / n_seeds, 4),
                }

            return {
                "depth": depth,
                "width": width,
                "train_acc_mean": round(sum(tr_accs) / n_seeds, 4),
                "test_acc_mean": round(sum(te_accs) / n_seeds, 4),
                "test_acc_best": round(max(te_accs), 4),
                "shifts": per_shift,
            }

    exp1_fams = ["prime", "anom", "aff_full", "aff_shift", "rand_perm"]
    exp1_bs = [7, 8, 9, 10] if fast_mode else [6, 7, 8, 9, 10]
    dl_steps = 600 if fast_mode else 1000
    mlp_steps = 800 if fast_mode else 1500
    n_seeds_e1 = 2 if fast_mode else 3

    for fam in exp1_fams:
        results["exp1_vibrating_wire"]["difflogic"].setdefault(fam, {})
        results["exp1_vibrating_wire"]["resmlp"].setdefault(fam, {})
        changed_e1 = False
        for b in exp1_bs:
            if (
                str(b) in results["exp1_vibrating_wire"]["difflogic"][fam]
                and str(b) in results["exp1_vibrating_wire"]["resmlp"][fam]
            ):
                continue
            ds = make_family_dataset(fam, b, curves)
            tr_idx, te_idx = make_split_indices(ds["M"], ds["x_groups"], ds["has_twins"], 0.8, seed=300 + b)

            dl_res = run_exp1_difflogic(ds, tr_idx, te_idx, depth=6, width=128, n_seeds=n_seeds_e1, steps=dl_steps)
            mlp_res = run_exp1_resmlp(ds, tr_idx, te_idx, depth=4, width=256, n_seeds=n_seeds_e1, steps=mlp_steps)
            results["exp1_vibrating_wire"]["difflogic"][fam][str(b)] = dl_res
            results["exp1_vibrating_wire"]["resmlp"][fam][str(b)] = mlp_res
            changed_e1 = True

            dl_ramp = [f"{L['R_max_alt']:.2f}" for L in dl_res["shifts"]["+G"]["heldout_layers"]]
            mlp_ramp = [f"{L['R_max_alt']:.2f}" for L in mlp_res["shifts"]["+G"]["heldout_layers"]]
            attr = dl_res["gate_cooling_attribution_plusG"]
            print(
                f"  [Exp1 {fam:9s} b={b:2d}] "
                f"DL(te={dl_res['test_acc_mean']:.3f}, +G R_alt={'->'.join(dl_ramp)}, out={dl_res['shifts']['+G']['out_R_alt_heldout']:.2f}, "
                f"cool_xor={attr['pos_cooling_mass_alt_share']['linear_xor']:.2f}/nl={attr['pos_cooling_mass_alt_share']['nonlinear']:.2f}) | "
                f"MLP(te={mlp_res['test_acc_mean']:.3f}, +G R_alt={'->'.join(mlp_ramp)}, out={mlp_res['shifts']['+G']['out_R_alt_heldout']:.2f}) | "
                f"dt={time.time()-t0:.1f}s",
                flush=True,
            )
        if changed_e1:
            save_results()
    print(f"  [Exp1 Complete — dt={time.time()-t0:.1f}s]", flush=True)

    # =========================================================================
    # EXP 2 — THE RED-MARKED GEAR (S^1 Closed-Loop Holonomy & Wrong-Gear Drift)
    # =========================================================================
    print("\n" + "=" * 78, flush=True)
    print("EXP 2 — THE RED-MARKED GEAR (Closed-Loop Holonomy & p-Tooth Mismatch)", flush=True)
    print("=" * 78, flush=True)

    def cmul(z1: torch.Tensor, z2: torch.Tensor) -> torch.Tensor:
        return torch.stack([
            z1[..., 0] * z2[..., 0] - z1[..., 1] * z2[..., 1],
            z1[..., 0] * z2[..., 1] + z1[..., 1] * z2[..., 0],
        ], dim=-1)

    def cconj(z: torch.Tensor) -> torch.Tensor:
        return torch.stack([z[..., 0], -z[..., 1]], dim=-1)

    def cpow_int(z: torch.Tensor, exp_int: int) -> torch.Tensor:
        ang = torch.atan2(z[..., 1], z[..., 0]) * float(exp_int)
        return torch.stack([torch.cos(ang), torch.sin(ang)], dim=-1)

    def run_red_gear_multimode_batched(
        ds: Dict[str, Any],
        mode_specs: List[Tuple[str, float]],
        gear_teeth: Optional[int] = None,
        n_seeds: int = 3,
        steps: int = 1200,
    ) -> Dict[str, Dict[str, Any]]:
        """
        Fused multi-mode GPU Red-Marked Gear: trains ALL modes in `mode_specs` x `n_seeds`
        simultaneously in ONE fused tensor with ZERO cross-model gradient coupling and
        ONE single vectorized dyadic-stride op (~10x faster on T4, mathematically identical!).
        """
        M, n, d = ds["M"], ds["n"], ds["d"]
        N_gear = n if gear_teeth is None else gear_teeth
        K = len(mode_specs)
        B_tot = K * n_seeds

        X_pm1 = torch.tensor(ds["X_01"], dtype=torch.float32, device=device) * 2.0 - 1.0
        X_exp = X_pm1.unsqueeze(0).expand(B_tot, -1, -1)
        ks = torch.arange(1, n, dtype=torch.long, device=device)

        ang_true_n = (2.0 * math.pi * ks.float() / n) % (2.0 * math.pi)
        ang_target_g = (2.0 * math.pi * ks.float() / N_gear) % (2.0 * math.pi)
        psi_target_g = torch.stack([torch.cos(ang_target_g), torch.sin(ang_target_g)], dim=-1)  # (M, 2)
        psi_target_exp = psi_target_g.unsqueeze(0).expand(B_tot, -1, -1)

        # Build per-mode anchor masks & loss-component weight vectors (B_tot,)
        lab_masks = torch.zeros((B_tot, M), dtype=torch.float32, device=device)
        lab_counts = torch.zeros((B_tot,), dtype=torch.float32, device=device)
        w_dyadic = torch.zeros((B_tot,), dtype=torch.float32, device=device)
        w_shortcuts = torch.zeros((B_tot,), dtype=torch.float32, device=device)
        w_glv = torch.zeros((B_tot,), dtype=torch.float32, device=device)

        mode_splits: List[Tuple[List[int], List[int]]] = []
        for mi, (mname, lfrac) in enumerate(mode_specs):
            rng = random.Random(777 + ds["b"] * 19 + det_hash(mname) % 97)
            rest = list(range(1, M))
            rng.shuffle(rest)
            if lfrac <= 0.0:
                lab_list = [0]
                unlab_list = list(range(1, M))
            else:
                n_lab = max(4, int(round(lfrac * M)))
                lab_list = sorted([0] + rest[: n_lab - 1])
                unlab_list = sorted(rest[n_lab - 1 :])
            mode_splits.append((lab_list, unlab_list))

            s0, s1 = mi * n_seeds, (mi + 1) * n_seeds
            lab_t = torch.tensor(lab_list, dtype=torch.long, device=device)
            lab_masks[s0:s1, lab_t] = 1.0
            lab_counts[s0:s1] = float(len(lab_list))
            if mname in ("2a_dyadic", "2b_shortcuts", "2c_10pct", "2c_30pct", "2c_50pct", "2d_p_gear"):
                w_dyadic[s0:s1] = 1.0
            if mname in ("2b_shortcuts", "2c_10pct", "2c_30pct", "2c_50pct", "2d_p_gear"):
                w_shortcuts[s0:s1] = 1.0
                if ds["has_glv"] and (N_gear == n):
                    w_glv[s0:s1] = 1.0

        any_dyadic = bool((w_dyadic > 0).any().item())
        any_shortcuts = bool((w_shortcuts > 0).any().item())
        any_glv = bool((w_glv > 0).any().item())

        omega_g = torch.tensor(
            [math.cos(2.0 * math.pi / N_gear), math.sin(2.0 * math.pi / N_gear)],
            dtype=torch.float32, device=device,
        ).view(1, 1, 2)
        omega_n = torch.tensor(
            [math.cos(2.0 * math.pi / n), math.sin(2.0 * math.pi / n)],
            dtype=torch.float32, device=device,
        ).view(1, 2)
        eye = torch.tensor([1.0, 0.0], dtype=torch.float32, device=device).view(1, 1, 2)

        # ONE fused vectorized tensor for all dyadic wire strides (+2^j G, j >= 1)!
        dy_src_list, dy_dst_list, dy_rot_list, dy_wt_list = [], [], [], []
        stride = 2
        n_dy_strides = 0
        while stride < n // 2:
            cnt = M - stride
            if cnt > 0:
                src_s = torch.arange(0, cnt, dtype=torch.long, device=device)
                dy_src_list.append(src_s)
                dy_dst_list.append(src_s + stride)
                rot = torch.tensor(
                    [math.cos(2.0 * math.pi * stride / N_gear), math.sin(2.0 * math.pi * stride / N_gear)],
                    dtype=torch.float32, device=device,
                ).view(1, 2).expand(cnt, 2)
                dy_rot_list.append(rot)
                dy_wt_list.append(torch.full((cnt,), 1.0 / cnt, dtype=torch.float32, device=device))
                n_dy_strides += 1
            stride *= 2
        if n_dy_strides > 0:
            dy_src_all = torch.cat(dy_src_list, dim=0)
            dy_dst_all = torch.cat(dy_dst_list, dim=0)
            dy_rot_all = torch.cat(dy_rot_list, dim=0).unsqueeze(0)  # (1, L_dy, 2)
            dy_wt_all = (torch.cat(dy_wt_list, dim=0) / n_dy_strides).unsqueeze(0)  # (1, L_dy)
        else:
            any_dyadic = False

        dbl_idx = torch.tensor(ds["dbl_dst"], dtype=torch.long, device=device)
        lam_idx = torch.tensor(ds["lam_dst"], dtype=torch.long, device=device)
        lam2_idx = torch.tensor(ds["lam2_dst"], dtype=torch.long, device=device)
        neg_idx = torch.tensor(ds["neg_dst"], dtype=torch.long, device=device)
        sum_k = (ks.unsqueeze(1) + ks.unsqueeze(0)) % n

        # Batched MLP-256 parameters across all K * n_seeds models
        H = 256
        gen = torch.Generator(device=device)
        gen.manual_seed(80000 + ds["b"] * 31 + det_hash(f"{ds['family']}_{N_gear}_{K}") % 997)
        W1 = (torch.randn((B_tot, d, H), generator=gen, device=device) / math.sqrt(d)).requires_grad_(True)
        B1 = torch.zeros((B_tot, 1, H), device=device, requires_grad=True)
        W2 = (torch.randn((B_tot, H, H), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
        B2 = torch.zeros((B_tot, 1, H), device=device, requires_grad=True)
        W3 = (torch.randn((B_tot, H, H), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
        B3 = torch.zeros((B_tot, 1, H), device=device, requires_grad=True)
        Wa = (torch.randn((B_tot, H, 2), generator=gen, device=device) / math.sqrt(H)).requires_grad_(True)
        Ba = torch.zeros((B_tot, 1, 2), device=device, requires_grad=True)
        params = [W1, B1, W2, B2, W3, B3, Wa, Ba]

        lr = 3.5e-3
        opt = torch.optim.Adam(params, lr=lr, fused=use_fused)
        pg0 = opt.param_groups[0]

        def forward_gear() -> torch.Tensor:
            h = F.silu(torch.bmm(X_exp, W1) + B1)
            h = F.silu(torch.bmm(h, W2) + B2)
            h = F.silu(torch.bmm(h, W3) + B3)
            raw = torch.bmm(h, Wa) + Ba
            return F.normalize(raw, dim=-1, eps=1e-6)  # (B_tot, M, 2)

        pair_batch = min(1024, M * M)
        clip_norm = 5.0 * math.sqrt(float(K))

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = lr * (0.04 + 0.96 * cos_f)

            psi = forward_gear()  # (B_tot, M, 2)
            sq_sup = ((psi - psi_target_exp) ** 2).sum(dim=-1)  # (B_tot, M)
            loss_sup = (sq_sup * lab_masks).sum(dim=-1) / lab_counts  # (B_tot,)
            loss_step1 = ((psi[:, 1:] - cmul(psi[:, :-1], omega_g)) ** 2).sum(dim=-1).mean(dim=-1)
            loss_vec = 2.0 * loss_sup + 2.0 * loss_step1

            if any_dyadic:
                dy_err = ((psi[:, dy_dst_all] - cmul(psi[:, dy_src_all], dy_rot_all)) ** 2).sum(dim=-1)
                loss_dy = (dy_err * dy_wt_all).sum(dim=-1)
                loss_vec = loss_vec + w_dyadic * loss_dy

            if any_shortcuts:
                loss_dbl = ((psi[:, dbl_idx] - cmul(psi, psi)) ** 2).sum(dim=-1).mean(dim=-1)
                pi = torch.randint(0, M, (pair_batch,), device=device)
                pj = torch.randint(0, M, (pair_batch,), device=device)
                sk = sum_k[pi, pj]
                prod = cmul(psi[:, pi], psi[:, pj])
                target_sum = torch.where(
                    (sk == 0).view(1, -1, 1),
                    eye.expand(B_tot, pair_batch, 2),
                    psi[:, (sk - 1).clamp(min=0)],
                )
                loss_chord = ((target_sum - prod) ** 2).sum(dim=-1).mean(dim=-1)
                loss_vec = loss_vec + w_shortcuts * (1.0 * loss_chord + 0.5 * loss_dbl)

                if any_glv:
                    triple = cmul(cmul(psi, psi[:, lam_idx]), psi[:, lam2_idx])
                    loss_glv3 = ((triple - eye) ** 2).sum(dim=-1).mean(dim=-1)
                    psi_lam_sg = cpow_int(psi.detach(), ds["lam"])
                    loss_glv_dir = ((psi[:, lam_idx] - psi_lam_sg) ** 2).sum(dim=-1).mean(dim=-1)
                    loss_vec = loss_vec + w_glv * (0.5 * loss_glv3 + 0.25 * loss_glv_dir)

            loss = loss_vec.sum()
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(params, clip_norm)
            opt.step()

        # Per-Mode Closed-Loop Holonomy & Fourier Diagnostics on HELD-OUT Points
        r_vec = torch.arange(n, device=device, dtype=torch.float32)
        ang_mat = (2.0 * math.pi / n) * (r_vec.unsqueeze(1) * ks.float().unsqueeze(0))
        dft_cos, dft_sin = torch.cos(ang_mat), torch.sin(ang_mat)
        one_tooth_chord_n = abs(complex(math.cos(2.0 * math.pi / n) - 1.0, math.sin(2.0 * math.pi / n)))
        one_tooth_chord_g = abs(complex(math.cos(2.0 * math.pi / N_gear) - 1.0, math.sin(2.0 * math.pi / N_gear)))
        theo_exit_chord = abs(complex(math.cos(2.0 * math.pi * n / N_gear) - 1.0, math.sin(2.0 * math.pi * n / N_gear)))
        eye_1 = torch.tensor([1.0, 0.0], device=device).view(1, 2)

        out_by_mode: Dict[str, Dict[str, Any]] = {}
        with torch.no_grad():
            psi_all = forward_gear()  # (B_tot, M, 2)
            for mi, (mname, _) in enumerate(mode_specs):
                lab_list, unlab_list = mode_splits[mi]
                unlab_idx = torch.tensor(unlab_list, dtype=torch.long, device=device)
                unlab_p1 = torch.tensor([i for i in unlab_list if i < M - 1], dtype=torch.long, device=device)

                g_eval = torch.Generator(device=device)
                g_eval.manual_seed(9999 + ds["b"])
                ri = unlab_idx[torch.randint(0, len(unlab_list), (4096,), generator=g_eval, device=device)]
                rj = torch.randint(0, M, (4096,), generator=g_eval, device=device)
                rsk = sum_k[ri, rj]
                valid_c = rsk > 0
                ri, rj, rk = ri[valid_c], rj[valid_c], (rsk[valid_c] - 1)
                raw_sum = (ri + 1) + (rj + 1)
                mask_nowrap = raw_sum < n
                mask_wrap = raw_sum > n

                seed_stats: List[Dict[str, Any]] = []
                for s_loc in range(n_seeds):
                    p0 = psi_all[mi * n_seeds + s_loc]  # (M, 2)
                    pred_ang = torch.atan2(p0[:, 1], p0[:, 0]) % (2.0 * math.pi)
                    ang_diff = torch.abs(pred_ang - ang_true_n)
                    ang_diff = torch.minimum(ang_diff, 2.0 * math.pi - ang_diff)
                    pred_k = torch.round(pred_ang * n / (2.0 * math.pi)).long() % n
                    exact_k = (pred_k == ks).float()
                    lsb_acc = ((pred_k & 1) == (ks & 1)).float()

                    step_ratio = cmul(p0[unlab_p1 + 1], cconj(p0[unlab_p1]))
                    slip_1_n = torch.linalg.norm(step_ratio - omega_n, dim=-1).mean().item()
                    slip_1_g = torch.linalg.norm(step_ratio - omega_g.view(1, 2), dim=-1).mean().item()

                    all_step_ratio = cmul(p0[1:], cconj(p0[:-1]))
                    step_dtheta = torch.atan2(all_step_ratio[:, 1], all_step_ratio[:, 0])
                    tooth_vel_n = (step_dtheta.mean().item()) * n / (2.0 * math.pi)
                    est_exit_rad = step_dtheta.sum().item() * (n / max(1, M - 1))
                    emp_exit_drift_chord = abs(complex(math.cos(est_exit_rad) - 1.0, math.sin(est_exit_rad)))
                    emp_exit_winding_rev = est_exit_rad / (2.0 * math.pi)

                    tri = cmul(cmul(p0[ri], p0[rj]), cconj(p0[rk]))
                    tri_err = torch.linalg.norm(tri - eye_1, dim=-1)
                    holo_chord = tri_err.mean().item()
                    holo_chord_nowrap = tri_err[mask_nowrap].mean().item() if mask_nowrap.any() else 0.0
                    holo_chord_wrap = tri_err[mask_wrap].mean().item() if mask_wrap.any() else 0.0

                    holo_glv3 = holo_neg = holo_glv6_step = holo_glv6_loop = None
                    if ds["has_glv"]:
                        u = unlab_idx
                        u1, u2 = lam_idx[u], lam2_idx[u]
                        un0 = neg_idx[u]
                        un1, un2 = lam_idx[un0], lam2_idx[un0]
                        f0, f1, f2 = p0[u], p0[u1], p0[u2]
                        fn0, fn1, fn2 = p0[un0], p0[un1], p0[un2]
                        lam_i = ds["lam"]
                        holo_glv3 = torch.linalg.norm(cmul(cmul(f0, f1), f2) - eye_1, dim=-1).mean().item()
                        holo_neg = torch.linalg.norm(cmul(f0, fn0) - eye_1, dim=-1).mean().item()
                        e1 = cmul(f1, cconj(cpow_int(f0, lam_i)))
                        e2 = cmul(f2, cconj(cpow_int(f1, lam_i)))
                        e3 = cmul(fn0, cpow_int(f2, lam_i))
                        e4 = cmul(fn1, cconj(cpow_int(fn0, lam_i)))
                        e5 = cmul(fn2, cconj(cpow_int(fn1, lam_i)))
                        e6 = cmul(f0, cpow_int(fn2, lam_i))
                        holo_glv6_step = sum(torch.linalg.norm(e - eye_1, dim=-1).mean().item() for e in (e1, e2, e3, e4, e5, e6)) / 6.0
                        loop_prod = cmul(cmul(cmul(e1, e2), cmul(e3, e4)), cmul(e5, e6))
                        holo_glv6_loop = torch.linalg.norm(loop_prod - eye_1, dim=-1).mean().item()

                    re_s = (dft_cos @ p0[:, 0] + dft_sin @ p0[:, 1]) / M
                    im_s = (dft_cos @ p0[:, 1] - dft_sin @ p0[:, 0]) / M
                    mag = torch.sqrt(re_s * re_s + im_s * im_s)
                    f0_val, f1_val = mag[0].item(), mag[1].item()
                    max_nz_r = int(mag[1:].argmax().item()) + 1
                    max_nz_v = mag[max_nz_r].item()

                    seed_stats.append({
                        "unlab_exact_k": exact_k[unlab_idx].mean().item(),
                        "unlab_lsb": lsb_acc[unlab_idx].mean().item(),
                        "unlab_mae_deg": math.degrees(ang_diff[unlab_idx].mean().item()),
                        "slip_1step_n": slip_1_n,
                        "slip_1step_g": slip_1_g,
                        "slip_1step_norm_n": slip_1_n / max(1e-8, one_tooth_chord_n),
                        "slip_1step_norm_g": slip_1_g / max(1e-8, one_tooth_chord_g),
                        "tooth_vel_n": tooth_vel_n,
                        "emp_exit_winding_rev": emp_exit_winding_rev,
                        "emp_exit_drift_chord": emp_exit_drift_chord,
                        "holo_chord": holo_chord,
                        "holo_chord_nowrap": holo_chord_nowrap,
                        "holo_chord_wrap": holo_chord_wrap,
                        "holo_glv3": holo_glv3,
                        "holo_neg": holo_neg,
                        "holo_glv6_step": holo_glv6_step,
                        "holo_glv6_loop": holo_glv6_loop,
                        "F0_const": f0_val,
                        "F1_true": f1_val,
                        "F_max_r": max_nz_r,
                        "F_max_val": max_nz_v,
                    })

                def mean_of(key: str) -> Optional[float]:
                    vals = [m[key] for m in seed_stats if m[key] is not None]
                    return round(sum(vals) / len(vals), 5) if vals else None

                best_s = max(seed_stats, key=lambda m: m["F1_true"])
                out_by_mode[mname] = {
                    "mode": mname, "n": n, "gear_teeth": N_gear,
                    "teeth_mismatch": n - N_gear,
                    "theo_exit_drift_chord": round(theo_exit_chord, 5),
                    "n_labeled": len(lab_list), "n_unlabeled": len(unlab_list),
                    "unlab_exact_k_mean": mean_of("unlab_exact_k"),
                    "unlab_exact_k_best": round(max(m["unlab_exact_k"] for m in seed_stats), 5),
                    "unlab_lsb_mean": mean_of("unlab_lsb"),
                    "unlab_mae_deg_mean": mean_of("unlab_mae_deg"),
                    "slip_1step_n": mean_of("slip_1step_n"),
                    "slip_1step_g": mean_of("slip_1step_g"),
                    "slip_1step_norm_n": mean_of("slip_1step_norm_n"),
                    "slip_1step_norm_g": mean_of("slip_1step_norm_g"),
                    "tooth_vel_n": mean_of("tooth_vel_n"),
                    "emp_exit_winding_rev": mean_of("emp_exit_winding_rev"),
                    "emp_exit_drift_chord": mean_of("emp_exit_drift_chord"),
                    "holo_chord": mean_of("holo_chord"),
                    "holo_chord_nowrap": mean_of("holo_chord_nowrap"),
                    "holo_chord_wrap": mean_of("holo_chord_wrap"),
                    "holo_glv3": mean_of("holo_glv3"),
                    "holo_neg": mean_of("holo_neg"),
                    "holo_glv6_step": mean_of("holo_glv6_step"),
                    "holo_glv6_loop": mean_of("holo_glv6_loop"),
                    "F0_const": mean_of("F0_const"),
                    "F1_true": mean_of("F1_true"),
                    "F1_best": round(best_s["F1_true"], 5),
                    "best_F_max_r": best_s["F_max_r"],
                    "best_F_max_val": round(best_s["F_max_val"], 5),
                }
        return out_by_mode

    exp2_fams = ["prime", "anom", "aff_full", "aff_shift", "rand_perm"]
    exp2_bs = [7, 8, 9] if fast_mode else [7, 8, 9, 10]
    exp2_steps = 800 if fast_mode else 1200
    n_seeds_e2 = 2 if fast_mode else 3
    exp2_modes = [
        ("2a_local", 0.0),
        ("2a_dyadic", 0.0),
        ("2b_shortcuts", 0.0),
        ("2c_10pct", 0.10),
        ("2c_30pct", 0.30),
        ("2c_50pct", 0.50),
    ]

    for fam in exp2_fams:
        results["exp2_red_gear"].setdefault(fam, {})
        changed_e2 = False
        for b in exp2_bs:
            if str(b) in results["exp2_red_gear"][fam] and len(results["exp2_red_gear"][fam][str(b)]) == len(exp2_modes):
                continue
            ds = make_family_dataset(fam, b, curves)
            b_dict = run_red_gear_multimode_batched(ds, exp2_modes, gear_teeth=ds["n"], n_seeds=n_seeds_e2, steps=exp2_steps)
            results["exp2_red_gear"][fam][str(b)] = b_dict
            changed_e2 = True
            for mname, _ in exp2_modes:
                res = b_dict[mname]
                glv6_str = f"{res['holo_glv6_loop']:.3f}" if res["holo_glv6_loop"] is not None else "  N/A"
                print(
                    f"  [Exp2 {fam:9s} b={b:2d} {mname:12s}] "
                    f"k={res['unlab_exact_k_mean']:.3f} mae={res['unlab_mae_deg_mean']:5.1f}° "
                    f"vel={res['tooth_vel_n']:+.3f} s1={res['slip_1step_n']:.4f}(x{res['slip_1step_norm_n']:.2f}) "
                    f"chord={res['holo_chord']:.3f} glv6={glv6_str} "
                    f"F0={res['F0_const']:.2f} F1={res['F1_true']:.2f} | dt={time.time()-t0:.1f}s",
                    flush=True,
                )
        if changed_e2:
            save_results()

    # Exp 2d — Wrong-Gear-Size Mismatch (p-tooth gear vs n-tooth wire!)
    print("\n  --- Exp 2d: Wrong-Gear-Size Mismatch (p-tooth vs. n-tooth) ---", flush=True)
    for b in exp2_bs:
        if str(b) in results["exp2_wrong_gear_mismatch"] and len(results["exp2_wrong_gear_mismatch"][str(b)]) == 7:
            continue
        b_mis: Dict[str, Any] = {}
        cp = curves["prime"][b]
        for fam, teeth_override, tag in [
            ("prime", cp.p, "prime_p_gear"),
            ("prime", cp.n, "prime_n_gear"),
            ("anom", curves["anom"][b].p, "anom_p_eq_n_gear"),
            ("aff_shift", cp.p, "aff_shift_matched_p"),
            ("aff_shift", cp.n, "aff_shift_mismatched_nprime"),
            ("aff_full", cp.p, "aff_full_matched_p"),
            ("aff_full", cp.n, "aff_full_mismatched_nprime"),
        ]:
            ds = make_family_dataset(fam, b, curves)
            res = run_red_gear_multimode_batched(
                ds, [("2d_p_gear", 0.50)], gear_teeth=teeth_override, n_seeds=n_seeds_e2, steps=exp2_steps
            )["2d_p_gear"]
            b_mis[tag] = res
            print(
                f"  [Exp2d b={b:2d} {tag:27s}] n={ds['n']:3d} gear={teeth_override:3d} (Δ={ds['n']-teeth_override:+3d}) | "
                f"theo_drift={res['theo_exit_drift_chord']:.3f} emp_wind={res['emp_exit_winding_rev']:+.3f}rev "
                f"s1_g={res['slip_1step_g']:.4f} nw/w={res['holo_chord_nowrap']:.3f}/{res['holo_chord_wrap']:.3f} "
                f"k={res['unlab_exact_k_mean']:.3f} F1={res['F1_true']:.2f} | dt={time.time()-t0:.1f}s",
                flush=True,
            )
        results["exp2_wrong_gear_mismatch"][str(b)] = b_mis
        save_results()

    # =========================================================================
    # EXP 3 — "KEEP YOUR HANDS ON THE WIRE" (Smooth-Cooling Penalty Sweeps)
    # =========================================================================
    print("\n" + "=" * 78, flush=True)
    print("EXP 3 — KEEP YOUR HANDS ON THE WIRE (Smooth-Cooling Regularizer Sweeps)", flush=True)
    print("=" * 78, flush=True)

    gammas = [0.0, 0.05, 0.2, 0.5, 1.0, 2.5, 5.0]
    n_g = len(gammas)

    def run_exp3_resmlp_sweep(
        ds: Dict[str, Any],
        tr_idx: List[int],
        te_idx: List[int],
        reg_mode: str,  # "wire_amp" or "res_lock"
        n_seeds: int = 3,
        steps: int = 1000,
        width: int = 192,
        depth: int = 4,
    ) -> Dict[str, Any]:
        """Batches ALL (n_gammas * n_seeds) models simultaneously on GPU!"""
        B_tot = n_g * n_seeds
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
        X_pm1 = X_all * 2.0 - 1.0
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        tr_t = torch.tensor(tr_idx, dtype=torch.long, device=device)
        te_t = torch.tensor(te_idx, dtype=torch.long, device=device)
        d_in = ds["d"]

        gamma_vec = torch.tensor(
            [g for g in gammas for _ in range(n_seeds)],
            dtype=torch.float32, device=device,
        )  # (B_tot,)

        # Identical init across gammas for each seed!
        gen = torch.Generator(device=device)
        gen.manual_seed(60000 + det_hash(f"{ds['family']}_{ds['b']}_{reg_mode}") % 997)
        Ws, Bs = [], []
        for ell in range(depth):
            din = d_in if ell == 0 else width
            W0 = torch.randn((n_seeds, din, width), generator=gen, device=device) / math.sqrt(din)
            W = W0.repeat(n_g, 1, 1).detach().clone().requires_grad_(True)
            B = torch.zeros((B_tot, 1, width), device=device, requires_grad=True)
            Ws.append(W)
            Bs.append(B)
        W_o0 = torch.randn((n_seeds, width, 1), generator=gen, device=device) / math.sqrt(width)
        W_out = W_o0.repeat(n_g, 1, 1).detach().clone().requires_grad_(True)
        B_out = torch.zeros((B_tot, 1, 1), device=device, requires_grad=True)
        params = Ws + Bs + [W_out, B_out]

        opt = torch.optim.AdamW(params, lr=3e-3, weight_decay=1e-4, fused=use_fused)
        pg0 = opt.param_groups[0]
        X_all_exp = X_pm1.unsqueeze(0).expand(B_tot, -1, -1)
        y_tr_exp = y_all[tr_t].unsqueeze(0).expand(B_tot, -1)

        # Precompute Layer-0 normalized +G jump & resonance
        x0_diff = X_pm1[1:] - X_pm1[:-1]
        x0_std = X_pm1.std(dim=0, keepdim=True).clamp(min=1e-4)
        d0_norm = torch.sqrt(((x0_diff / x0_std) ** 2).mean(dim=-1))  # (M-1,)
        x0_c1 = X_pm1[:-1] - X_pm1[:-1].mean(dim=0, keepdim=True)
        x0_c2 = X_pm1[1:] - X_pm1[1:].mean(dim=0, keepdim=True)
        r0_vec = (x0_c1 * x0_c2).mean(dim=0) / (
            torch.sqrt((x0_c1 * x0_c1).mean(dim=0) * (x0_c2 * x0_c2).mean(dim=0)).clamp(min=1e-6)
        )
        R0_mean = r0_vec.abs().mean().item()

        def forward_all() -> Tuple[List[torch.Tensor], torch.Tensor]:
            hs = []
            h = F.silu(torch.bmm(X_all_exp, Ws[0]) + Bs[0])
            h = (h - h.mean(dim=-1, keepdim=True)) / (h.std(dim=-1, keepdim=True) + 1e-5)
            hs.append(h)
            for ell in range(1, depth):
                dh = F.silu(torch.bmm(h, Ws[ell]) + Bs[ell])
                h = h + 0.5 * dh
                h = (h - h.mean(dim=-1, keepdim=True)) / (h.std(dim=-1, keepdim=True) + 1e-5)
                hs.append(h)
            logits = (torch.bmm(h, W_out) + B_out).squeeze(-1)
            return hs, logits

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = 3e-3 * (0.05 + 0.95 * cos_f)

            hs, logits = forward_all()
            bce_per_model = F.binary_cross_entropy_with_logits(
                logits[:, tr_t], y_tr_exp, reduction="none"
            ).mean(dim=-1)  # (B_tot,)

            reg_per_model = torch.zeros(B_tot, device=device)
            if reg_mode == "wire_amp":
                # Penalize wild layer-to-layer +G vibration amplification & hidden Dirichlet roughness
                prev_d = d0_norm.unsqueeze(0).expand(B_tot, -1)  # (B_tot, M-1)
                for ell, h in enumerate(hs):
                    h_std = h.std(dim=1, keepdim=True).clamp(min=1e-3)
                    dh_step = (h[:, 1:, :] - h[:, :-1, :]) / h_std
                    cur_d = torch.sqrt((dh_step ** 2).mean(dim=-1) + 1e-6)  # (B_tot, M-1)
                    amp_pen = F.relu(cur_d - prev_d).pow(2).mean(dim=-1)
                    # Also smooth wire-contact Dirichlet energy on inner layers 0..depth-2
                    dir_pen = (dh_step ** 2).mean(dim=(1, 2)) * (0.5 if ell < depth - 1 else 0.0)
                    reg_per_model = reg_per_model + (amp_pen + dir_pen) / depth
                    prev_d = cur_d.detach()
            elif reg_mode == "res_lock":
                # Penalize chaotic 50/50 static (1 - r^2) + sudden layer-to-layer teleport jumps > 0.25
                prev_R = torch.full((B_tot,), R0_mean, device=device)
                for h in hs:
                    h1 = h[:, :-1, :] - h[:, :-1, :].mean(dim=1, keepdim=True)
                    h2 = h[:, 1:, :] - h[:, 1:, :].mean(dim=1, keepdim=True)
                    num = (h1 * h2).mean(dim=1)
                    den = torch.sqrt((h1 * h1).mean(dim=1) * (h2 * h2).mean(dim=1) + 1e-6)
                    r = (num / den).clamp(-1.0, 1.0)  # (B_tot, W)
                    anti_static = (1.0 - r * r).mean(dim=-1)
                    cur_R = r.abs().mean(dim=-1)
                    jump_pen = F.relu(cur_R - prev_R - 0.25).pow(2)
                    reg_per_model = reg_per_model + (anti_static + 2.0 * jump_pen) / depth
                    prev_R = cur_R
            else:
                raise ValueError(reg_mode)

            # Sum across independent models (zero cross-model gradient coupling!)
            loss = (bce_per_model + gamma_vec * reg_per_model).sum()
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        # Evaluate each gamma
        with torch.no_grad():
            hs, logits = forward_all()
            preds = (logits >= 0.0).float()
            tr_accs = (preds[:, tr_t] == y_all[tr_t].unsqueeze(0)).float().mean(dim=-1)
            te_accs = (preds[:, te_t] == y_all[te_t].unsqueeze(0)).float().mean(dim=-1)
            src_te, dst_te = get_shift_eval_pairs(ds, te_idx, "+G")

            by_gamma: List[Dict[str, Any]] = []
            for gi, gval in enumerate(gammas):
                s0, s1 = gi * n_seeds, (gi + 1) * n_seeds
                tr_m = tr_accs[s0:s1].mean().item()
                te_m = te_accs[s0:s1].mean().item()
                # Held-out hidden resonance & output resonance & normalized wire Dirichlet energy
                r_alt_last, r_corr_mean_body, out_ralt, wire_energy_body = [], [], [], []
                for s in range(s0, s1):
                    # Body mean R_corr and Dirichlet energy
                    eb_vals, rc_vals = [], []
                    for ell in range(depth):
                        h = hs[ell][s]
                        med = h.median(dim=0, keepdim=True).values
                        b_h = (h >= med).float()
                        st, _, _ = compute_layer_vibration_stats(b_h[src_te], b_h[dst_te], h[src_te], h[dst_te])
                        rc_vals.append(st["R_mean_cont_corr"])
                        if ell == depth - 1:
                            r_alt_last.append(st["R_max_alt"])
                        h_std = h.std(dim=0, keepdim=True).clamp(min=1e-4)
                        eb_vals.append((((h[dst_te] - h[src_te]) / h_std) ** 2).mean().item() * 0.5)
                    r_corr_mean_body.append(sum(rc_vals) / len(rc_vals))
                    wire_energy_body.append(sum(eb_vals) / len(eb_vals))
                    st_o, _, _ = compute_layer_vibration_stats(preds[s, src_te].unsqueeze(-1), preds[s, dst_te].unsqueeze(-1))
                    out_ralt.append(st_o["R_max_alt"])

                by_gamma.append({
                    "gamma": gval,
                    "train_acc": round(tr_m, 4),
                    "test_acc": round(te_m, 4),
                    "last_layer_R_max_alt": round(sum(r_alt_last) / n_seeds, 4),
                    "body_R_mean_cont_corr": round(sum(r_corr_mean_body) / n_seeds, 4),
                    "body_wire_dirichlet": round(sum(wire_energy_body) / n_seeds, 4),
                    "out_R_alt_heldout": round(sum(out_ralt) / n_seeds, 4),
                })
            return {"reg_mode": reg_mode, "sweep": by_gamma}

    def run_exp3_difflogic_sweep(
        ds: Dict[str, Any],
        tr_idx: List[int],
        te_idx: List[int],
        n_seeds: int = 3,
        steps: int = 800,
        depth: int = 6,
        width: int = 128,
    ) -> Dict[str, Any]:
        """Batched DiffLogicNet smooth-cooling sweep across all 7 gammas simultaneously."""
        B_tot = n_g * n_seeds
        X_all = torch.tensor(ds["X_01"], dtype=torch.float32, device=device)
        y_all = torch.tensor(ds["y"], dtype=torch.float32, device=device)
        tr_t = torch.tensor(tr_idx, dtype=torch.long, device=device)
        te_t = torch.tensor(te_idx, dtype=torch.long, device=device)
        d_in = ds["d"]

        gamma_vec = torch.tensor(
            [g for g in gammas for _ in range(n_seeds)],
            dtype=torch.float32, device=device,
        )
        wiring = make_difflogic_wiring(d_in, width, depth, seed=71000 + det_hash(f"{ds['family']}_{ds['b']}") % 997)
        gen = torch.Generator(device=device)
        gen.manual_seed(72000 + det_hash(f"{ds['family']}_{ds['b']}") % 997)
        g0 = torch.randn((depth, n_seeds, width, 16), generator=gen, device=device) * 0.5
        gate_logits = g0.repeat(1, n_g, 1, 1).detach().clone().requires_grad_(True)

        opt = torch.optim.Adam([gate_logits], lr=0.05, fused=use_fused)
        pg0 = opt.param_groups[0]
        X_all_exp = X_all.unsqueeze(0).expand(B_tot, -1, -1)
        y_tr_exp = y_all[tr_t].unsqueeze(0).expand(B_tot, -1)
        ste_start = int(steps * 0.85)
        tau_out = max(1.0, math.sqrt(width / 4.0))
        hw = width // 2

        for step in range(steps):
            cos_f = 0.5 * (1.0 + math.cos(math.pi * step / steps))
            pg0["lr"] = 0.05 * (0.1 + 0.9 * cos_f)
            frac = step / max(1, ste_start - 1)
            tau = 1.0 * (0.15 ** min(1.0, frac))
            probs = F.softmax(gate_logits / tau, dim=-1)
            if step >= ste_start:
                hard_oh = F.one_hot(gate_logits.argmax(dim=-1), num_classes=16).float()
                probs = hard_oh + (probs - probs.detach())
            all_coef = torch.matmul(probs, C_GATE)

            h = X_all_exp
            reg_per_model = torch.zeros(B_tot, device=device)
            for ell in range(depth):
                ia, ib = wiring[ell]
                a, b_in = h[:, :, ia], h[:, :, ib]
                coef = all_coef[ell]
                h = (
                    coef[:, :, 0].unsqueeze(1)
                    + coef[:, :, 1].unsqueeze(1) * a
                    + coef[:, :, 2].unsqueeze(1) * b_in
                    + coef[:, :, 3].unsqueeze(1) * (a * b_in)
                )
                # Anti-static correlation lock on soft probabilities along +G wire
                h1 = h[:, :-1, :] - h[:, :-1, :].mean(dim=1, keepdim=True)
                h2 = h[:, 1:, :] - h[:, 1:, :].mean(dim=1, keepdim=True)
                num = (h1 * h2).mean(dim=1)
                den = torch.sqrt((h1 * h1).mean(dim=1) * (h2 * h2).mean(dim=1) + 1e-4)
                r = (num / den).clamp(-1.0, 1.0)
                reg_per_model = reg_per_model + (1.0 - r * r).mean(dim=-1) / depth

            out_logit = (h[:, tr_t, hw:].sum(dim=-1) - h[:, tr_t, :hw].sum(dim=-1)) / tau_out
            bce_per_model = F.binary_cross_entropy_with_logits(out_logit, y_tr_exp, reduction="none").mean(dim=-1)
            loss = (bce_per_model + gamma_vec * reg_per_model).sum()
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        # Hard-argmax discrete evaluation
        with torch.no_grad():
            h = X_all_exp.float()
            for ell in range(depth):
                ia, ib = wiring[ell]
                a, b_in = h[:, :, ia], h[:, :, ib]
                gids = gate_logits[ell].argmax(dim=-1)
                coef = C_GATE[gids]
                h = (
                    coef[:, :, 0].unsqueeze(1)
                    + coef[:, :, 1].unsqueeze(1) * a
                    + coef[:, :, 2].unsqueeze(1) * b_in
                    + coef[:, :, 3].unsqueeze(1) * (a * b_in)
                ).round()
            preds = (h[:, :, hw:].sum(dim=-1) >= h[:, :, :hw].sum(dim=-1)).float()
            tr_accs = (preds[:, tr_t] == y_all[tr_t].unsqueeze(0)).float().mean(dim=-1)
            te_accs = (preds[:, te_t] == y_all[te_t].unsqueeze(0)).float().mean(dim=-1)
            src_te, dst_te = get_shift_eval_pairs(ds, te_idx, "+G")

            by_gamma = []
            for gi, gval in enumerate(gammas):
                s0, s1 = gi * n_seeds, (gi + 1) * n_seeds
                ra_last, rc_last, active_last, out_ra = [], [], [], []
                for s in range(s0, s1):
                    st, _, _ = compute_layer_vibration_stats(h[s, src_te], h[s, dst_te])
                    ra_last.append(st["R_max_alt"])
                    rc_last.append(st["R_mean_corr"])
                    active_last.append(st["active_frac"])
                    sto, _, _ = compute_layer_vibration_stats(preds[s, src_te].unsqueeze(-1), preds[s, dst_te].unsqueeze(-1))
                    out_ra.append(sto["R_max_alt"])
                by_gamma.append({
                    "gamma": gval,
                    "train_acc": round(tr_accs[s0:s1].mean().item(), 4),
                    "test_acc": round(te_accs[s0:s1].mean().item(), 4),
                    "last_R_max_alt": round(sum(ra_last) / n_seeds, 4),
                    "last_R_mean_corr": round(sum(rc_last) / n_seeds, 4),
                    "last_active_frac": round(sum(active_last) / n_seeds, 4),
                    "out_R_alt_heldout": round(sum(out_ra) / n_seeds, 4),
                })
            return {"reg_mode": "res_lock_difflogic", "sweep": by_gamma}

    exp3_bs = [8, 9]
    exp3_steps = 600 if fast_mode else 1000
    exp3_dl_steps = 500 if fast_mode else 800
    n_seeds_e3 = 2 if fast_mode else 3

    for fam in exp1_fams:
        results["exp3_hands_on_wire"]["resmlp"][fam] = {}
        results["exp3_hands_on_wire"]["difflogic"][fam] = {}
        for b in exp3_bs:
            ds = make_family_dataset(fam, b, curves)
            tr_idx, te_idx = make_split_indices(ds["M"], ds["x_groups"], ds["has_twins"], 0.8, seed=300 + b)

            sw_amp = run_exp3_resmlp_sweep(ds, tr_idx, te_idx, "wire_amp", n_seeds=n_seeds_e3, steps=exp3_steps)
            sw_res = run_exp3_resmlp_sweep(ds, tr_idx, te_idx, "res_lock", n_seeds=n_seeds_e3, steps=exp3_steps)
            sw_dl = run_exp3_difflogic_sweep(ds, tr_idx, te_idx, n_seeds=n_seeds_e3, steps=exp3_dl_steps)
            results["exp3_hands_on_wire"]["resmlp"][fam][str(b)] = {
                "wire_amp": sw_amp,
                "res_lock": sw_res,
            }
            results["exp3_hands_on_wire"]["difflogic"][fam][str(b)] = sw_dl

            amp_str = " ".join(f"{x['gamma']}:{x['train_acc']:.2f}/{x['test_acc']:.2f}" for x in sw_amp["sweep"][::2])
            res_str = " ".join(f"{x['gamma']}:{x['train_acc']:.2f}/{x['test_acc']:.2f}" for x in sw_res["sweep"][::2])
            print(
                f"  [Exp3 {fam:9s} b={b}] WireAmp(tr/te): {amp_str} | ResLock(tr/te): {res_str} | dt={time.time()-t0:.1f}s",
                flush=True,
            )
        save_results()

    # =========================================================================
    # EXP 4 — AUTOMATED COMPASS-TEST SCORECARD (b = 9 Head-to-Head + b = 10)
    # =========================================================================
    print("\n" + "=" * 78, flush=True)
    print("EXP 4 — AUTOMATED COMPASS-TEST SCORECARD (b = 9 Head-to-Head n=397)", flush=True)
    print("=" * 78, flush=True)

    b9 = "9"
    scorecard: Dict[str, Any] = {"head_to_head_b9": {}, "verdicts": {}}
    for fam in exp1_fams:
        dl9 = results["exp1_vibrating_wire"]["difflogic"][fam][b9]
        mlp9 = results["exp1_vibrating_wire"]["resmlp"][fam][b9]
        g2a = results["exp2_red_gear"][fam][b9]["2a_local"]
        g2b = results["exp2_red_gear"][fam][b9]["2b_shortcuts"]
        g2c50 = results["exp2_red_gear"][fam][b9]["2c_50pct"]
        e3_amp = results["exp3_hands_on_wire"]["resmlp"][fam][b9]["wire_amp"]["sweep"]
        e3_res = results["exp3_hands_on_wire"]["resmlp"][fam][b9]["res_lock"]["sweep"]

        scorecard["head_to_head_b9"][fam] = {
            "dl_test_acc": dl9["test_acc_mean"],
            "dl_plusG_L0_to_L6_R_alt": [L["R_max_alt"] for L in dl9["shifts"]["+G"]["heldout_layers"]],
            "dl_plusG_out_R_alt": dl9["shifts"]["+G"]["out_R_alt_heldout"],
            "dl_lamP_L0_R_corr": dl9["shifts"]["lamP"]["heldout_layers"][0]["R_max_corr"],
            "dl_cool_xor_share": dl9["gate_cooling_attribution_plusG"]["pos_cooling_mass_alt_share"]["linear_xor"],
            "dl_cool_nl_share": dl9["gate_cooling_attribution_plusG"]["pos_cooling_mass_alt_share"]["nonlinear"],
            "mlp_test_acc": mlp9["test_acc_mean"],
            "mlp_plusG_L0_to_L4_R_alt": [L["R_max_alt"] for L in mlp9["shifts"]["+G"]["heldout_layers"]],
            "mlp_plusG_out_R_alt": mlp9["shifts"]["+G"]["out_R_alt_heldout"],
            "gear_2a_F1": g2a["F1_true"],
            "gear_2a_F0": g2a["F0_const"],
            "gear_2a_vel": g2a["tooth_vel_n"],
            "gear_2b_F1": g2b["F1_true"],
            "gear_2b_chord": g2b["holo_chord"],
            "gear_2b_glv6": g2b["holo_glv6_loop"],
            "gear_2c50_k": g2c50["unlab_exact_k_mean"],
            "gear_2c50_F1": g2c50["F1_true"],
            "gear_2c50_chord": g2c50["holo_chord"],
            "gear_2c50_glv6": g2c50["holo_glv6_loop"],
            "exp3_amp_g0_tr_te": [e3_amp[0]["train_acc"], e3_amp[0]["test_acc"]],
            "exp3_amp_g5_tr_te": [e3_amp[-1]["train_acc"], e3_amp[-1]["test_acc"]],
            "exp3_res_g0_tr_te": [e3_res[0]["train_acc"], e3_res[0]["test_acc"]],
            "exp3_res_g5_tr_te": [e3_res[-1]["train_acc"], e3_res[-1]["test_acc"]],
        }
        s9 = scorecard["head_to_head_b9"][fam]
        print(
            f"  [b=9 {fam:9s}] MLP te={s9['mlp_test_acc']:.3f} outR={s9['mlp_plusG_out_R_alt']:.2f} | "
            f"DL te={s9['dl_test_acc']:.3f} outR={s9['dl_plusG_out_R_alt']:.2f} | "
            f"Gear50 k={s9['gear_2c50_k']:.3f} F1={s9['gear_2c50_F1']:.2f} chord={s9['gear_2c50_chord']:.3f} | "
            f"E3_Res(g=5) tr/te={s9['exp3_res_g5_tr_te'][0]:.2f}/{s9['exp3_res_g5_tr_te'][1]:.2f}",
            flush=True,
        )

    results["exp4_compass_scorecard"] = scorecard
    results["meta"]["timestamp_end"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
    results["meta"]["total_elapsed_sec"] = round(prior_elapsed + (time.time() - t0), 2)
    save_results()
    print(f"\n[DONE] Saved complete results to {output_path}! Total elapsed: {results['meta']['total_elapsed_sec']:.1f}s", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="RhoFloor Sketch 12: Vibrating Wire & Red-Marked Gear Microscope")
    parser.add_argument("--verify-only", action="store_true", help="Pure-Python math/curve/holonomy verification only")
    parser.add_argument("--fast", action="store_true", help="Shorter step counts for quick check")
    parser.add_argument("--resume", type=str, default=None, help="Checkpoint JSON path to resume from")
    parser.add_argument("--output", type=str, default="results.json", help="Output JSON path")
    args = parser.parse_args()

    curves = build_all_curves()
    if args.verify_only:
        verify_all_math(curves)
        return

    run_gpu_experiments(curves, output_path=args.output, resume_path=args.resume, fast_mode=args.fast)


if __name__ == "__main__":
    main()
