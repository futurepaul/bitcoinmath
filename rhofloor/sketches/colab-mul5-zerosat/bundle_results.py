#!/usr/bin/env python3
"""
Wave 33A / Sketch 38 — Bundle compact verified results.json (< 500 KB).
Merges exp1, exp2 (+ extra16 Tier-4 + pure_anf_v3), exp3, and exp4 into one self-contained results.json.
"""

from __future__ import annotations

import json
import os
import sys


def build_rref9(h1: int, h2: int):
    rr = {}
    for eq in (h1, h2):
        x = eq
        while x:
            p = (x & -x).bit_length() - 1
            b = rr.get(p)
            if b is None:
                for q, brow in rr.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(rr.keys()):
                    if (rr[q] >> p) & 1:
                        rr[q] ^= x
                rr[p] = x
                break
            x ^= b
    return rr, [i for i in range(9) if i not in rr]


def proj_codim2(l_9: int, rr, fv) -> int:
    pos = {v: i for i, v in enumerate(fv)}
    out = 0
    for v in range(9):
        if not ((l_9 >> v) & 1):
            continue
        if v in pos:
            out ^= 1 << pos[v]
        else:
            rem = rr[v] ^ (1 << v)
            while rem:
                lsb = rem & -rem
                fvi = lsb.bit_length() - 1
                rem ^= lsb
                out ^= 1 << pos[fvi]
    return out


def gf2_mat_mul(A, B, n):
    out = [0] * n
    for i in range(n):
        row = A[i]
        acc = 0
        t = row
        while t:
            lsb = t & -t
            acc ^= B[lsb.bit_length() - 1]
            t ^= lsb
        out[i] = acc
    return out


def gf2_transpose(M, n):
    out = [0] * n
    for i in range(n):
        row = M[i]
        for j in range(n):
            if (row >> j) & 1:
                out[j] |= 1 << i
    return out


def gf2_mat_mul_vec(M, v):
    out = 0
    for i, row in enumerate(M):
        if (row & v).bit_count() & 1:
            out |= 1 << i
    return out


def main() -> None:
    out_dir = sys.argv[1] if (len(sys.argv) > 1 and not sys.argv[1].startswith("-") and os.path.isdir(sys.argv[1])) else "/tmp"
    with open(os.path.join(out_dir, "exp1_zerosat_results.json")) as f:
        exp1 = json.load(f)
    with open(os.path.join(out_dir, "exp2_mul45_qorb3.json")) as f:
        exp2 = json.load(f)
    with open(os.path.join(out_dir, "exp2_tier4_extra16.json")) as f:
        exp2_t4 = json.load(f)
    with open(os.path.join(out_dir, "exp2_mul45_pure_anf_v3.json")) as f:
        exp2_v3 = json.load(f)
    with open(os.path.join(out_dir, "exp3_3slack_mul6.json")) as f:
        exp3 = json.load(f)
    with open(os.path.join(out_dir, "exp4_lean_cert_pack.json")) as f:
        exp4 = json.load(f)

    # Build exact 52/127 Lag 12..15 cover (merging exp2's 48/127 Tier-3 + exp2_t4's 16/16 Tier-4!)
    extra_by_lag = {}
    for rec in exp2_t4["extra16"]:
        assert rec["sealed"]
        extra_by_lag.setdefault(rec["lag"], []).append(rec["h3"])

    idx_to_table = {t["idx"]: t for t in exp2["sealed_tables"]}
    # Compute exact minimal used_h3_list across Lag 12..15 that STILL covers all 480/512 vectors (bad_0inf = 32/512 -> Q3 = 0/262,144)!
    # Prefer h3 == 0 (self, Tier-1) -> exp2 Tier-3 h3 -> extra16 Tier-4 h3!
    rem_l = set(range(512))
    # First mark all 480 covered vectors by Lag 12..15 (52/127 each)
    lag_data = []
    for idx in (12, 13, 14, 15):
        t = idx_to_table[idx]
        h1_9 = int(t["h1_9"], 16)
        h2_9 = int(t["h2_9"], 16)
        deltas = [int(x, 16) for x in t["deltas"]]
        rr, fv = build_rref9(h1_9, h2_9)
        t3_set = set(t["sealed_all"])
        t4_set = set(extra_by_lag[idx])
        all_set = t3_set | t4_set
        # Precompute h3 -> covered l set
        h3_cov = {}
        for l in range(512):
            for dm in deltas:
                hp = proj_codim2(l ^ dm, rr, fv)
                if hp in all_set:
                    h3_cov.setdefault(hp, set()).add(l)
        lag_data.append((idx, t, t3_set, t4_set, h3_cov))

    # Greedy set cover over individual (lag_idx, h3) pairs to minimize verifier time while covering ALL 480/512 vectors!
    all_coverable = set()
    for _, _, _, _, h3_cov in lag_data:
        for s in h3_cov.values():
            all_coverable |= s
    assert len(all_coverable) == 480, f"Expected 480 covered vectors, got {len(all_coverable)}"

    unc = set(all_coverable)
    chosen_by_lag = {12: [], 13: [], 14: [], 15: []}
    # Build flat candidate list: (cost_tier, lag_idx, h3, cov_set)
    # cost_tier: 0 for h3==0, 1 for Tier-3, 2 for Tier-4 (r1=7 pure-ANF), 3 for Tier-4 (r1=6 exact TT)
    r1_6_set = {(12, 71), (13, 67), (14, 7), (15, 67)}
    flat_cands = []
    for idx, t, t3_set, t4_set, h3_cov in lag_data:
        for h3, cov in h3_cov.items():
            if h3 == 0:
                ct = 0
            elif h3 in t3_set:
                ct = 1
            elif (idx, h3) not in r1_6_set:
                ct = 2
            else:
                ct = 3
            flat_cands.append((ct, idx, h3, cov))

    while unc:
        best = max(flat_cands, key=lambda it: (len(it[3] & unc) > 0, -it[0], len(it[3] & unc)))
        gain = len(best[3] & unc)
        assert gain > 0
        chosen_by_lag[best[1]].append(best[2])
        unc -= best[3]

    # Verify exact Q-Orb 3 survivor count == 0 / 262,144!
    Pa4 = [sum((1 << i) for i in range(k, 4) if (i & k) == k) for k in range(4)]
    Pb5 = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra4 = [1 << (3 - i) for i in range(4)]
    Rb5 = [1 << (4 - i) for i in range(5)]
    P45 = [Pa4[i] for i in range(4)] + [Pb5[j] << 4 for j in range(5)]
    R45 = [Ra4[i] for i in range(4)] + [Rb5[j] << 4 for j in range(5)]
    PT45 = gf2_transpose(P45, 9)
    RP45_T = gf2_transpose(gf2_mat_mul(R45, P45, 9), 9)
    ok_u = [l in all_coverable for l in range(512)]
    bad_u = [l for l in range(512) if not ok_u[l]]
    bad_v = [l for l in range(512) if not ok_u[gf2_mat_mul_vec(PT45, l)]]
    surv_q3 = sum(1 for lu in bad_u for lv in bad_v if not ok_u[gf2_mat_mul_vec(RP45_T, lu ^ lv)])
    assert len(bad_u) == 32 and surv_q3 == 0, f"Expected (32, 0), got ({len(bad_u)}, {surv_q3})"

    verified_cover_planes = []
    tot_used = 0
    for idx in (12, 13, 14, 15):
        t = idx_to_table[idx]
        used_list = sorted(set(chosen_by_lag[idx]))
        tot_used += len(used_list)
        verified_cover_planes.append({
            "idx": idx,
            "h1_9": t["h1_9"],
            "h2_9": t["h2_9"],
            "used_h3_list": used_list,
            "n_t3_sealed": len(set(t["sealed_all"]) - {0}),
            "n_t4_sealed": len(extra_by_lag[idx]),
            "n_total_sealed": len((set(t["sealed_all"]) | set(extra_by_lag[idx])) - {0}),
        })
    print(f"  [Mission 2a Min Lag 12..15 Cover] {tot_used} codim-2/3 subspaces -> bad_0inf=32/512, Q-Orb 3 SURVIVORS = 0 / 262,144!")

    def exp1_summary(s):
        return {k: v for k, v in s.items() if k != "records_compact"}

    bundled = {
        "wave": "33A",
        "sketch": "38-mul5-zerosat-certs-and-exact13",
        "exp1_summary": {
            "self_checks": exp1["self_checks"],
            "mul4": exp1_summary(exp1["mul4"]),
            "mul35": exp1_summary(exp1["mul35"]),
            "mul45": exp1_summary(exp1["mul45"]),
            "mul5_nonrat": exp1_summary(exp1["mul5_nonrat"]),
            "greedy_covers": exp1["greedy_covers"],
            "total_wall_s": exp1["total_wall_s"],
        },
        "exp1_tier2_tier4_upgrade": exp2_v3,
        "lean_cert_pack": exp4,
        "mission2a_mul45_qorb3": {
            "bad_0inf_tier3_only": exp2["mul45_qorb3_15lagrangian"]["bad_0inf_all"],
            "surv_tier3_only": exp2["mul45_qorb3_15lagrangian"]["surv_all"],
            "bad_0inf_verified": len(bad_u),
            "surv_verified": surv_q3,
            "bad_0inf_32_list": [hex(l) for l in bad_u],
            "planes_summary_15lag": exp2["planes"],
            "extra16_tier4_exact_tt": exp2_t4,
            "verified_cover_planes": verified_cover_planes,
            "total_used_subspaces": tot_used,
            "total_wall_s": round(exp2["total_wall_s"] + exp2_t4["wall_s"], 2),
        },
        "mission2b_3slack_and_mul6": exp3,
        "witnesses": {
            "Mul_5_13_hex": [
                ["0x0a", "0x0a", "0x012"], ["0x10", "0x10", "0x1b0"], ["0x18", "0x18", "0x0b4"],
                ["0x01", "0x01", "0x02d"], ["0x08", "0x08", "0x0ee"], ["0x1b", "0x1b", "0x044"],
                ["0x0b", "0x0b", "0x05a"], ["0x09", "0x09", "0x036"], ["0x0f", "0x0f", "0x06c"],
                ["0x0d", "0x0d", "0x03c"], ["0x15", "0x15", "0x024"], ["0x16", "0x16", "0x014"],
                ["0x1f", "0x1f", "0x070"],
            ],
            "Mul_45_12_hex": [
                ["0x0a", "0x13", "0x30"], ["0x03", "0x02", "0x1e"], ["0x05", "0x0d", "0x18"],
                ["0x0b", "0x19", "0x0c"], ["0x08", "0x1f", "0xbc"], ["0x0e", "0x06", "0x14"],
                ["0x01", "0x01", "0x09"], ["0x07", "0x1f", "0x1c"], ["0x04", "0x18", "0x5c"],
                ["0x02", "0x03", "0x22"], ["0x0c", "0x08", "0x78"], ["0x08", "0x0f", "0x88"],
            ],
        },
    }
    out_path = os.path.join(out_dir, "results.json")
    with open(out_path, "w") as f:
        json.dump(bundled, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"[BUNDLED] {out_path}: {sz:,} bytes ({sz/1024:.1f} KB, < 500 KB: {sz < 500_000})")
    assert sz < 500_000, f"results.json exceeded 500 KB: {sz} bytes!"


if __name__ == "__main__":
    main()
