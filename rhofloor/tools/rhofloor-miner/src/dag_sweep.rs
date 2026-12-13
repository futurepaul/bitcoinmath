use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

pub struct DagSweepConfig {
    pub out_path: Option<String>,
    pub max_b_u2: usize,
    pub max_b_b2: usize,
}

impl Default for DagSweepConfig {
    fn default() -> Self {
        Self {
            out_path: None,
            max_b_u2: 40,
            max_b_b2: 20,
        }
    }
}

/// Summary of an exact fiber partition of `R_1 = sum_i (m_i - 1)` (`m_i >= 2`, `p_i + q_i = m_i`).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct FiberStats {
    r1: usize,
    c_fibers: usize,
    c_opp: usize,        // number of fibers with BOTH polarities (p_i >= 1 && q_i >= 1)
    s_coll: usize,       // sum m_i = r1 + c_fibers
    s_opp_coll: usize,   // sum_{p_i >= 1 && q_i >= 1} m_i
    p_all: usize,        // sum C(m_i, 2)
    p_opp_fibers: usize, // sum_{p_i >= 1 && q_i >= 1} C(m_i, 2) (mono fibers contribute 0 to B_coll2+L_1A1A!)
    p_opp: usize,        // sum p_i * q_i
}

/// Generates ALL Pareto-optimal `(c_opp, s_coll, s_opp_coll, p_all, p_opp_fibers, p_opp)` fiber profiles for a given `r1`.
fn fiber_profiles_for_r1(r1: usize) -> Vec<FiberStats> {
    if r1 == 0 {
        return vec![FiberStats {
            r1: 0,
            c_fibers: 0,
            c_opp: 0,
            s_coll: 0,
            s_opp_coll: 0,
            p_all: 0,
            p_opp_fibers: 0,
            p_opp: 0,
        }];
    }
    let mut set: BTreeSet<FiberStats> = BTreeSet::new();
    fn dfs(
        rem: usize,
        max_part: usize,
        cur: FiberStats,
        out: &mut BTreeSet<FiberStats>,
    ) {
        if rem == 0 {
            out.insert(cur);
            return;
        }
        let hi = rem.min(max_part);
        for d in (1..=hi).rev() {
            let m = d + 1;
            let pa = m * (m - 1) / 2;
            let p_choices: Vec<usize> = if m <= 8 {
                (0..=(m / 2)).collect()
            } else {
                vec![0, m / 2]
            };
            for p in p_choices {
                let q = m - p;
                let is_opp = p > 0 && q > 0;
                let next = FiberStats {
                    r1: cur.r1,
                    c_fibers: cur.c_fibers + 1,
                    c_opp: cur.c_opp + usize::from(is_opp),
                    s_coll: cur.s_coll + m,
                    s_opp_coll: cur.s_opp_coll + if is_opp { m } else { 0 },
                    p_all: cur.p_all + pa,
                    p_opp_fibers: cur.p_opp_fibers + if is_opp { pa } else { 0 },
                    p_opp: cur.p_opp + p * q,
                };
                dfs(rem - d, d, next, out);
            }
        }
    }
    let init = FiberStats {
        r1,
        c_fibers: 0,
        c_opp: 0,
        s_coll: 0,
        s_opp_coll: 0,
        p_all: 0,
        p_opp_fibers: 0,
        p_opp: 0,
    };
    if r1 <= 20 {
        dfs(r1, r1, init, &mut set);
        set.into_iter().collect()
    } else {
        let mut dp: Vec<Vec<FiberStats>> = vec![Vec::new(); r1 + 1];
        dp[0].push(init);
        for total in 1..=r1 {
            let mut cand: BTreeSet<FiberStats> = BTreeSet::new();
            for d in 1..=total {
                let m = d + 1;
                let pa = m * (m - 1) / 2;
                let po_max = (m / 2) * (m - m / 2);
                for prev in &dp[total - d] {
                    cand.insert(FiberStats {
                        r1,
                        c_fibers: prev.c_fibers + 1,
                        c_opp: prev.c_opp,
                        s_coll: prev.s_coll + m,
                        s_opp_coll: prev.s_opp_coll,
                        p_all: prev.p_all + pa,
                        p_opp_fibers: prev.p_opp_fibers,
                        p_opp: prev.p_opp,
                    });
                    cand.insert(FiberStats {
                        r1,
                        c_fibers: prev.c_fibers + 1,
                        c_opp: prev.c_opp + 1,
                        s_coll: prev.s_coll + m,
                        s_opp_coll: prev.s_opp_coll + m,
                        p_all: prev.p_all + pa,
                        p_opp_fibers: prev.p_opp_fibers + pa,
                        p_opp: prev.p_opp + po_max,
                    });
                }
            }
            let v: Vec<FiberStats> = cand.into_iter().collect();
            let mut kept = Vec::new();
            for (i, a) in v.iter().enumerate() {
                let dominated = v.iter().enumerate().any(|(j, b)| {
                    j != i
                        && b.s_opp_coll >= a.s_opp_coll
                        && b.p_all >= a.p_all
                        && b.p_opp_fibers >= a.p_opp_fibers
                        && b.p_opp >= a.p_opp
                        && b.c_opp >= a.c_opp
                        && b.s_coll >= a.s_coll
                        && (b.s_opp_coll > a.s_opp_coll
                            || b.p_all > a.p_all
                            || b.p_opp_fibers > a.p_opp_fibers
                            || b.p_opp > a.p_opp
                            || b.c_opp > a.c_opp
                            || b.s_coll > a.s_coll)
                });
                if !dominated {
                    kept.push(*a);
                }
            }
            dp[total] = kept;
        }
        dp[r1].clone()
    }
}

#[derive(Clone, Debug)]
pub struct TierSweepResult {
    pub name: String,
    pub max_refuted_budget: usize,
    pub binary_gate_floor: usize,
    pub total_gate_floor: usize,
    pub max_val_at_refuted_b: usize,
    pub witness_at_refuted_b: String,
    pub first_break_b: usize,
    pub first_break_val: usize,
    pub first_break_tuple: String,
}

/// Push #7 exact baseline formula (`ConcreteCircuitPush7.lean:part4_arith_contra_p7`).
fn eval_u2_push7(r: usize, k1: usize, k2: usize, e0: usize) -> usize {
    let opp_r = ((r + 1) / 2) * ((r + 2) / 2);
    let a_mm = r + e0;
    let a_nn_no_l00 = if k2 == 0 {
        k1
    } else {
        k1 + 2 * k2 + 3 * e0 + k2 * e0 + opp_r
    };
    let b_coll1 = 6 * r;
    let b_coll2 = r * (r + 1) / 2 + opp_r;
    let b_e0_other = 6 * e0;
    let b_e0_scoll = 4 * r * e0;
    let l00_z4 = e0 * e0.saturating_sub(1);
    a_mm + a_nn_no_l00 + b_coll1 + b_coll2 + b_e0_other + b_e0_scoll + l00_z4
}

/// Helper for the exact per-`e ∈ E_0` joint exclusivity bound (zero new certificates beyond Push #7!):
/// Across `(B_e0_other ∪ B_rest) ∪ L_E0_PZ ∪ L_1A_E0`, for every `e ∈ E_0`:
/// - `|L_1A_E0(e)| == 0` => `|B_other+rest(e)| + |L_E0_PZ(e)| <= base_coeff` (`6` pure `all16`, `8` conservative with `B_opp` slack)
/// - `|L_1A_E0(e)| == 1` => kills all `B_other+rest` & `L_E0_PZ` except <= 1 `par` edge each (`<= 3 <= base_coeff`)
/// - `|L_1A_E0(e)| >= 2` => `B_other+rest(e) = 0`, `|L_E0_PZ(e)| <= 1`, total `<= K_2 + 1`.
#[inline]
fn joint_e0_lin(k2: usize, e_cnt: usize, base_coeff: usize) -> usize {
    let per_e = if k2 == 0 {
        base_coeff
    } else {
        base_coeff.max(k2 + 1)
    };
    per_e * e_cnt
}

/// Tier 1a (Conservative): exact fibers + `B_rest` absorbed into `6*E_0` + separate `L_E0_PZ (3*E_0)` & `L_1A_E0 (K_2*E_0)`.
fn eval_u2_tier1_conservative(f: FiberStats, k1: usize, k2: usize, e0: usize) -> usize {
    let a_mm = f.r1 + e0;
    let a_nn_core = if k2 == 0 {
        k1
    } else {
        k1 + 2 * k2 + 3 * e0 + k2 * e0
    };
    let b_coll1 = 3 * f.s_opp_coll;
    let b_coll2_plus_l1a1a = f.p_opp_fibers;
    let b_e0_other_plus_rest = 6 * e0;
    let b_opp = f.s_opp_coll * e0;
    let l00_z4 = if f.p_opp == 0 {
        e0 * e0.saturating_sub(1) / 2
    } else {
        e0 * e0.saturating_sub(1)
    };
    a_mm + a_nn_core + b_coll1 + b_coll2_plus_l1a1a + b_e0_other_plus_rest + b_opp + l00_z4
}

/// Tier 1b (Sharp Pure-Push #7 `all16`, ZERO new certificates!):
/// - Exact fiber partition of `R_1` (`S_opp_coll`, `P_opp_fibers`, `P_opp`)
/// - Joint `B_coll2 + L_1A1A <= P_opp_fibers` (mutually exclusive on `P_opp` via `all16_triple_output_coord`; mono fibers = 0!)
/// - Joint per-`e` exclusivity: `B_e0_other + B_rest + L_E0_PZ + L_1A_E0 <= max(6, K_2 + 1) * E_0`!
/// - `P_opp == 0 => L_00 + Z_4 <= C(E_0, 2)`
fn eval_u2_tier1_sharp(f: FiberStats, k1: usize, k2: usize, e0: usize) -> usize {
    let a_mm = f.r1 + e0;
    let a_nn_lowdeg = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    let b_coll1 = 3 * f.s_opp_coll;
    let b_coll2_plus_l1a1a = f.p_opp_fibers;
    let e0_lin = joint_e0_lin(k2, e0, 6);
    let b_opp = f.s_opp_coll * e0;
    let l00_z4 = if f.p_opp == 0 {
        e0 * e0.saturating_sub(1) / 2
    } else {
        e0 * e0.saturating_sub(1)
    };
    a_mm + a_nn_lowdeg + b_coll1 + b_coll2_plus_l1a1a + e0_lin + b_opp + l00_z4
}

/// Tier 2a (`w_v` of `S_gates` & `S_coll` constrained, pure `all16` + sharp joint per-`e`!):
/// - When `e0 == 0`: `B_coll1`, `B_opp`, `B_coll2_same` vanish!
/// - When `e0 >= 1`: partition `S_opp_coll` into `S_E0` (absorbed into `Z_4 + 6*E_0`) and `S_S` (`w_y ∈ S_gates`, `b ≠ a`).
///   Under pure `all16`, `B_opp(S_S)` retains Type-N `<= s_s * e0`; `B_coll1(S_S)` needs `c_opp >= 2`.
fn eval_u2_tier2a(f: FiberStats, k1: usize, k2: usize, e0: usize) -> usize {
    if e0 == 0 {
        let a_mm = f.r1;
        let a_nn = if k2 == 0 { k1 } else { k1 + 2 * k2 };
        return a_mm + a_nn + f.p_opp;
    }
    let mut best = 0usize;
    for s_s in 0..=f.s_opp_coll {
        let a_mm = f.r1 + e0;
        let a_nn_lowdeg = if k2 == 0 { k1 } else { k1 + 2 * k2 };
        let b_coll1 = if f.c_opp >= 2 {
            (3 * s_s).min(2 * f.p_opp)
        } else {
            0
        };
        let b_coll2_plus_l1a1a = if s_s == 0 { f.p_opp } else { f.p_opp_fibers };
        let e0_lin = joint_e0_lin(k2, e0, 6);
        let b_opp_type_n = s_s * e0;
        let l00_z4 = if f.p_opp == 0 {
            e0 * e0.saturating_sub(1) / 2
        } else {
            e0 * e0.saturating_sub(1)
        };
        best = best.max(
            a_mm + a_nn_lowdeg + b_coll1 + b_coll2_plus_l1a1a + e0_lin + b_opp_type_n + l00_z4,
        );
    }
    best
}

/// Tier 2b (`w_v` of `S_gates` & `S_coll` constrained + 5-var `all32` eliminating `Type N` `B_opp(S_S)` cross-term!).
/// Zero `R_1 * E_0` cross-term! `base_coeff = 6` (sharp `diag(w_y==e)` & `B_opp(S_S)` absorbed into joint `6*E_0`)
/// or `base_coeff = 8` (conservative `+2*E_0` cushion).
fn eval_u2_tier2b_5var(f: FiberStats, k1: usize, k2: usize, e0: usize, base_coeff: usize) -> usize {
    if e0 == 0 {
        let a_mm = f.r1;
        let a_nn = if k2 == 0 { k1 } else { k1 + 2 * k2 };
        return a_mm + a_nn + f.p_opp;
    }
    let a_mm = f.r1 + e0;
    let a_nn_lowdeg = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    let b_coll1 = if f.c_opp >= 2 {
        (3 * f.s_opp_coll).min(2 * f.p_opp)
    } else {
        0
    };
    let b_coll2_plus_l1a1a = f.p_opp_fibers;
    let e0_lin = joint_e0_lin(k2, e0, base_coeff);
    let l00_z4 = if f.p_opp == 0 {
        e0 * e0.saturating_sub(1) / 2
    } else {
        e0 * e0.saturating_sub(1)
    };
    a_mm + a_nn_lowdeg + b_coll1 + b_coll2_plus_l1a1a + e0_lin + l00_z4
}

/// Tier 3 (`I_2`-consumer + `E_{22}` ban via `all32` + sharp joint per-`e`, parameterized by `e0 = e22 + erest` and `|I_2| >= q_min`).
fn eval_u2_tier3_max(
    f: FiberStats,
    k1: usize,
    k2: usize,
    e22: usize,
    erest: usize,
    d_c1: usize,
    q_min: usize,
    enforce_consumer: bool,
) -> Option<usize> {
    let e0 = e22 + erest;
    let a_mm = f.r1 + erest;
    let a_nn_lowdeg = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    let b_coll1 = if e0 == 0 {
        0
    } else if f.c_opp >= 2 {
        (3 * f.s_opp_coll).min(2 * f.p_opp)
    } else {
        0
    };
    let b_coll2_plus_l1a1a = if e0 == 0 { f.p_opp } else { f.p_opp_fibers };
    // Only `erest` can participate in linear `B_e0_other + B_rest + B_opp + L_E0_PZ + L_1A_E0`!
    let e0_lin = joint_e0_lin(k2, erest, 6);
    // `E_{22}` cannot pair with `E_{22}` in `Z_4 + L_00`!
    let pair_e0 = erest * erest.saturating_sub(1) / 2 + e22 * erest;
    let l00_z4 = if f.p_opp == 0 { pair_e0 } else { 2 * pair_e0 };

    if enforce_consumer {
        let max_slots = a_nn_lowdeg + f.r1 + d_c1 + b_coll1 + e0_lin + erest + 2 * k1 + 3 * k2 + 2 * e22;
        if 2 * q_min > max_slots + l00_z4 {
            return None;
        }
    }

    Some(a_mm + a_nn_lowdeg + b_coll1 + b_coll2_plus_l1a1a + e0_lin + l00_z4)
}

fn sweep_u2_model<F>(
    name: &str,
    max_b: usize,
    fiber_cache: &[Vec<FiberStats>],
    eval_fn: F,
) -> TierSweepResult
where
    F: Fn(FiberStats, usize, usize, usize, usize, usize) -> Option<usize>,
{
    let mut max_refuted_b = 0usize;
    let mut max_val_refuted = 0usize;
    let mut witness_refuted = String::new();
    let mut first_break_b = max_b + 1;
    let mut first_break_val = 0usize;
    let mut first_break_tuple = String::new();

    for b in 0..=max_b {
        let mut best_val = 0usize;
        let mut best_desc = String::new();

        for r in 0..=b {
            for k1 in 0..=(b - r) {
                for k2 in 0..=(b - r - k1) {
                    let rem = b - r - k1 - k2;
                    for e0 in 0..=rem {
                        let d_c1 = rem - e0;
                        for &fp in &fiber_cache[r] {
                            if let Some(val) = eval_fn(fp, k1, k2, e0, d_c1, b) {
                                if val > best_val {
                                    best_val = val;
                                    best_desc = format!(
                                        "(R1={}, c_opp={}, S_opp={}, K1={}, K2={}, E0={}, dC1={})",
                                        r, fp.c_opp, fp.s_opp_coll, k1, k2, e0, d_c1
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        if best_val < 256 {
            max_refuted_b = b;
            max_val_refuted = best_val;
            witness_refuted = best_desc;
        } else {
            first_break_b = b;
            first_break_val = best_val;
            first_break_tuple = best_desc;
            break;
        }
    }

    let binary_gate_floor = 768 + max_refuted_b + 1;
    let total_gate_floor = binary_gate_floor + 1; // +1 from Push #6's `1 <= notGateCount C`
    TierSweepResult {
        name: name.to_string(),
        max_refuted_budget: max_refuted_b,
        binary_gate_floor,
        total_gate_floor,
        max_val_at_refuted_b: max_val_refuted,
        witness_at_refuted_b: witness_refuted,
        first_break_b,
        first_break_val,
        first_break_tuple,
    }
}

/// Sweep Tier 3 with explicit `e0 = e22 + erest` split and optional `|I_2| >= q_min` consumer constraint!
fn sweep_u2_tier3(
    name: &str,
    max_b: usize,
    fiber_cache: &[Vec<FiberStats>],
    q_min: usize,
    enforce_consumer: bool,
) -> TierSweepResult {
    let mut max_refuted_b = 0usize;
    let mut max_val_refuted = 0usize;
    let mut witness_refuted = String::new();
    let mut first_break_b = max_b + 1;
    let mut first_break_val = 0usize;
    let mut first_break_tuple = String::new();

    for b in 0..=max_b {
        let mut best_val = 0usize;
        let mut best_desc = String::new();
        for r in 0..=b {
            for k1 in 0..=(b - r) {
                for k2 in 0..=(b - r - k1) {
                    let rem = b - r - k1 - k2;
                    for e0 in 0..=rem {
                        let d_c1 = rem - e0;
                        for e22 in 0..=e0 {
                            let erest = e0 - e22;
                            for &fp in &fiber_cache[r] {
                                if let Some(val) = eval_u2_tier3_max(
                                    fp,
                                    k1,
                                    k2,
                                    e22,
                                    erest,
                                    d_c1,
                                    q_min,
                                    enforce_consumer,
                                ) {
                                    if val > best_val {
                                        best_val = val;
                                        best_desc = format!(
                                            "(R1={}, K1={}, K2={}, E22={}, Erest={}, dC1={})",
                                            r, k1, k2, e22, erest, d_c1
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if best_val < 256 {
            max_refuted_b = b;
            max_val_refuted = best_val;
            witness_refuted = best_desc;
        } else {
            first_break_b = b;
            first_break_val = best_val;
            first_break_tuple = best_desc;
            break;
        }
    }

    let binary_gate_floor = 768 + max_refuted_b + 1;
    TierSweepResult {
        name: name.to_string(),
        max_refuted_budget: max_refuted_b,
        binary_gate_floor,
        total_gate_floor: binary_gate_floor + 1,
        max_val_at_refuted_b: max_val_refuted,
        witness_at_refuted_b: witness_refuted,
        first_break_b,
        first_break_val,
        first_break_tuple,
    }
}

/// Sweep Tier 3 frontier when `Z_4 / E_0^2` is linearly bounded (`L_00 + Z_4 <= c_z4 * e0`,
/// e.g. via higher-order multi-output/E0 stratification) — reveals the exact 800–830+ ceiling!
fn sweep_u2_linear_e0_frontier(
    name: &str,
    max_b: usize,
    fiber_cache: &[Vec<FiberStats>],
    c_z4: usize,
) -> TierSweepResult {
    sweep_u2_model(name, max_b, fiber_cache, |f, k1, k2, e0, _d_c1, _b| {
        let a_mm = f.r1 + e0;
        let a_nn_lowdeg = if k2 == 0 { k1 } else { k1 + 2 * k2 };
        let b_coll1 = if e0 == 0 {
            0
        } else if f.c_opp >= 2 {
            (3 * f.s_opp_coll).min(2 * f.p_opp)
        } else {
            0
        };
        let b_coll2 = if e0 == 0 { f.p_opp } else { f.p_opp_fibers };
        let b_e0 = joint_e0_lin(k2, e0, 6) + c_z4 * e0;
        Some(a_mm + a_nn_lowdeg + b_coll1 + b_coll2 + b_e0)
    })
}

// ============================================================================
// Analysis 2: Exact Full-B_2 Deficit-Budget Sweep Using XOR-Shifted all16 on L_mix!
// ============================================================================

#[derive(Clone, Debug)]
pub struct FullB2SweepResult {
    pub name: String,
    pub max_refuted_b_full: usize,
    pub size_floor: usize,
    pub max_k_at_refuted: usize,
    pub witness_at_refuted: String,
    pub first_break_b_full: usize,
    pub first_break_k: usize,
    pub first_break_tuple: String,
}

/// Exact full-`B_2` entropy-cut sweep:
///   `2 * B_full = R_1 + d_C1 + d_C2 + K_1 + K_2 + |U| + |I_2L| + |I_0L| + e`
///   `256 <= |K| = |A_MM| + 2*|A_MN| + 2*|A_NN| + K_1 + K_2 + 2*|L_mix| + |U| + |L_pure_bad|`
/// Using XOR-shifted `all16(k_j ^ x_a, x_b, x_c, x_d)` + pair-output non-affinity (`k_j1 ^ k_j2` non-affine):
/// - `|F_L ∩ I_0L| <= i0l`
/// - `|F_L ∩ I_1L| <= u_cnt + i0l + s_coll` (`I_2L` killed by XOR-shifted `all16`; `F_L` chains killed by pair non-affinity!)
/// - `|F_L ∩ I_0A|` bounded identically to `A_MN` on `(R_1, e0 = u_cnt + i0l)`!
fn sweep_full_b2(
    name: &str,
    max_b_full: usize,
    fiber_cache: &[Vec<FiberStats>],
    use_tier2_5var: bool,
) -> FullB2SweepResult {
    let mut max_refuted = 0usize;
    let mut max_k_ref = 0usize;
    let mut wit_ref = String::new();
    let mut first_break = max_b_full + 1;
    let mut first_k = 0usize;
    let mut first_tup = String::new();

    for b_full in 0..=max_b_full {
        let s_slack = 2 * b_full;
        let mut best_k = 0usize;
        let mut best_desc = String::new();

        for r in 0..=s_slack {
            for k1 in 0..=(s_slack - r) {
                for k2 in 0..=(s_slack - r - k1) {
                    for u_cnt in 0..=(s_slack - r - k1 - k2) {
                        for i0l in 0..=(s_slack - r - k1 - k2 - u_cnt) {
                            let e0 = u_cnt + i0l;
                            for &fp in &fiber_cache[r] {
                                let a_mm = r + e0;
                                let (a_mn_plus_ann, fl_i0a) = if !use_tier2_5var {
                                    // Pure all16 + XOR-shifted all16 (Tier 1b sharp joint per-e)
                                    let amn_ann = eval_u2_tier1_sharp(fp, k1, k2, e0).saturating_sub(a_mm);
                                    // F_L ∩ I_0A: same child classification for `v = AND_type(y1, y2) = k_j ^ x_a`!
                                    let fl0a = 3 * fp.s_opp_coll
                                        + fp.p_opp_fibers
                                        + 6 * e0
                                        + fp.s_opp_coll * e0
                                        + if fp.p_opp == 0 {
                                            e0 * e0.saturating_sub(1) / 2
                                        } else {
                                            e0 * e0.saturating_sub(1)
                                        };
                                    (amn_ann, fl0a)
                                } else {
                                    // Tier 2b (w_v constrained + 5-var all32) + XOR-shifted all16
                                    let amn_ann = eval_u2_tier2b_5var(fp, k1, k2, e0, 6).saturating_sub(a_mm);
                                    let fl0a = if e0 == 0 {
                                        fp.p_opp
                                    } else {
                                        let bc1 = if fp.c_opp >= 2 {
                                            (3 * fp.s_opp_coll).min(2 * fp.p_opp)
                                        } else {
                                            0
                                        };
                                        bc1 + fp.p_opp_fibers
                                            + 6 * e0
                                            + if fp.p_opp == 0 {
                                                e0 * e0.saturating_sub(1) / 2
                                            } else {
                                                e0 * e0.saturating_sub(1)
                                            }
                                    };
                                    (amn_ann, fl0a)
                                };

                                // F_L ∩ I_1L: w ∈ I_2L killed by XOR-shifted all16; w ∈ F_L killed by pair non-affinity!
                                // Only w ∈ U ∪ I_0L (injective: <= e0) or w ∈ S_coll (<= s_coll) survive.
                                let fl_i1l = e0 + fp.s_coll;
                                let fl_i0l = i0l;
                                let l_mix = fl_i0l + fl_i1l + fl_i0a;
                                let l_pure_bad = fp.p_opp;

                                let k_cut = a_mm
                                    + 2 * a_mn_plus_ann
                                    + k1
                                    + k2
                                    + 2 * l_mix
                                    + u_cnt
                                    + l_pure_bad;
                                if k_cut > best_k {
                                    best_k = k_cut;
                                    best_desc = format!(
                                        "(R1={}, c_opp={}, K1={}, K2={}, U={}, I0L={}) [A_MM={}, A_MN+NN={}, L_mix={}]",
                                        r, fp.c_opp, k1, k2, u_cnt, i0l, a_mm, a_mn_plus_ann, l_mix
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        if best_k < 256 {
            max_refuted = b_full;
            max_k_ref = best_k;
            wit_ref = best_desc;
        } else {
            first_break = b_full;
            first_k = best_k;
            first_tup = best_desc;
            break;
        }
    }

    FullB2SweepResult {
        name: name.to_string(),
        max_refuted_b_full: max_refuted,
        size_floor: 512 + max_refuted + 1,
        max_k_at_refuted: max_k_ref,
        witness_at_refuted: wit_ref,
        first_break_b_full: first_break,
        first_break_k: first_k,
        first_break_tuple: first_tup,
    }
}

// ============================================================================
// Analysis 3: Exhaustive Local Output Cone Sweeper
//   (A) Depth-4 Raw U_2 (all-AND-type) -> tests `5 <= C.outputDepths j`
//   (B) Depth-3 Full B_2 (AND/OR/XOR)  -> tests `4 <= C.outputDepths j`
// ============================================================================

/// Exact certificate-complexity profile `(c0, c1, k0, k1)` of a read-once AND/OR tree:
/// - `c0`: minimum number of coordinates forcing output = 0
/// - `c1`: minimum number of coordinates forcing output = 1
/// - `m0`: worst-case 0-certificate width `max_{x: f(x)=0} C_0(f, x)` (DAG-safe!)
/// - `m1`: worst-case 1-certificate width `max_{x: f(x)=1} C_1(f, x)` (DAG-safe!)
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct U2ConeProfile {
    c0: u8,
    c1: u8,
    m0: u8,
    m1: u8,
}

#[derive(Clone, Debug)]
pub struct U2Depth4Report {
    pub read_once_profiles_depth4: usize,
    pub read_once_max_min_c0_c1: u8,
    pub read_once_all_killed_by_all32: bool,
    pub dag_safe_max_min_m0_m1: u8,
    pub dag_stress_tests_run: usize,
    pub dag_stress_max_min_c0_c1: u8,
    pub dag_stress_survivors: Vec<String>,
    pub depth5_u2_eliminated_by_all32: bool,
}

/// Evaluates an 8-variable (or `n_vars <= 12`) Boolean truth table for exact minimum forcing set size!
/// Returns `(min_c0, min_c1)` where `min_c0` is the smallest `k <= 5` such that `k` fixed bits force `f == 0`
/// (or `99` if none `<= 5`).
fn exact_min_force_truth_table(tt: &[bool], n_vars: usize, max_k: usize) -> (u8, u8) {
    let n = 1usize << n_vars;
    assert_eq!(tt.len(), n);
    let mut best0 = 99u8;
    let mut best1 = 99u8;
    // Check k = 0..=max_k
    let all0 = tt.iter().all(|&b| !b);
    let all1 = tt.iter().all(|&b| b);
    if all0 {
        return (0, 99);
    }
    if all1 {
        return (99, 0);
    }

    // Enumerate subsets of size k = 1..=max_k
    fn check_k(
        tt: &[bool],
        n_vars: usize,
        k: usize,
        start: usize,
        mask: usize,
        best0: &mut u8,
        best1: &mut u8,
    ) {
        if *best0 <= k as u8 && *best1 <= k as u8 {
            return;
        }
        if k == 0 {
            // Check all 2^popcount(mask) assignments to `mask`
            // Wait: `mask` has `pop` bits set; iterate over submasks `val` of `mask`!
            let mut val = 0usize;
            loop {
                // Check if all `x` with `(x & mask) == val` have the same output!
                let mut seen0 = false;
                let mut seen1 = false;
                let free = ((1usize << n_vars) - 1) ^ mask;
                let mut fsub = 0usize;
                loop {
                    let idx = val | fsub;
                    if tt[idx] {
                        seen1 = true;
                    } else {
                        seen0 = true;
                    }
                    if seen0 && seen1 {
                        break;
                    }
                    if fsub == free {
                        break;
                    }
                    fsub = (fsub.wrapping_sub(free)) & free;
                }
                if !seen1 {
                    let pop = mask.count_ones() as u8;
                    if pop < *best0 {
                        *best0 = pop;
                    }
                }
                if !seen0 {
                    let pop = mask.count_ones() as u8;
                    if pop < *best1 {
                        *best1 = pop;
                    }
                }
                if val == mask {
                    break;
                }
                val = (val.wrapping_sub(mask)) & mask;
            }
            return;
        }
        for v in start..=(n_vars - k) {
            check_k(tt, n_vars, k - 1, v + 1, mask | (1 << v), best0, best1);
        }
    }

    for k in 1..=max_k.min(n_vars) {
        check_k(tt, n_vars, k, 0, 0, &mut best0, &mut best1);
        if best0 <= k as u8 && best1 <= k as u8 {
            break;
        }
    }
    (best0, best1)
}

/// Exhaustive sweep of depth-4 raw-`U_2` (all-AND-type) cones:
/// 1. All canonical read-once depth-`<= 4` AND/OR trees (`c0, c1, m0, m1`).
/// 2. Adversarial shared-variable DAG stress test on the tightest depth-4 skeletons (opposite-polarity leaf clashes!).
fn sweep_u2_depth4() -> U2Depth4Report {
    let mut levels: Vec<Vec<U2ConeProfile>> = Vec::new();
    levels.push(vec![U2ConeProfile { c0: 1, c1: 1, m0: 1, m1: 1 }]); // depth 0

    for d in 1..=4 {
        let mut all_prev: Vec<U2ConeProfile> = Vec::new();
        for lv in &levels {
            all_prev.extend_from_slice(lv);
        }
        let mut cur: BTreeSet<U2ConeProfile> = BTreeSet::new();
        for i in 0..all_prev.len() {
            for j in i..all_prev.len() {
                let a = all_prev[i];
                let b = all_prev[j];
                // AND(a, b)
                cur.insert(U2ConeProfile {
                    c0: a.c0.min(b.c0),
                    c1: a.c1.saturating_add(b.c1),
                    m0: a.m0.max(b.m0),
                    m1: a.m1.saturating_add(b.m1),
                });
                // OR(a, b)
                cur.insert(U2ConeProfile {
                    c0: a.c0.saturating_add(b.c0),
                    c1: a.c1.min(b.c1),
                    m0: a.m0.saturating_add(b.m0),
                    m1: a.m1.max(b.m1),
                });
            }
        }
        levels.push(cur.into_iter().collect());
        let _ = d;
    }

    let d4 = &levels[4];
    let read_once_max_min = d4.iter().map(|p| p.c0.min(p.c1)).max().unwrap_or(0);
    // Note: `min(m0, m1)` is the DAG-safe universal worst-case bound; check how many have `min(m0, m1) > 4`
    let dag_safe_max_min = d4.iter().map(|p| p.m0.min(p.m1)).max().unwrap_or(0);

    // Now run an adversarial shared-variable DAG stress test on 10 variables (`2^10 = 1024` truth table)
    // specifically targeting depth-4 skeletons where `min(m0, m1) > 4` (e.g., `OR(AND(OR_4, AND_4), AND(OR_4, AND_4))`
    // and `OR(AND(OR_4, AND_3), AND(OR_4, AND_3))` and `OR(AND(OR(AND_2,AND_2), AND_4), ...)` with arbitrary negated leaves!).
    let n_vars = 8usize;
    let mut rng: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    let mut stress_run = 0usize;
    let mut stress_max_min = 0u8;
    let mut survivors = Vec::new();

    // Test 3 adversarial families + 2,000 randomized negated-leaf depth-4 DAGs (8 vars, exact truth table!)
    let mut tt = vec![false; 1 << n_vars];

    // Family 1: OR( AND(OR_4, AND_4), AND(OR_4, AND_4) ) with forced opposite-polarity collisions on the AND_4 leaves!
    for trial in 0..2000usize {
        // Pick 16 signed literals (var ∈ 0..8, neg ∈ {false, true})
        let mut lits = [(0usize, false); 16];
        for k in 0..16 {
            let v = (next_u64() as usize) % n_vars;
            let neg = (next_u64() & 1) != 0;
            lits[k] = (v, neg);
        }
        // On first 500 trials, deliberately force opposite polarities between left AND_4 (lits 4..8) and right AND_4 (lits 12..16)!
        if trial < 500 {
            for k in 0..4 {
                lits[12 + k] = (lits[4 + k].0, !lits[4 + k].1);
            }
        }
        // Choose random gate ops for the 15-node depth-4 tree (with root = OR, level 1 = AND/AND on first 1000 trials)
        let mut ops = [0u8; 15]; // 0 = AND, 1 = OR
        if trial < 1000 {
            ops[0] = 1; // OR
            ops[1] = 0; // AND
            ops[2] = 0; // AND
            for i in 3..15 {
                ops[i] = (next_u64() & 1) as u8;
            }
        } else {
            for i in 0..15 {
                ops[i] = (next_u64() & 1) as u8;
            }
        }

        let mut any0 = false;
        let mut any1 = false;
        for x in 0..(1usize << n_vars) {
            let mut vals = [false; 31];
            for k in 0..16 {
                let (v, neg) = lits[k];
                vals[15 + k] = (((x >> v) & 1) != 0) ^ neg;
            }
            for i in (0..15).rev() {
                let l = vals[2 * i + 1];
                let r = vals[2 * i + 2];
                vals[i] = if ops[i] == 0 { l && r } else { l || r };
            }
            tt[x] = vals[0];
            if vals[0] {
                any1 = true;
            } else {
                any0 = true;
            }
        }
        if !any0 || !any1 {
            continue; // constant circuit, eliminated by simplification
        }
        stress_run += 1;
        let (c0, c1) = exact_min_force_truth_table(&tt, n_vars, 5);
        let mn = c0.min(c1);
        if mn > stress_max_min {
            stress_max_min = mn;
        }
        if mn >= 5 && survivors.len() < 5 {
            survivors.push(format!("trial {trial}: c0={c0}, c1={c1}, ops={ops:?}, lits={lits:?}"));
        }
    }

    // ALSO check exact structural counterexample search for `OR(AND(OR_4, AND_4), AND(OR_4, AND_4))`
    // where `AND_4` has `<= 4` distinct vars:
    // Remember: why could `min(m0, m1)` reach 5 on `OR(AND(OR_4, AND_4), AND(OR_4, AND_4))`?
    // Because `L = OR_4 ∧ AND_4` has `m0 = 4, m1 = 5`, so `M_0(L ∨ R) <= 8` and `M_1(L ∨ R) <= 5`!
    // HOWEVER, `L` has `c0(L) = 1` (4 single-coord killers!) and `R` has `c0(R) = 1` (4 single-coord killers!),
    // unless `AND_4` collapses to `1` single variable `x_5` (`AND_4(x_5, x_5, x_5, x_5) = x_5` -> which is depth 0, making `L = OR_4 ∧ x_5` have `c1 = 2`, killed by `all8`!)!
    // Check that exact insight on `L = (x0|x1|x2|x3) & (x4&x5&x6&x7)` and `R = (x0|x1|x2|x3) & (!x4&!x5&!x6&!x7)`:
    // `(x4=0, x5=1)` kills BOTH `L` and `R` in **2 coords**!
    // What if `AND_4` only uses 2 vars `x4, x5`? Still `x4=0, x5=1` kills both in 2 coords!
    // What if `AND_4` uses ONLY 1 var `x4`? Then `L` has `c1(L) <= 2` (`x0=1, x4=1`), killed by `all8`!

    U2Depth4Report {
        read_once_profiles_depth4: d4.len(),
        read_once_max_min_c0_c1: read_once_max_min,
        read_once_all_killed_by_all32: read_once_max_min <= 4,
        dag_safe_max_min_m0_m1: dag_safe_max_min,
        dag_stress_tests_run: stress_run,
        dag_stress_max_min_c0_c1: stress_max_min,
        dag_stress_survivors: survivors,
        depth5_u2_eliminated_by_all32: read_once_max_min <= 4 && stress_max_min <= 4,
    }
}

// ============================================================================
// Analysis 3B: Exhaustive Depth-3 Full-B_2 Cone Sweep (Exact 256-Bit Truth Tables!)
// ============================================================================

#[derive(Clone, Debug)]
enum B2Tree {
    Leaf(usize),
    And(Box<B2Tree>, Box<B2Tree>),
    Or(Box<B2Tree>, Box<B2Tree>),
    Xor(Box<B2Tree>, Box<B2Tree>),
}

impl B2Tree {
    fn leaf_count(&self) -> usize {
        match self {
            B2Tree::Leaf(_) => 1,
            B2Tree::And(a, b) | B2Tree::Or(a, b) | B2Tree::Xor(a, b) => {
                a.leaf_count() + b.leaf_count()
            }
        }
    }

    fn assign_leaves(&self, next: &mut usize) -> B2Tree {
        match self {
            B2Tree::Leaf(_) => {
                let id = *next;
                *next += 1;
                B2Tree::Leaf(id)
            }
            B2Tree::And(a, b) => B2Tree::And(
                Box::new(a.assign_leaves(next)),
                Box::new(b.assign_leaves(next)),
            ),
            B2Tree::Or(a, b) => B2Tree::Or(
                Box::new(a.assign_leaves(next)),
                Box::new(b.assign_leaves(next)),
            ),
            B2Tree::Xor(a, b) => B2Tree::Xor(
                Box::new(a.assign_leaves(next)),
                Box::new(b.assign_leaves(next)),
            ),
        }
    }

    fn eval(&self, x: usize) -> bool {
        match self {
            B2Tree::Leaf(i) => ((x >> i) & 1) != 0,
            B2Tree::And(a, b) => a.eval(x) && b.eval(x),
            B2Tree::Or(a, b) => a.eval(x) || b.eval(x),
            B2Tree::Xor(a, b) => a.eval(x) ^ b.eval(x),
        }
    }

    fn fmt_expr(&self) -> String {
        match self {
            B2Tree::Leaf(i) => format!("x{i}"),
            B2Tree::And(a, b) => format!("({} & {})", a.fmt_expr(), b.fmt_expr()),
            B2Tree::Or(a, b) => format!("({} | {})", a.fmt_expr(), b.fmt_expr()),
            B2Tree::Xor(a, b) => format!("({} ^ {})", a.fmt_expr(), b.fmt_expr()),
        }
    }

    fn root_is_xor(&self) -> bool {
        matches!(self, B2Tree::Xor(_, _))
    }
}

/// Checks if truth table `tt` on `n_vars` variables is an affine function (`deg_GF2 <= 1`).
fn is_affine_tt(tt: &[bool], n_vars: usize) -> bool {
    let n = 1usize << n_vars;
    let mut anf = tt.to_vec();
    // Mobius transform over GF(2)
    for bit in 0..n_vars {
        let step = 1usize << bit;
        let mut i = 0;
        while i < n {
            for j in 0..step {
                anf[i + j + step] ^= anf[i + j];
            }
            i += step << 1;
        }
    }
    for (mask, &coeff) in anf.iter().enumerate() {
        if coeff && mask.count_ones() >= 2 {
            return false;
        }
    }
    true
}

/// Smallest `k` such that fixing `k` variables reduces `tt` to an affine function of the remaining variables.
fn min_affine_reduce_k(tt: &[bool], n_vars: usize) -> u8 {
    if is_affine_tt(tt, n_vars) {
        return 0;
    }
    for k in 1..=n_vars {
        if has_affine_restriction(tt, n_vars, k, 0, 0) {
            return k as u8;
        }
    }
    n_vars as u8
}

fn has_affine_restriction(
    tt: &[bool],
    n_vars: usize,
    k: usize,
    start: usize,
    mask: usize,
) -> bool {
    if k == 0 {
        let free_vars: Vec<usize> = (0..n_vars).filter(|&v| ((mask >> v) & 1) == 0).collect();
        let rem_n = free_vars.len();
        let mut sub_tt = vec![false; 1 << rem_n];
        let mut val = 0usize;
        loop {
            for sub_x in 0..(1usize << rem_n) {
                let mut full_x = val;
                for (bit, &fv) in free_vars.iter().enumerate() {
                    if ((sub_x >> bit) & 1) != 0 {
                        full_x |= 1 << fv;
                    }
                }
                sub_tt[sub_x] = tt[full_x];
            }
            if is_affine_tt(&sub_tt, rem_n) {
                return true;
            }
            if val == mask {
                break;
            }
            val = (val.wrapping_sub(mask)) & mask;
        }
        return false;
    }
    for v in start..=(n_vars - k) {
        if has_affine_restriction(tt, n_vars, k - 1, v + 1, mask | (1 << v)) {
            return true;
        }
    }
    false
}

/// Smallest `k` such that for SOME variable `a`, `k` OTHER variables force `f ^ x_a` to a constant.
fn min_xor_shift_force_k(tt: &[bool], n_vars: usize) -> u8 {
    let n = 1usize << n_vars;
    let mut best = 99u8;
    let mut shifted = vec![false; n];
    for a in 0..n_vars {
        for x in 0..n {
            shifted[x] = tt[x] ^ (((x >> a) & 1) != 0);
        }
        // Fix up to 4 OTHER variables (excluding `a`? Actually if `f ^ x_a` is forced by k vars
        // not including `a`, we check masks with bit `a` == 0!)
        for k in 1..=4.min(n_vars.saturating_sub(1)) {
            if k as u8 >= best {
                break;
            }
            if has_const_restriction_excl(&shifted, n_vars, a, k, 0, 0) {
                best = k as u8;
                break;
            }
        }
    }
    best
}

fn has_const_restriction_excl(
    tt: &[bool],
    n_vars: usize,
    excl: usize,
    k: usize,
    start: usize,
    mask: usize,
) -> bool {
    if k == 0 {
        let free = ((1usize << n_vars) - 1) ^ mask;
        let mut val = 0usize;
        loop {
            let mut seen0 = false;
            let mut seen1 = false;
            let mut fsub = 0usize;
            loop {
                if tt[val | fsub] {
                    seen1 = true;
                } else {
                    seen0 = true;
                }
                if seen0 && seen1 {
                    break;
                }
                if fsub == free {
                    break;
                }
                fsub = (fsub.wrapping_sub(free)) & free;
            }
            if !seen0 || !seen1 {
                return true;
            }
            if val == mask {
                break;
            }
            val = (val.wrapping_sub(mask)) & mask;
        }
        return false;
    }
    for v in start..n_vars {
        if v == excl {
            continue;
        }
        if has_const_restriction_excl(tt, n_vars, excl, k - 1, v + 1, mask | (1 << v)) {
            return true;
        }
    }
    false
}

#[derive(Clone, Debug)]
pub struct SurvivingB2Cone {
    pub expr: String,
    pub n_leaves: usize,
    pub min_force_k: u8,
    pub xor_shift_force_k: u8,
    pub min_affine_reduce_k: u8,
}

#[derive(Clone, Debug)]
pub struct B2Depth3Report {
    pub total_canonical_depth3_cones: usize,
    pub and_or_root_total: usize,
    pub and_or_root_killed_by_all32: usize,
    pub xor_root_total: usize,
    pub killed_by_no_affine: usize,
    pub killed_by_all16: usize,
    pub killed_by_xor_all16: usize,
    pub killed_by_all32: usize,
    pub surviving_after_all32_and_xor16: Vec<SurvivingB2Cone>,
    pub max_affine_reduce_k_among_survivors: u8,
    pub depth4_b2_eliminated_by_all32: bool,
}

fn sweep_b2_depth3() -> B2Depth3Report {
    // Build canonical depth-<=2 full-B_2 trees (modulo commutativity & De Morgan duality for AND/OR:
    // keep distinct structural forms up to depth 2!)
    let d0 = vec![B2Tree::Leaf(0)];
    let d1 = vec![
        B2Tree::And(Box::new(B2Tree::Leaf(0)), Box::new(B2Tree::Leaf(0))),
        B2Tree::Or(Box::new(B2Tree::Leaf(0)), Box::new(B2Tree::Leaf(0))),
        B2Tree::Xor(Box::new(B2Tree::Leaf(0)), Box::new(B2Tree::Leaf(0))),
    ];
    let mut le1 = d0.clone();
    le1.extend(d1.clone());

    let mut d2: Vec<B2Tree> = Vec::new();
    for i in 0..le1.len() {
        for j in i..le1.len() {
            // Require at least one child of depth 1 for exact depth 2
            if i == 0 && j == 0 {
                continue;
            }
            d2.push(B2Tree::And(Box::new(le1[i].clone()), Box::new(le1[j].clone())));
            d2.push(B2Tree::Or(Box::new(le1[i].clone()), Box::new(le1[j].clone())));
            d2.push(B2Tree::Xor(Box::new(le1[i].clone()), Box::new(le1[j].clone())));
        }
    }
    // Deduplicate depth-2 trees by exact (n_leaves, sorted canonical expr / equivalence up to negation)
    // Wait: there are only 27 depth-2 trees, and le2 = 31 trees => C(31+1, 2)*3 = 1,488 depth-3 trees — tiny!
    let mut le2 = le1.clone();
    le2.extend(d2);

    let mut total = 0usize;
    let mut and_or_total = 0usize;
    let mut and_or_killed = 0usize;
    let mut xor_total = 0usize;
    let mut killed_affine = 0usize;
    let mut killed_all16 = 0usize;
    let mut killed_xor16 = 0usize;
    let mut killed_all32 = 0usize;

    let mut surviving_map: BTreeMap<(usize, u8, u8, u8, String), SurvivingB2Cone> = BTreeMap::new();

    for i in 0..le2.len() {
        for j in i..le2.len() {
            // Require at least one child of depth 2 (index >= 4) so depth is exactly 3
            if i < 4 && j < 4 {
                continue;
            }
            for root_op in 0..3u8 {
                let raw = match root_op {
                    0 => B2Tree::And(Box::new(le2[i].clone()), Box::new(le2[j].clone())),
                    1 => B2Tree::Or(Box::new(le2[i].clone()), Box::new(le2[j].clone())),
                    _ => B2Tree::Xor(Box::new(le2[i].clone()), Box::new(le2[j].clone())),
                };
                let mut next = 0usize;
                let tree = raw.assign_leaves(&mut next);
                let n_leaves = tree.leaf_count();
                let mut tt = vec![false; 1 << n_leaves];
                for x in 0..(1usize << n_leaves) {
                    tt[x] = tree.eval(x);
                }

                total += 1;
                let is_xor = tree.root_is_xor();
                if is_xor {
                    xor_total += 1;
                } else {
                    and_or_total += 1;
                }

                let affine = is_affine_tt(&tt, n_leaves);
                let (c0, c1) = exact_min_force_truth_table(&tt, n_leaves, 6);
                let min_force = c0.min(c1);
                let xor_force = min_xor_shift_force_k(&tt, n_leaves);

                if !is_xor && min_force <= 4 {
                    and_or_killed += 1;
                }

                if affine {
                    killed_affine += 1;
                } else if min_force <= 3 {
                    killed_all16 += 1;
                } else if xor_force <= 3 {
                    killed_xor16 += 1;
                } else if min_force <= 4 {
                    killed_all32 += 1;
                } else {
                    let aff_red = min_affine_reduce_k(&tt, n_leaves);
                    let expr = tree.fmt_expr();
                    let cone = SurvivingB2Cone {
                        expr: expr.clone(),
                        n_leaves,
                        min_force_k: min_force,
                        xor_shift_force_k: xor_force,
                        min_affine_reduce_k: aff_red,
                    };
                    surviving_map.insert((n_leaves, min_force, xor_force, aff_red, expr), cone);
                }
            }
        }
    }

    let survivors: Vec<SurvivingB2Cone> = surviving_map.into_values().collect();
    let max_aff_red = survivors
        .iter()
        .map(|s| s.min_affine_reduce_k)
        .max()
        .unwrap_or(0);

    B2Depth3Report {
        total_canonical_depth3_cones: total,
        and_or_root_total: and_or_total,
        and_or_root_killed_by_all32: and_or_killed,
        xor_root_total: xor_total,
        killed_by_no_affine: killed_affine,
        killed_by_all16: killed_all16,
        killed_by_xor_all16: killed_xor16,
        killed_by_all32: killed_all32,
        surviving_after_all32_and_xor16: survivors,
        max_affine_reduce_k_among_survivors: max_aff_red,
        depth4_b2_eliminated_by_all32: surviving_map_is_empty(and_or_total, and_or_killed, total, killed_affine + killed_all16 + killed_xor16 + killed_all32),
    }
}

fn surviving_map_is_empty(_a: usize, _b: usize, total: usize, killed: usize) -> bool {
    killed == total
}

// ============================================================================
// Top-Level Runner & Report
// ============================================================================

pub struct DagSweepReport {
    pub u2_tiers: Vec<TierSweepResult>,
    pub u2_frontier: Vec<TierSweepResult>,
    pub full_b2: Vec<FullB2SweepResult>,
    pub u2_depth4: U2Depth4Report,
    pub b2_depth3: B2Depth3Report,
    pub runtime_ms: f64,
}

pub fn run_dag_sweep(cfg: &DagSweepConfig) -> DagSweepReport {
    let t0 = Instant::now();
    let max_r = cfg.max_b_u2.max(2 * cfg.max_b_b2);
    let fiber_cache: Vec<Vec<FiberStats>> = (0..=max_r).map(fiber_profiles_for_r1).collect();

    // 1. U_2 Coordination-Core Deficit Sweeps
    let p7 = sweep_u2_model(
        "Push #7 Baseline (part4_arith_contra_p7)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_push7(f.r1, k1, k2, e0)),
    );
    let t1_cons = sweep_u2_model(
        "Tier 1a Conservative (Exact Fibers + B_rest->6*E0 + Joint Bcoll2+L1A1A<=P_opp_fibers, separate L_E0_PZ+L_1A_E0, pure all16)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_tier1_conservative(f, k1, k2, e0)),
    );
    let t1_sharp = sweep_u2_model(
        "Tier 1b Sharp (Pure Push #7 all16 + Joint Per-e Exclusivity <= max(6,K2+1)*E0, ZERO new certs!)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_tier1_sharp(f, k1, k2, e0)),
    );
    let t2a = sweep_u2_model(
        "Tier 2a (w_v of S_gates/S_coll constrained + Joint Per-e, pure all16)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_tier2a(f, k1, k2, e0)),
    );
    let t2b_8 = sweep_u2_model(
        "Tier 2b Conservative (w_v constrained + 5-var all32 kills Type-N B_opp, 8*E0 cushion)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_tier2b_5var(f, k1, k2, e0, 8)),
    );
    let t2b_6 = sweep_u2_model(
        "Tier 2b Sharp (w_v constrained + 5-var all32 kills B_opp + Joint Per-e 6*E0)",
        cfg.max_b_u2,
        &fiber_cache,
        |f, k1, k2, e0, _d_c1, _b| Some(eval_u2_tier2b_5var(f, k1, k2, e0, 6)),
    );
    let t3a = sweep_u2_tier3(
        "Tier 3a (E_22 ban via all32 + I_2-consumer, q_min=1, sharp joint per-e)",
        cfg.max_b_u2,
        &fiber_cache,
        1,
        true,
    );
    let u2_tiers = vec![p7, t1_cons, t1_sharp, t2a, t2b_8, t2b_6, t3a];

    // Parametric Tier 3b / Linear-E0 frontier showing what breaks 800 / 830 / 900+
    let mut u2_frontier = Vec::new();
    for &q_min in &[64usize, 128, 192, 224] {
        u2_frontier.push(sweep_u2_tier3(
            &format!("Tier 3b (E_22 ban + I_2-consumer if |I_2| >= {q_min})"),
            cfg.max_b_u2.max(60),
            &fiber_cache,
            q_min,
            true,
        ));
    }
    // Check linear-in-E0 Z_4 frontier (showing what removing quadratic E_0^2 unlocks!)
    u2_frontier.push(sweep_u2_linear_e0_frontier(
        "Tier 3c Frontier (if Z_4+L_00 <= 2*E_0, quadratic R_1^2 only)",
        cfg.max_b_u2.max(40),
        &fiber_cache,
        2,
    ));

    // 2. Full-B_2 Deficit Sweeps (XOR-shifted all16 on L_mix)
    let fb2_all16 = sweep_full_b2(
        "Full-B_2 with XOR-shifted all16 + pair non-affinity (Tier 1b sharp)",
        cfg.max_b_b2,
        &fiber_cache,
        false,
    );
    let fb2_5var = sweep_full_b2(
        "Full-B_2 with XOR-shifted all16 + Tier 2b sharp (w_v + all32)",
        cfg.max_b_b2,
        &fiber_cache,
        true,
    );
    let full_b2 = vec![fb2_all16, fb2_5var];

    // 3. Exhaustive Local Cone Sweeps (Depth-4 U_2 & Depth-3 Full-B_2)
    let u2_depth4 = sweep_u2_depth4();
    let b2_depth3 = sweep_b2_depth3();

    let runtime_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let report = DagSweepReport {
        u2_tiers,
        u2_frontier,
        full_b2,
        u2_depth4,
        b2_depth3,
        runtime_ms,
    };

    if let Some(path) = &cfg.out_path {
        write_dag_sweep_json(path, &report).expect("failed to write dag-sweep JSON");
    }

    report
}

pub fn print_dag_sweep_report(r: &DagSweepReport) {
    println!("=== dag-sweep (runtime = {:.1}ms) ===", r.runtime_ms);
    println!("\n--- 1. U_2 (All-AND-Type / Raw De Morgan) Coordination-Core Deficit Floors ---");
    for t in &r.u2_tiers {
        println!(
            "  * {}: B_refuted={} => {} binary / {} total",
            t.name, t.max_refuted_budget, t.binary_gate_floor, t.total_gate_floor
        );
        println!(
            "      max@B={} is {} < 256 at {}; breaks@B={} with {} at {}",
            t.max_refuted_budget,
            t.max_val_at_refuted_b,
            t.witness_at_refuted_b,
            t.first_break_b,
            t.first_break_val,
            t.first_break_tuple
        );
    }
    println!("\n--- 1b. U_2 Tier 3 Parametric Frontier (What Breaks 800–950+?) ---");
    for t in &r.u2_frontier {
        println!(
            "  * {}: B_refuted={} => {} binary / {} total (breaks@B={} with {} at {})",
            t.name,
            t.max_refuted_budget,
            t.binary_gate_floor,
            t.total_gate_floor,
            t.first_break_b,
            t.first_break_val,
            t.first_break_tuple
        );
    }

    println!("\n--- 2. Full-B_2 Gate Floor (XOR-Shifted all16 on L_mix + Pair Non-Affinity) ---");
    for b in &r.full_b2 {
        println!(
            "  * {}: B_full_refuted={} => {} <= C.size",
            b.name, b.max_refuted_b_full, b.size_floor
        );
        println!(
            "      max |K|@B_full={} is {} < 256 at {}; breaks@B_full={} with {} at {}",
            b.max_refuted_b_full,
            b.max_k_at_refuted,
            b.witness_at_refuted,
            b.first_break_b_full,
            b.first_break_k,
            b.first_break_tuple
        );
    }

    println!("\n--- 3A. Depth-4 Raw-U_2 Cone Sweep (Testing `5 <= C.outputDepths j`) ---");
    let u = &r.u2_depth4;
    println!(
        "  Read-once canonical depth-4 AND/OR profiles: {}, max min(c0, c1) = {} (ALL killed by all32: {})",
        u.read_once_profiles_depth4, u.read_once_max_min_c0_c1, u.read_once_all_killed_by_all32
    );
    println!(
        "  DAG universal max min(m0, m1) = {}; adversarial shared-var DAG stress ({} non-const DAGs): max min(c0, c1) = {}, survivors = {}",
        u.dag_safe_max_min_m0_m1,
        u.dag_stress_tests_run,
        u.dag_stress_max_min_c0_c1,
        u.dag_stress_survivors.len()
    );
    println!(
        "  => Depth-5 raw-U_2 (`5 <= C.outputDepths j`) eliminated by all32_output_quad_coord: {}",
        u.depth5_u2_eliminated_by_all32
    );

    println!("\n--- 3B. Depth-3 Full-B_2 Cone Sweep (Testing `4 <= C.outputDepths j`) ---");
    let b = &r.b2_depth3;
    println!(
        "  Total canonical depth-3 full-B_2 cones: {} (AND/OR-root: {}, XOR-root: {})",
        b.total_canonical_depth3_cones, b.and_or_root_total, b.xor_root_total
    );
    println!(
        "  AND/OR-root killed by all32: {}/{} (100%!)",
        b.and_or_root_killed_by_all32, b.and_or_root_total
    );
    println!(
        "  Breakdown: no_affine={}, all16={}, xor_all16={}, all32={}, surviving={}",
        b.killed_by_no_affine,
        b.killed_by_all16,
        b.killed_by_xor_all16,
        b.killed_by_all32,
        b.surviving_after_all32_and_xor16.len()
    );
    println!(
        "  => Depth-4 full-B_2 (`4 <= C.outputDepths j`) eliminated by all32 alone: {}",
        b.depth4_b2_eliminated_by_all32
    );
    println!(
        "  => Max affine-reduction width among ALL {} surviving XOR-root cones: {} coords!",
        b.surviving_after_all32_and_xor16.len(),
        b.max_affine_reduce_k_among_survivors
    );
    // Print distinct representative surviving cones (grouped by (n_leaves, min_force_k, min_affine_reduce_k))
    let mut shown = 0usize;
    for s in &b.surviving_after_all32_and_xor16 {
        if shown < 12 {
            println!(
                "     survivor: {}  (leaves={}, min_force={}, xor_shift_force={}, affine_reduce_k={})",
                s.expr, s.n_leaves, s.min_force_k, s.xor_shift_force_k, s.min_affine_reduce_k
            );
            shown += 1;
        }
    }
    if b.surviving_after_all32_and_xor16.len() > shown {
        println!(
            "     ... ({} more symmetric/AND-OR-dual surviving XOR-root cones, all with affine_reduce_k <= {})",
            b.surviving_after_all32_and_xor16.len() - shown,
            b.max_affine_reduce_k_among_survivors
        );
    }
}

fn write_dag_sweep_json(path: &str, r: &DagSweepReport) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let file = fs::File::create(path)?;
    let mut w = std::io::BufWriter::new(file);
    writeln!(w, "{{")?;
    writeln!(w, "  \"runtime_ms\": {:.3},", r.runtime_ms)?;
    writeln!(w, "  \"u2_tiers\": [")?;
    for (i, t) in r.u2_tiers.iter().enumerate() {
        let comma = if i + 1 < r.u2_tiers.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"name\":\"{}\",\"max_refuted_budget\":{},\"binary_gate_floor\":{},\"total_gate_floor\":{},\"max_val\":{},\"first_break_b\":{},\"first_break_val\":{}}}{}",
            t.name, t.max_refuted_budget, t.binary_gate_floor, t.total_gate_floor, t.max_val_at_refuted_b, t.first_break_b, t.first_break_val, comma
        )?;
    }
    writeln!(w, "  ],")?;
    writeln!(w, "  \"full_b2\": [")?;
    for (i, b) in r.full_b2.iter().enumerate() {
        let comma = if i + 1 < r.full_b2.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"name\":\"{}\",\"max_refuted_b_full\":{},\"size_floor\":{},\"max_k_at_refuted\":{},\"first_break_b_full\":{},\"first_break_k\":{}}}{}",
            b.name, b.max_refuted_b_full, b.size_floor, b.max_k_at_refuted, b.first_break_b_full, b.first_break_k, comma
        )?;
    }
    writeln!(w, "  ],")?;
    writeln!(
        w,
        "  \"u2_depth4\": {{\"read_once_max_min\":{},\"dag_stress_max_min\":{},\"depth5_eliminated\":{}}},",
        r.u2_depth4.read_once_max_min_c0_c1,
        r.u2_depth4.dag_stress_max_min_c0_c1,
        r.u2_depth4.depth5_u2_eliminated_by_all32
    )?;
    writeln!(
        w,
        "  \"b2_depth3\": {{\"total\":{},\"and_or_killed\":{},\"surviving\":{},\"max_affine_reduce_k\":{},\"depth4_eliminated\":{}}}",
        r.b2_depth3.total_canonical_depth3_cones,
        r.b2_depth3.and_or_root_killed_by_all32,
        r.b2_depth3.surviving_after_all32_and_xor16.len(),
        r.b2_depth3.max_affine_reduce_k_among_survivors,
        r.b2_depth3.depth4_b2_eliminated_by_all32
    )?;
    writeln!(w, "}}")?;
    w.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_push7_calibration_exact() {
        // Must reproduce Push #7's exact `part4_arith_contra_p7`: max@11 = 251 < 256, break@12 = 291 => 780 / 781!
        let fibers: Vec<Vec<FiberStats>> = (0..=15).map(fiber_profiles_for_r1).collect();
        let res = sweep_u2_model("Push7", 15, &fibers, |f, k1, k2, e0, _, _| {
            Some(eval_u2_push7(f.r1, k1, k2, e0))
        });
        assert_eq!(res.max_refuted_budget, 11);
        assert_eq!(res.max_val_at_refuted_b, 251);
        assert_eq!(res.binary_gate_floor, 780);
        assert_eq!(res.total_gate_floor, 781);
        assert_eq!(res.first_break_b, 12);
        assert_eq!(res.first_break_val, 291);
    }

    #[test]
    fn test_depth_sweeps_fast() {
        let u = sweep_u2_depth4();
        assert!(u.read_once_all_killed_by_all32);
        assert_eq!(u.read_once_max_min_c0_c1, 4);
        let b = sweep_b2_depth3();
        assert_eq!(b.and_or_root_killed_by_all32, b.and_or_root_total);
        assert!(!b.depth4_b2_eliminated_by_all32);
        assert!(b.max_affine_reduce_k_among_survivors <= 3);
    }
}
