//! `g4-eraser` — 32-Core Time-Boxed Frontier Hunt for
//! `sketches/09-goldreich4-frontier-hunt.md` (Wave 19 Moonshot #3B — Fork 2B).
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores with `std::thread::scope`.
//!
//! Attacks the exact 1-resilient Goldreich-4 (`y_i = x_a ⊕ x_b ⊕ x_c x_d ⊕ c_i`) `N = m + 1`
//! brick wall exposed by Wave 18's `beam-eraser` — plus hub-heavy 4-probe Cell-Probe cheat sheets
//! (`Goldreich4_Hub`) and 2-resilient Goldreich-5 (`Goldreich4_DenseLin`: `x_a ⊕ x_b ⊕ x_c ⊕ x_d x_e`)
//! across `m ∈ {12, 16, 20, 24, 32, 48, 64}` and tight stretches `N ∈ {m+1, 1.1m, 1.25m, 1.5m, 2m}`:
//!
//! 1. **Strategy 1 — `2XOR-Collapse`:** Dynamic parity-weighted DSU linear-component contraction
//!    (`x_a = x_b ⊕ c` substituted back into quadratic `AND`s, `x^2 = x` annihilation, `AndForceOne`
//!    double-unit explosions, component-root hub pinning, causal proof pruning, `BeamNull`).
//! 2. **Strategy 2 — `Cycle-Beam`:** Shortest-cycle / `ker(L^T)` pure-quadratic cancellation +
//!    degree-2 subspace nulling (`Cycle-Null`) + Dickson rank-2 symplectic factorization
//!    (`Cycle-Factor` / `FactorForce`) + shallow cycle-guided hub pinning (`depth <= 4`).
//! 3. **Strategy 3 — `PolyBend-Proxy`:** Smooth polynomial bending (`x_c x_d -> t · x_c x_d` at
//!    `t ∈ {0.25, 0.50, 0.75, 1.00}`) + 1-dial (and 2-dial for Goldreich-5) cavity-clamped BP
//!    symmetry-breaking marginal estimator, benchmarked honestly against `ExactGreedy`, Wave 18
//!    `RawBP`, and `RandCoin` at `m = 12, 16`.
//! 4. **Strategy 4 — `Bounded-CDCL-Avoid`:** Time-boxed (`B_nodes <= 512`) Algebraic Clause-Learning
//!    Branch-and-Collapse combining `2XOR-Collapse` + dynamic RREF Gaussian substitution (mining
//!    derived units & 2-XORs from 3/4-XORs) + 1-gate & 2-hop shared-AND crosstalk star
//!    `FactorForce` + `BeamNull` + 1-step conflict lookahead + hardest-child-first + VSIDS
//!    conflict-pin activity + CDCL non-chronological backjumping!
//!
//! Every single certified witness from Strategies 1, 2, and 4 is checked by a 100% independent
//! zero-enumeration proof verifier (`verify_g4_tree`) across ALL `m <= 64`, AND exhaustively
//! checked against all `2^m` dial settings for ALL `m <= 16`!

use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::beam_eraser::{
    FactorGraphBp, QuadGate, QuadPrinter, gen_quad_printer, greedy_exact_freeze_quad,
    solve_split_branch_adaptive, verify_quad_avoided_exhaustive, verify_refutation_tree,
};

// ---------------------------------------------------------------------------
// Configuration & Utilities
// ---------------------------------------------------------------------------

pub struct G4EraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub trials: usize,
    pub node_budget: usize,
    pub max_m: usize,
}

impl Default for G4EraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/g4_eraser_report.json".to_string()),
            trials: 16,
            node_budget: 512,
            max_m: 64,
        }
    }
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

#[derive(Clone, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

fn parallel_map<T, R, F>(items: &[T], threads: usize, f: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    let n = items.len();
    if n == 0 {
        return Vec::new();
    }
    let n_workers = threads.max(1).min(n);
    if n_workers == 1 {
        return items.iter().map(f).collect();
    }
    let next_idx = AtomicUsize::new(0);
    let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
    let results_ptr = results.as_mut_ptr() as usize;

    std::thread::scope(|scope| {
        for _ in 0..n_workers {
            let next_ref = &next_idx;
            let f_ref = &f;
            scope.spawn(move || loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= n {
                    break;
                }
                let val = f_ref(&items[idx]);
                // SAFETY: each `idx` is uniquely claimed by a single thread via `fetch_add`.
                unsafe {
                    let slot = (results_ptr as *mut Option<R>).add(idx);
                    *slot = Some(val);
                }
            });
        }
    });
    results.into_iter().map(|o| o.unwrap()).collect()
}

fn hash_tag(s: &str) -> u64 {
    s.bytes().fold(0x1465_0FB0_739D_0383u64, |acc, b| {
        acc.wrapping_mul(1099511628211) ^ (b as u64)
    })
}

fn mean_opt(vals: &[f64]) -> Option<f64> {
    if vals.is_empty() {
        None
    } else {
        Some(vals.iter().sum::<f64>() / (vals.len() as f64))
    }
}

fn median_opt(vals: &[f64]) -> Option<f64> {
    if vals.is_empty() {
        return None;
    }
    let mut v = vals.to_vec();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let n = v.len();
    if n % 2 == 1 {
        Some(v[n / 2])
    } else {
        Some(0.5 * (v[n / 2 - 1] + v[n / 2]))
    }
}

/// Ordinary least-squares linear regression returning `(slope, R^2)`.
fn ols_slope_r2(xs: &[f64], ys: &[f64]) -> Option<(f64, f64)> {
    if xs.len() < 2 || xs.len() != ys.len() {
        return None;
    }
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut sxx = 0.0;
    let mut syy = 0.0;
    let mut sxy = 0.0;
    for i in 0..xs.len() {
        let dx = xs[i] - mx;
        let dy = ys[i] - my;
        sxx += dx * dx;
        syy += dy * dy;
        sxy += dx * dy;
    }
    if sxx <= 1e-18 {
        return None;
    }
    let slope = sxy / sxx;
    let r2 = if syy <= 1e-18 {
        1.0
    } else {
        (sxy * sxy) / (sxx * syy)
    };
    Some((slope, r2))
}

fn fit_power_law(pts: &[(f64, f64)]) -> Option<(f64, f64)> {
    let valid: Vec<(f64, f64)> = pts
        .iter()
        .copied()
        .filter(|&(x, y)| x > 0.0 && y > 0.0 && x.is_finite() && y.is_finite())
        .collect();
    let lx: Vec<f64> = valid.iter().map(|&(x, _)| x.ln()).collect();
    let ly: Vec<f64> = valid.iter().map(|&(_, y)| y.ln()).collect();
    ols_slope_r2(&lx, &ly)
}

/// Fit exponential growth rate `alpha` in `y ~ c * 2^(alpha * x)` returning `(alpha, R^2)`.
fn fit_exp_base2_rate(pts: &[(f64, f64)]) -> Option<(f64, f64)> {
    let valid: Vec<(f64, f64)> = pts
        .iter()
        .copied()
        .filter(|&(x, y)| y > 0.0 && x.is_finite() && y.is_finite())
        .collect();
    let xs: Vec<f64> = valid.iter().map(|&(x, _)| x).collect();
    let ly: Vec<f64> = valid.iter().map(|&(_, y)| y.log2()).collect();
    ols_slope_r2(&xs, &ly)
}

#[inline]
fn ordered_pair(a: usize, b: usize) -> (u8, u8) {
    if a < b {
        (a as u8, b as u8)
    } else {
        (b as u8, a as u8)
    }
}

#[inline]
fn d2_monomial_dim(m: usize) -> usize {
    m + m * m.saturating_sub(1) / 2
}

fn xor_sorted_vec(a: &mut Vec<usize>, b: &[usize]) {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    *a = out;
}

fn constraints_from_y_star(y_star: &[Option<bool>]) -> Vec<(usize, bool)> {
    y_star
        .iter()
        .enumerate()
        .filter_map(|(i, &o)| o.map(|b| (i, b)))
        .collect()
}

// ---------------------------------------------------------------------------
// Printer Family Generators (`Goldreich4_Unif`, `Goldreich4_Hub`, `Goldreich4_DenseLin`)
// ---------------------------------------------------------------------------

pub fn gen_g4_printer(family: &str, m: usize, n_out: usize, seed: u64) -> QuadPrinter {
    assert!((5..=64).contains(&m), "m must be in 5..=64");
    match family {
        "Goldreich3_Unif" | "Goldreich4_Unif" => gen_quad_printer(family, m, n_out, seed),
        "Goldreich4_Hub" => {
            // 20% of dials (secretly permuted so solvers must discover hubs!) host 70% of AND incidences.
            // Each output gate is `x_a ^ x_b ^ (x_c & x_d) ^ const_bit` on 4 distinct dials.
            let mut rng = SplitMix64::new(seed);
            let h = ((m + 2) / 5).max(2).min(m - 2);
            let mut perm: Vec<usize> = (0..m).collect();
            rng.shuffle(&mut perm);
            let hubs = &perm[..h];
            let spokes = &perm[h..];
            let mut gates = Vec::with_capacity(n_out);
            for _ in 0..n_out {
                let pick_and_var = |rng: &mut SplitMix64| -> usize {
                    if rng.next_f64() < 0.70 {
                        hubs[rng.next_usize(hubs.len())]
                    } else {
                        spokes[rng.next_usize(spokes.len())]
                    }
                };
                let c = pick_and_var(&mut rng);
                let mut d = pick_and_var(&mut rng);
                while d == c {
                    d = pick_and_var(&mut rng);
                }
                let mut a = rng.next_usize(m);
                while a == c || a == d {
                    a = rng.next_usize(m);
                }
                let mut b = rng.next_usize(m);
                while b == a || b == c || b == d {
                    b = rng.next_usize(m);
                }
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: (1u64 << a) | (1u64 << b),
                    const_bit,
                    quad_pairs: vec![ordered_pair(c, d)],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        "Goldreich4_DenseLin" => {
            // 2-resilient Goldreich-5: `x_a ^ x_b ^ x_c ^ (x_d & x_e) ^ const_bit` on 5 distinct dials.
            let mut rng = SplitMix64::new(seed);
            let mut gates = Vec::with_capacity(n_out);
            for _ in 0..n_out {
                let mut vs = [0usize; 5];
                for i in 0..5 {
                    loop {
                        let cand = rng.next_usize(m);
                        if !vs[..i].contains(&cand) {
                            vs[i] = cand;
                            break;
                        }
                    }
                }
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: (1u64 << vs[0]) | (1u64 << vs[1]) | (1u64 << vs[2]),
                    const_bit,
                    quad_pairs: vec![ordered_pair(vs[3], vs[4])],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        _ => panic!("unknown g4 printer family {family}"),
    }
}

// ---------------------------------------------------------------------------
// Parity-Weighted DSU (`WeightedDsu`) with Exact Uncompressed Provenance Tree
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DsuVal {
    Const(bool),
    Var(u8, bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DsuRes {
    Changed,
    Redundant,
    Contradiction,
}

/// Exact affine substitution store for proven units (`x_v = b`) and 2-XORs (`x_u = x_v ^ b`).
/// Maintains an uncompressed provenance forest recording the exact timestamp (`0` = branch path,
/// `step_id + 1` = leaf step `step_id`) of every merge and constant assignment!
#[derive(Clone, Debug)]
struct WeightedDsu {
    m: usize,
    parent: [u8; 64],
    parity: [bool; 64],
    is_const: [bool; 64],
    const_val: [bool; 64],
    /// Uncompressed provenance parent (`prov_parent[v] == v` until root `v` attaches to another root).
    prov_parent: [u8; 64],
    /// Timestamp when `v` attached to `prov_parent[v]` (`usize::MAX` if never attached).
    prov_edge_ts: [usize; 64],
    /// Timestamp when root `v` became constant (`usize::MAX` if never set const at this root).
    prov_const_ts: [usize; 64],
}

impl WeightedDsu {
    fn new(m: usize) -> Self {
        let mut parent = [0u8; 64];
        for (i, p) in parent.iter_mut().enumerate() {
            *p = i as u8;
        }
        Self {
            m,
            parent,
            parity: [false; 64],
            is_const: [false; 64],
            const_val: [false; 64],
            prov_parent: parent,
            prov_edge_ts: [usize::MAX; 64],
            prov_const_ts: [usize::MAX; 64],
        }
    }

    #[inline]
    fn resolve_ro(&self, v: usize) -> DsuVal {
        let mut cur = v;
        let mut acc = false;
        while self.parent[cur] as usize != cur {
            acc ^= self.parity[cur];
            cur = self.parent[cur] as usize;
        }
        if self.is_const[cur] {
            DsuVal::Const(self.const_val[cur] ^ acc)
        } else {
            DsuVal::Var(cur as u8, acc)
        }
    }

    fn set_const(&mut self, v: usize, val: bool, ts: usize) -> DsuRes {
        match self.resolve_ro(v) {
            DsuVal::Const(old) => {
                if old == val {
                    DsuRes::Redundant
                } else {
                    DsuRes::Contradiction
                }
            }
            DsuVal::Var(r, f) => {
                let ru = r as usize;
                self.is_const[ru] = true;
                self.const_val[ru] = val ^ f;
                self.prov_const_ts[ru] = ts;
                DsuRes::Changed
            }
        }
    }

    /// Add proven 2-XOR equation `x_u ^ x_v == rhs`.
    fn add_xor2(&mut self, u: usize, v: usize, rhs: bool, ts: usize) -> DsuRes {
        match (self.resolve_ro(u), self.resolve_ro(v)) {
            (DsuVal::Const(bu), DsuVal::Const(bv)) => {
                if (bu ^ bv) == rhs {
                    DsuRes::Redundant
                } else {
                    DsuRes::Contradiction
                }
            }
            (DsuVal::Const(bu), DsuVal::Var(rv, fv)) => {
                let r = rv as usize;
                self.is_const[r] = true;
                self.const_val[r] = bu ^ fv ^ rhs;
                self.prov_const_ts[r] = ts;
                DsuRes::Changed
            }
            (DsuVal::Var(ru, fu), DsuVal::Const(bv)) => {
                let r = ru as usize;
                self.is_const[r] = true;
                self.const_val[r] = bv ^ fu ^ rhs;
                self.prov_const_ts[r] = ts;
                DsuRes::Changed
            }
            (DsuVal::Var(ru, fu), DsuVal::Var(rv, fv)) => {
                if ru == rv {
                    if (fu ^ fv) == rhs {
                        DsuRes::Redundant
                    } else {
                        DsuRes::Contradiction
                    }
                } else {
                    let (small, big) = if ru < rv {
                        (ru as usize, rv as usize)
                    } else {
                        (rv as usize, ru as usize)
                    };
                    self.parent[big] = small as u8;
                    self.parity[big] = fu ^ fv ^ rhs;
                    self.prov_parent[big] = small as u8;
                    self.prov_edge_ts[big] = ts;
                    DsuRes::Changed
                }
            }
        }
    }

    /// Apply current affine substitution to linear equation `mask · x == rhs`.
    #[inline]
    fn apply_lin(&self, mut mask: u64, mut rhs: bool) -> (u64, bool) {
        let mut out_mask = 0u64;
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            match self.resolve_ro(v) {
                DsuVal::Const(b) => rhs ^= b,
                DsuVal::Var(r, f) => {
                    rhs ^= f;
                    out_mask ^= 1u64 << r;
                }
            }
        }
        (out_mask, rhs)
    }

    /// Apply current affine substitution to `QuadGate` with exact `x^2 = x` collapse & XOR pair cancel!
    fn apply_gate(&self, g: &QuadGate) -> QuadGate {
        let (mut lin, mut c) = self.apply_lin(g.lin_mask, g.const_bit);
        let mut pairs: Vec<(u8, u8)> = Vec::with_capacity(g.quad_pairs.len());
        for &(u, v) in &g.quad_pairs {
            match (self.resolve_ro(u as usize), self.resolve_ro(v as usize)) {
                (DsuVal::Const(bu), DsuVal::Const(bv)) => {
                    if bu && bv {
                        c ^= true;
                    }
                }
                (DsuVal::Const(bu), DsuVal::Var(rv, fv)) => {
                    if bu {
                        c ^= fv;
                        lin ^= 1u64 << rv;
                    }
                }
                (DsuVal::Var(ru, fu), DsuVal::Const(bv)) => {
                    if bv {
                        c ^= fu;
                        lin ^= 1u64 << ru;
                    }
                }
                (DsuVal::Var(ru, fu), DsuVal::Var(rv, fv)) => {
                    if ru == rv {
                        // (x_r ^ fu)(x_r ^ fv) = (1 ^ fu ^ fv) x_r ^ (fu & fv)
                        if fu && fv {
                            c ^= true;
                        }
                        if !(fu ^ fv) {
                            lin ^= 1u64 << ru;
                        }
                    } else {
                        // (x_ru ^ fu)(x_rv ^ fv) = x_ru x_rv ^ fv x_ru ^ fu x_rv ^ (fu & fv)
                        if fu && fv {
                            c ^= true;
                        }
                        if fv {
                            lin ^= 1u64 << ru;
                        }
                        if fu {
                            lin ^= 1u64 << rv;
                        }
                        let pair = ordered_pair(ru as usize, rv as usize);
                        if let Some(pos) = pairs.iter().position(|&p| p == pair) {
                            pairs.swap_remove(pos);
                        } else {
                            pairs.push(pair);
                        }
                    }
                }
            }
        }
        pairs.sort_unstable();
        QuadGate {
            lin_mask: lin,
            const_bit: c,
            quad_pairs: pairs,
        }
    }

    /// Collect all leaf-step timestamps (`>= 1` and `< before_ts`) on variable `v`'s provenance path.
    fn trace_var_deps(&self, v: usize, before_ts: usize, out: &mut Vec<usize>) {
        let mut cur = v;
        loop {
            let ets = self.prov_edge_ts[cur];
            if ets < before_ts {
                if ets >= 1 {
                    out.push(ets - 1);
                }
                let next = self.prov_parent[cur] as usize;
                if next == cur {
                    break;
                }
                cur = next;
            } else {
                let cts = self.prov_const_ts[cur];
                if cts < before_ts && cts >= 1 {
                    out.push(cts - 1);
                }
                break;
            }
        }
    }

    #[allow(dead_code)]
    fn free_root_count(&self) -> usize {
        let mut cnt = 0usize;
        for v in 0..self.m {
            if self.parent[v] as usize == v && !self.is_const[v] {
                cnt += 1;
            }
        }
        cnt
    }
}

// ---------------------------------------------------------------------------
// Polynomial Multiplication & Exact Dickson Rank-2 Symplectic Factorization
// ---------------------------------------------------------------------------

/// Exact ANF of `(l1_mask · x ^ l1_const) * (l2_mask · x ^ l2_const) ^ 1` over `GF(2)[x]/(x_i^2 - x_i)`.
fn poly_product_xor_one(l1_mask: u64, l1_const: bool, l2_mask: u64, l2_const: bool) -> QuadGate {
    let const_bit = (l1_const && l2_const) ^ true;
    let mut lin_mask = l1_mask & l2_mask;
    if l2_const {
        lin_mask ^= l1_mask;
    }
    if l1_const {
        lin_mask ^= l2_mask;
    }
    let mut pairs = Vec::new();
    let union = l1_mask | l2_mask;
    let mut vars = [0u8; 64];
    let mut nv = 0usize;
    let mut tmp = union;
    while tmp != 0 {
        let b = tmp.trailing_zeros() as u8;
        tmp &= tmp - 1;
        vars[nv] = b;
        nv += 1;
    }
    for i in 0..nv {
        let u = vars[i];
        let a_u = ((l1_mask >> u) & 1) != 0;
        let b_u = ((l2_mask >> u) & 1) != 0;
        for &v in &vars[(i + 1)..nv] {
            let a_v = ((l1_mask >> v) & 1) != 0;
            let b_v = ((l2_mask >> v) & 1) != 0;
            if (a_u && b_v) ^ (a_v && b_u) {
                pairs.push((u, v));
            }
        }
    }
    QuadGate {
        lin_mask,
        const_bit,
        quad_pairs: pairs,
    }
}

fn xor_poly_into(acc: &mut QuadGate, g: &QuadGate) {
    acc.const_bit ^= g.const_bit;
    acc.lin_mask ^= g.lin_mask;
    for &pair in &g.quad_pairs {
        if let Some(pos) = acc.quad_pairs.iter().position(|&p| p == pair) {
            acc.quad_pairs.swap_remove(pos);
        } else {
            acc.quad_pairs.push(pair);
        }
    }
}

#[derive(Clone, Debug)]
struct FactorMatch {
    l1_mask: u64,
    l1_const: bool,
    l2_mask: u64,
    l2_const: bool,
    /// Constant offset `c0` such that `p ^ lin_refs == (l1 · x ^ c1)(l2 · x ^ c2) ^ c0`.
    c0: bool,
    #[allow(dead_code)]
    lin_refs: Vec<usize>,
}

/// Exact `O(m)` Dickson rank-2 symplectic factorizer: tests whether `p` (optionally modulo `rref`)
/// equals `(l1 · x ^ c1)(l2 · x ^ c2) ^ c0` over `GF(2)`!
fn try_factor_rank2(p: &QuadGate, rref: Option<&LinBankRref>) -> Option<FactorMatch> {
    if p.quad_pairs.is_empty() {
        return None;
    }
    let mut adj = [0u64; 64];
    for &(u, v) in &p.quad_pairs {
        adj[u as usize] |= 1u64 << v;
        adj[v as usize] |= 1u64 << u;
    }

    let mut r1 = 0u64;
    let mut r2 = 0u64;
    for &row in &adj {
        if row == 0 {
            continue;
        }
        if r1 == 0 {
            r1 = row;
        } else if row != r1 {
            if r2 == 0 {
                r2 = row;
            } else if row != r2 && row != (r1 ^ r2) {
                return None;
            }
        }
    }
    if r1 == 0 || r2 == 0 {
        return None;
    }
    let r3 = r1 ^ r2;

    // Verify all 3 candidate basis pairs for `(a, b)` in `{(r1, r2), (r1, r3), (r2, r3)}`.
    let basis_pairs = [(r1, r2), (r1, r3), (r2, r3)];
    for &(a, b) in &basis_pairs {
        if a == 0 || b == 0 {
            continue;
        }
        // Verify quadratic part `a b^T ^ b a^T == adj` exactly.
        let mut quad_ok = true;
        for (i, &row) in adj.iter().enumerate() {
            let ai = ((a >> i) & 1) != 0;
            let bi = ((b >> i) & 1) != 0;
            let expected = (if ai { b } else { 0 }) ^ (if bi { a } else { 0 });
            let expected_no_diag = expected & !(1u64 << i);
            if expected_no_diag != row {
                quad_ok = false;
                break;
            }
        }
        if !quad_ok {
            continue;
        }
        for &(c1, c2) in &[(false, false), (false, true), (true, false), (true, true)] {
            let lin_ab =
                (if c2 { a } else { 0 }) ^ (if c1 { b } else { 0 }) ^ (a & b);
            let diff = p.lin_mask ^ lin_ab;
            if diff == 0 {
                return Some(FactorMatch {
                    l1_mask: a,
                    l1_const: c1,
                    l2_mask: b,
                    l2_const: c2,
                    c0: p.const_bit ^ (c1 && c2),
                    lin_refs: Vec::new(),
                });
            } else if let Some(rr) = rref {
                if let Some((delta, refs)) = rr.predict(diff) {
                    return Some(FactorMatch {
                        l1_mask: a,
                        l1_const: c1,
                        l2_mask: b,
                        l2_const: c2,
                        c0: p.const_bit ^ (c1 && c2) ^ delta,
                        lin_refs: refs,
                    });
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Self-Verifying Refutation Tree Certificates (`G4RefutationTree`) & Independent Verifier
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum G4LeafStep {
    /// XOR `dsu`-reduced ANFs of `pins` (`g_p ^ y_star[p]`) and `lin_refs` (`lin_bank[k]`).
    /// Must cancel ALL quadratic monomials; proves `lin_mask · x == const_bit` (or `0 = 1`!).
    LinearDerive {
        pins: Vec<usize>,
        lin_refs: Vec<usize>,
    },
    /// XOR `dsu`-reduced ANFs of `pins` and `lin_refs`.
    /// Must identically equal `(l1_mask · x ^ l1_const) * (l2_mask · x ^ l2_const) ^ 1`.
    /// Unconditionally proves BOTH `l1_mask · x == !l1_const` AND `l2_mask · x == !l2_const`!
    FactorForce {
        pins: Vec<usize>,
        lin_refs: Vec<usize>,
        l1_mask: u64,
        l1_const: bool,
        l2_mask: u64,
        l2_const: bool,
    },
}

#[derive(Clone, Debug)]
pub enum G4RefutationTree {
    Leaf {
        steps: Vec<G4LeafStep>,
    },
    Branch {
        var: u8,
        zero: Box<G4RefutationTree>,
        one: Box<G4RefutationTree>,
    },
}

impl G4RefutationTree {
    pub fn depth(&self) -> usize {
        match self {
            G4RefutationTree::Leaf { .. } => 0,
            G4RefutationTree::Branch { zero, one, .. } => 1 + zero.depth().max(one.depth()),
        }
    }

    pub fn leaves(&self) -> usize {
        match self {
            G4RefutationTree::Leaf { .. } => 1,
            G4RefutationTree::Branch { zero, one, .. } => zero.leaves() + one.leaves(),
        }
    }

    pub fn collect_pins(&self, out: &mut HashSet<usize>) {
        match self {
            G4RefutationTree::Leaf { steps } => {
                for st in steps {
                    match st {
                        G4LeafStep::LinearDerive { pins, .. }
                        | G4LeafStep::FactorForce { pins, .. } => {
                            for &p in pins {
                                out.insert(p);
                            }
                        }
                    }
                }
            }
            G4RefutationTree::Branch { zero, one, .. } => {
                zero.collect_pins(out);
                one.collect_pins(out);
            }
        }
    }

    /// Bitmask of all original dials touched by ANY gate pin or internal branch in this subtree!
    pub fn var_mask(&self, printer: &QuadPrinter) -> u64 {
        match self {
            G4RefutationTree::Leaf { steps } => {
                let mut msk = 0u64;
                for st in steps {
                    match st {
                        G4LeafStep::LinearDerive { pins, .. }
                        | G4LeafStep::FactorForce { pins, .. } => {
                            for &p in pins {
                                msk |= printer.gates[p].var_mask();
                            }
                        }
                    }
                }
                msk
            }
            G4RefutationTree::Branch { var, zero, one } => {
                (1u64 << (*var as usize)) | zero.var_mask(printer) | one.var_mask(printer)
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SolverStats {
    pub nodes_visited: usize,
    pub backjumps: usize,
    pub xor2_contractions: usize,
    pub factor_forces: usize,
    pub rref_mined: usize,
}

#[derive(Clone, Debug)]
pub struct G4Witness {
    pub y_star: Vec<Option<bool>>,
    pub tree: G4RefutationTree,
    #[allow(dead_code)]
    pub k_star: usize,
    pub pins_used: usize,
    pub tree_depth: usize,
    pub tree_leaves: usize,
    pub stats: SolverStats,
}

/// Independent step-by-step verifier for one leaf under initial branch `dsu`.
fn verify_leaf_steps(
    printer: &QuadPrinter,
    y_star: &[Option<bool>],
    steps: &[G4LeafStep],
    init_dsu: &WeightedDsu,
) -> bool {
    let n_out = printer.gates.len();
    let mut dsu = init_dsu.clone();
    let mut lin_bank: Vec<(u64, bool)> = Vec::new();

    for (step_idx, step) in steps.iter().enumerate() {
        let ts = step_idx + 1;
        match step {
            G4LeafStep::LinearDerive { pins, lin_refs } => {
                let mut seen_p = HashSet::new();
                let mut acc = QuadGate {
                    lin_mask: 0,
                    const_bit: false,
                    quad_pairs: Vec::new(),
                };
                for &p in pins {
                    if p >= n_out || !seen_p.insert(p) {
                        return false;
                    }
                    let Some(yb) = y_star[p] else {
                        return false;
                    };
                    let mut rg = dsu.apply_gate(&printer.gates[p]);
                    rg.const_bit ^= yb;
                    xor_poly_into(&mut acc, &rg);
                }
                let mut seen_l = HashSet::new();
                for &k in lin_refs {
                    if k >= lin_bank.len() || !seen_l.insert(k) {
                        return false;
                    }
                    let (lm, lr) = dsu.apply_lin(lin_bank[k].0, lin_bank[k].1);
                    acc.lin_mask ^= lm;
                    acc.const_bit ^= lr;
                }
                if !acc.quad_pairs.is_empty() {
                    return false;
                }
                let (lm, rhs) = (acc.lin_mask, acc.const_bit);
                if lm == 0 {
                    if rhs {
                        return true;
                    }
                    lin_bank.push((0, false));
                } else if lm.count_ones() == 1 {
                    let v = lm.trailing_zeros() as usize;
                    if dsu.set_const(v, rhs, ts) == DsuRes::Contradiction {
                        return true;
                    }
                    lin_bank.push((lm, rhs));
                } else if lm.count_ones() == 2 {
                    let u = lm.trailing_zeros() as usize;
                    let v = (lm ^ (1u64 << u)).trailing_zeros() as usize;
                    if dsu.add_xor2(u, v, rhs, ts) == DsuRes::Contradiction {
                        return true;
                    }
                    lin_bank.push((lm, rhs));
                } else {
                    lin_bank.push((lm, rhs));
                }
            }
            G4LeafStep::FactorForce {
                pins,
                lin_refs,
                l1_mask,
                l1_const,
                l2_mask,
                l2_const,
            } => {
                if *l1_mask == 0 || *l2_mask == 0 {
                    return false;
                }
                let mut seen_p = HashSet::new();
                let mut acc = QuadGate {
                    lin_mask: 0,
                    const_bit: false,
                    quad_pairs: Vec::new(),
                };
                for &p in pins {
                    if p >= n_out || !seen_p.insert(p) {
                        return false;
                    }
                    let Some(yb) = y_star[p] else {
                        return false;
                    };
                    let mut rg = dsu.apply_gate(&printer.gates[p]);
                    rg.const_bit ^= yb;
                    xor_poly_into(&mut acc, &rg);
                }
                let mut seen_l = HashSet::new();
                for &k in lin_refs {
                    if k >= lin_bank.len() || !seen_l.insert(k) {
                        return false;
                    }
                    let (lm, lr) = dsu.apply_lin(lin_bank[k].0, lin_bank[k].1);
                    acc.lin_mask ^= lm;
                    acc.const_bit ^= lr;
                }
                acc.quad_pairs.sort_unstable();
                let expected = poly_product_xor_one(*l1_mask, *l1_const, *l2_mask, *l2_const);
                if acc.const_bit != expected.const_bit
                    || acc.lin_mask != expected.lin_mask
                    || acc.quad_pairs != expected.quad_pairs
                {
                    return false;
                }
                // Soundly derive BOTH linear equations: `l1 · x = !l1_const` AND `l2 · x = !l2_const`!
                for (raw_m, raw_r) in [(*l1_mask, !*l1_const), (*l2_mask, !*l2_const)] {
                    let (lm, rhs) = dsu.apply_lin(raw_m, raw_r);
                    if lm == 0 {
                        if rhs {
                            return true;
                        }
                        lin_bank.push((0, false));
                    } else if lm.count_ones() == 1 {
                        let v = lm.trailing_zeros() as usize;
                        if dsu.set_const(v, rhs, ts) == DsuRes::Contradiction {
                            return true;
                        }
                        lin_bank.push((lm, rhs));
                    } else if lm.count_ones() == 2 {
                        let u = lm.trailing_zeros() as usize;
                        let v = (lm ^ (1u64 << u)).trailing_zeros() as usize;
                        if dsu.add_xor2(u, v, rhs, ts) == DsuRes::Contradiction {
                            return true;
                        }
                        lin_bank.push((lm, rhs));
                    } else {
                        lin_bank.push((lm, rhs));
                    }
                }
            }
        }
    }
    false
}

/// 100% independent zero-enumeration machine verifier for any `G4Witness`!
pub fn verify_g4_tree(printer: &QuadPrinter, wit: &G4Witness) -> bool {
    if wit.y_star.len() != printer.gates.len() {
        return false;
    }
    fn rec(
        printer: &QuadPrinter,
        y_star: &[Option<bool>],
        node: &G4RefutationTree,
        dsu: &WeightedDsu,
    ) -> bool {
        match node {
            G4RefutationTree::Branch { var, zero, one } => {
                let v = *var as usize;
                if v >= printer.m {
                    return false;
                }
                if matches!(dsu.resolve_ro(v), DsuVal::Const(_)) {
                    return false;
                }
                let mut d0 = dsu.clone();
                if d0.set_const(v, false, 0) == DsuRes::Contradiction {
                    return false;
                }
                let mut d1 = dsu.clone();
                if d1.set_const(v, true, 0) == DsuRes::Contradiction {
                    return false;
                }
                rec(printer, y_star, zero, &d0) && rec(printer, y_star, one, &d1)
            }
            G4RefutationTree::Leaf { steps } => verify_leaf_steps(printer, y_star, steps, dsu),
        }
    }
    let root_dsu = WeightedDsu::new(printer.m);
    rec(printer, &wit.y_star, &wit.tree, &root_dsu)
}

// ---------------------------------------------------------------------------
// Incremental 64-Bit RREF (`LinBankRref`) & Sparse BeamNull with `lin_refs`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RrefStatus {
    Independent,
    Redundant,
    Inconsistent,
}

#[derive(Clone, Debug)]
struct LinBankRref {
    /// `basis[p] = Some((row_mask, rhs, sorted_lin_refs))` in full Reduced Row Echelon Form!
    basis: [Option<(u64, bool, Vec<usize>)>; 64],
    rank: usize,
}

impl LinBankRref {
    fn new() -> Self {
        Self {
            basis: [const { None }; 64],
            rank: 0,
        }
    }

    /// Reduce `row` modulo RREF pivots; returns `(residual_mask, rhs_xor, used_lin_refs)`.
    fn reduce(&self, mut row: u64) -> (u64, bool, Vec<usize>) {
        let mut rhs = false;
        let mut prov = Vec::new();
        let mut scan = row;
        while scan != 0 {
            let p = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            if let Some((brow, brhs, bprov)) = &self.basis[p] {
                if ((row >> p) & 1) != 0 {
                    row ^= *brow;
                    rhs ^= *brhs;
                    xor_sorted_vec(&mut prov, bprov);
                }
            }
        }
        (row, rhs, prov)
    }

    /// Fast residual mask only (zero allocation!) for grouping 2-hop shared-AND crosstalk stars!
    #[inline]
    fn reduce_mask_only(&self, mut row: u64) -> u64 {
        let mut scan = row;
        while scan != 0 {
            let p = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            if let Some((brow, _, _)) = &self.basis[p] {
                if ((row >> p) & 1) != 0 {
                    row ^= *brow;
                }
            }
        }
        row
    }

    fn predict(&self, row: u64) -> Option<(bool, Vec<usize>)> {
        let (rem, rhs, prov) = self.reduce(row);
        if rem == 0 {
            Some((rhs, prov))
        } else {
            None
        }
    }

    fn insert(&mut self, mut row: u64, mut rhs: bool, mut prov: Vec<usize>) -> (RrefStatus, Vec<usize>) {
        while row != 0 {
            let p = row.trailing_zeros() as usize;
            if let Some((brow, brhs, bprov)) = &self.basis[p] {
                row ^= *brow;
                rhs ^= *brhs;
                xor_sorted_vec(&mut prov, bprov);
            } else {
                // Reduce higher pivot bits out of `row`.
                let mut rest = row & !(1u64 << p);
                while rest != 0 {
                    let q = rest.trailing_zeros() as usize;
                    rest &= rest - 1;
                    if let Some((brow, brhs, bprov)) = &self.basis[q] {
                        row ^= *brow;
                        rhs ^= *brhs;
                        xor_sorted_vec(&mut prov, bprov);
                    }
                }
                // Back-substitute pivot `p` out of all lower rows!
                let pmask = 1u64 << p;
                for q in 0..p {
                    if let Some((brow, brhs, bprov)) = &mut self.basis[q] {
                        if (*brow & pmask) != 0 {
                            *brow ^= row;
                            *brhs ^= rhs;
                            xor_sorted_vec(bprov, &prov);
                        }
                    }
                }
                self.basis[p] = Some((row, rhs, prov));
                self.rank += 1;
                return (RrefStatus::Independent, Vec::new());
            }
        }
        if rhs {
            (RrefStatus::Inconsistent, prov)
        } else {
            (RrefStatus::Redundant, Vec::new())
        }
    }

    /// Mine any single RREF row or pairwise XOR of two RREF rows with weight `<= 2` (unit or 2-XOR)!
    fn find_derived_low_weight(&self, m: usize) -> Option<(u64, bool, Vec<usize>)> {
        let mut rows: Vec<(u64, bool, usize)> = Vec::with_capacity(self.rank);
        for p in 0..m {
            if let Some((brow, brhs, bprov)) = &self.basis[p] {
                let w = brow.count_ones();
                if w == 1 || w == 2 {
                    return Some((*brow, *brhs, bprov.clone()));
                }
                rows.push((*brow, *brhs, p));
            }
        }
        // Pairwise XOR search (O(rank^2) single-u64 popcounts = ~1 microsecond for rank <= 64!).
        let nr = rows.len();
        let mut best_2xor: Option<(u64, bool, usize, usize)> = None;
        for i in 0..nr {
            let (ri, bi, pi) = rows[i];
            for &(rj, bj, pj) in &rows[(i + 1)..nr] {
                let x = ri ^ rj;
                let w = x.count_ones();
                if w == 1 {
                    let mut prov = self.basis[pi].as_ref().unwrap().2.clone();
                    xor_sorted_vec(&mut prov, &self.basis[pj].as_ref().unwrap().2);
                    return Some((x, bi ^ bj, prov));
                } else if w == 2 && best_2xor.is_none() {
                    best_2xor = Some((x, bi ^ bj, pi, pj));
                }
            }
        }
        if let Some((x, b, pi, pj)) = best_2xor {
            let mut prov = self.basis[pi].as_ref().unwrap().2.clone();
            xor_sorted_vec(&mut prov, &self.basis[pj].as_ref().unwrap().2);
            return Some((x, b, prov));
        }
        None
    }
}

/// Sparse single-quad `BeamNull` tracking BOTH original `pins` AND `lin_bank` `lin_refs`!
struct SparseBeamNullWithLin {
    quad_pivots: HashMap<(u8, u8), (u64, bool, usize)>,
    lin_pivots: [Option<(u64, bool, Vec<usize>, Vec<usize>)>; 64],
}

impl SparseBeamNullWithLin {
    fn from_rref(rref: &LinBankRref) -> Self {
        let mut eng = Self {
            quad_pivots: HashMap::new(),
            lin_pivots: [const { None }; 64],
        };
        for p in 0..64 {
            if let Some((row, rhs, refs)) = &rref.basis[p] {
                let _ = eng.insert_lin(*row, *rhs, Vec::new(), refs.clone());
            }
        }
        eng
    }

    fn predict_lin(&self, mut row: u64) -> Option<(bool, Vec<usize>, Vec<usize>)> {
        let mut rhs = false;
        let mut pins = Vec::new();
        let mut lrefs = Vec::new();
        while row != 0 {
            let bit = row.trailing_zeros() as usize;
            if let Some((brow, brhs, bpins, brefs)) = &self.lin_pivots[bit] {
                row ^= *brow;
                rhs ^= *brhs;
                xor_sorted_vec(&mut pins, bpins);
                xor_sorted_vec(&mut lrefs, brefs);
            } else {
                return None;
            }
        }
        Some((rhs, pins, lrefs))
    }

    fn insert_lin(
        &mut self,
        mut row: u64,
        mut rhs: bool,
        mut pins: Vec<usize>,
        mut lrefs: Vec<usize>,
    ) -> Option<(Vec<usize>, Vec<usize>)> {
        while row != 0 {
            let bit = row.trailing_zeros() as usize;
            if let Some((brow, brhs, bpins, brefs)) = &self.lin_pivots[bit] {
                row ^= *brow;
                rhs ^= *brhs;
                xor_sorted_vec(&mut pins, bpins);
                xor_sorted_vec(&mut lrefs, brefs);
            } else {
                self.lin_pivots[bit] = Some((row, rhs, pins, lrefs));
                return None;
            }
        }
        if rhs {
            Some((pins, lrefs))
        } else {
            None
        }
    }

    fn predict_gate(&self, g: &QuadGate) -> Option<(bool, Vec<usize>, Vec<usize>)> {
        debug_assert!(g.quad_pairs.len() <= 1);
        let (lin_vec, base_rhs, base_pin) = if let Some(&pair) = g.quad_pairs.first() {
            let &(p_lin, p_rhs, p_pin) = self.quad_pivots.get(&pair)?;
            (g.lin_mask ^ p_lin, p_rhs, Some(p_pin))
        } else {
            (g.lin_mask, false, None)
        };
        let (lin_rhs, mut pins, lrefs) = self.predict_lin(lin_vec)?;
        if let Some(pp) = base_pin {
            xor_sorted_vec(&mut pins, &[pp]);
        }
        Some((g.const_bit ^ base_rhs ^ lin_rhs, pins, lrefs))
    }

    /// Insert gate `g == y_bit`; returns `Some((cert_pins, cert_lin_refs))` if `0 = 1` contradiction!
    fn insert_gate(
        &mut self,
        g: &QuadGate,
        y_bit: bool,
        pin_id: usize,
    ) -> Option<(Vec<usize>, Vec<usize>)> {
        debug_assert!(g.quad_pairs.len() <= 1);
        if let Some(&pair) = g.quad_pairs.first() {
            if let Some(&(p_lin, p_rhs, p_pin)) = self.quad_pivots.get(&pair) {
                let lin_vec = g.lin_mask ^ p_lin;
                let rhs = g.const_bit ^ y_bit ^ p_rhs;
                let pins = if p_pin < pin_id {
                    vec![p_pin, pin_id]
                } else {
                    vec![pin_id, p_pin]
                };
                self.insert_lin(lin_vec, rhs, pins, Vec::new())
            } else {
                self.quad_pivots
                    .insert(pair, (g.lin_mask, g.const_bit ^ y_bit, pin_id));
                None
            }
        } else {
            self.insert_lin(g.lin_mask, g.const_bit ^ y_bit, vec![pin_id], Vec::new())
        }
    }
}

// ---------------------------------------------------------------------------
// Leaf Proof Tracer & Exact Causal Proof Pruner
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct LeafTrace {
    dsu: WeightedDsu,
    lin_bank: Vec<(u64, bool)>,
    bank_producer: Vec<usize>,
    steps: Vec<G4LeafStep>,
    step_read_vars: Vec<u64>,
    rref: LinBankRref,
    rref_dirty: bool,
    refuted: bool,
    // Diagnostics
    xor2_merges: usize,
    factor_forces: usize,
    rref_mined: usize,
}

impl LeafTrace {
    fn new(_m: usize, init_dsu: WeightedDsu) -> Self {
        Self {
            dsu: init_dsu,
            lin_bank: Vec::new(),
            bank_producer: Vec::new(),
            steps: Vec::new(),
            step_read_vars: Vec::new(),
            rref: LinBankRref::new(),
            rref_dirty: false,
            refuted: false,
            xor2_merges: 0,
            factor_forces: 0,
            rref_mined: 0,
        }
    }

    fn ensure_rref(&mut self) -> Option<Vec<usize>> {
        if !self.rref_dirty {
            return None;
        }
        self.rref = LinBankRref::new();
        self.rref_dirty = false;
        for (k, &(raw_m, raw_r)) in self.lin_bank.iter().enumerate() {
            let (lm, rhs) = self.dsu.apply_lin(raw_m, raw_r);
            if lm == 0 {
                if rhs {
                    return Some(vec![k]);
                }
                continue;
            }
            let (st, prov) = self.rref.insert(lm, rhs, vec![k]);
            if st == RrefStatus::Inconsistent {
                return Some(prov);
            }
        }
        None
    }

    /// Emit a `LinearDerive` step (returns `true` if `0 = 1` contradiction was reached!).
    fn emit_linear_derive(
        &mut self,
        printer: &QuadPrinter,
        y_lookup: &impl Fn(usize) -> Option<bool>,
        mut pins: Vec<usize>,
        mut lin_refs: Vec<usize>,
    ) -> bool {
        if self.refuted {
            return true;
        }
        pins.sort_unstable();
        pins.dedup();
        lin_refs.sort_unstable();
        lin_refs.dedup();

        let mut read_vars = 0u64;
        let mut acc = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: Vec::new(),
        };
        for &p in &pins {
            read_vars |= printer.gates[p].var_mask();
            let yb = y_lookup(p).expect("emit_linear_derive pin must have y bit");
            let mut rg = self.dsu.apply_gate(&printer.gates[p]);
            rg.const_bit ^= yb;
            xor_poly_into(&mut acc, &rg);
        }
        for &k in &lin_refs {
            read_vars |= self.lin_bank[k].0;
            let (lm, lr) = self.dsu.apply_lin(self.lin_bank[k].0, self.lin_bank[k].1);
            acc.lin_mask ^= lm;
            acc.const_bit ^= lr;
        }
        debug_assert!(
            acc.quad_pairs.is_empty(),
            "LinearDerive must cancel all quadratic terms"
        );

        let step_id = self.steps.len();
        let ts = step_id + 1;
        self.steps.push(G4LeafStep::LinearDerive { pins, lin_refs });
        self.step_read_vars.push(read_vars);

        let (lm, rhs) = (acc.lin_mask, acc.const_bit);
        if lm == 0 {
            if rhs {
                self.refuted = true;
                return true;
            }
            self.lin_bank.push((0, false));
            self.bank_producer.push(step_id);
            return false;
        }
        let bank_idx = self.lin_bank.len();
        self.lin_bank.push((lm, rhs));
        self.bank_producer.push(step_id);

        let w = lm.count_ones();
        if w == 1 {
            let v = lm.trailing_zeros() as usize;
            match self.dsu.set_const(v, rhs, ts) {
                DsuRes::Contradiction => {
                    self.refuted = true;
                    return true;
                }
                DsuRes::Changed => self.rref_dirty = true,
                DsuRes::Redundant => {}
            }
        } else if w == 2 {
            let u = lm.trailing_zeros() as usize;
            let v = (lm ^ (1u64 << u)).trailing_zeros() as usize;
            match self.dsu.add_xor2(u, v, rhs, ts) {
                DsuRes::Contradiction => {
                    self.refuted = true;
                    return true;
                }
                DsuRes::Changed => {
                    self.xor2_merges += 1;
                    self.rref_dirty = true;
                }
                DsuRes::Redundant => {}
            }
        } else if !self.rref_dirty {
            let (st, prov) = self.rref.insert(lm, rhs, vec![bank_idx]);
            if st == RrefStatus::Inconsistent {
                return self.emit_linear_derive(printer, y_lookup, Vec::new(), prov);
            }
        }
        false
    }

    /// Emit a `FactorForce` step (returns `true` if `0 = 1` contradiction was reached!).
    fn emit_factor_force(
        &mut self,
        printer: &QuadPrinter,
        y_lookup: &impl Fn(usize) -> Option<bool>,
        mut pins: Vec<usize>,
        mut lin_refs: Vec<usize>,
        l1_mask: u64,
        l1_const: bool,
        l2_mask: u64,
        l2_const: bool,
    ) -> bool {
        if self.refuted {
            return true;
        }
        pins.sort_unstable();
        pins.dedup();
        lin_refs.sort_unstable();
        lin_refs.dedup();

        let mut read_vars = 0u64;
        for &p in &pins {
            read_vars |= printer.gates[p].var_mask();
        }
        for &k in &lin_refs {
            read_vars |= self.lin_bank[k].0;
        }

        let step_id = self.steps.len();
        let ts = step_id + 1;
        self.steps.push(G4LeafStep::FactorForce {
            pins,
            lin_refs,
            l1_mask,
            l1_const,
            l2_mask,
            l2_const,
        });
        self.step_read_vars.push(read_vars);
        self.factor_forces += 1;

        for (raw_m, raw_r) in [(l1_mask, !l1_const), (l2_mask, !l2_const)] {
            let (lm, rhs) = self.dsu.apply_lin(raw_m, raw_r);
            if lm == 0 {
                if rhs {
                    self.refuted = true;
                    return true;
                }
                self.lin_bank.push((0, false));
                self.bank_producer.push(step_id);
                continue;
            }
            let bank_idx = self.lin_bank.len();
            self.lin_bank.push((lm, rhs));
            self.bank_producer.push(step_id);
            let w = lm.count_ones();
            if w == 1 {
                let v = lm.trailing_zeros() as usize;
                match self.dsu.set_const(v, rhs, ts) {
                    DsuRes::Contradiction => {
                        self.refuted = true;
                        return true;
                    }
                    DsuRes::Changed => self.rref_dirty = true,
                    DsuRes::Redundant => {}
                }
            } else if w == 2 {
                let u = lm.trailing_zeros() as usize;
                let v = (lm ^ (1u64 << u)).trailing_zeros() as usize;
                match self.dsu.add_xor2(u, v, rhs, ts) {
                    DsuRes::Contradiction => {
                        self.refuted = true;
                        return true;
                    }
                    DsuRes::Changed => {
                        self.xor2_merges += 1;
                        self.rref_dirty = true;
                    }
                    DsuRes::Redundant => {}
                }
            } else if !self.rref_dirty {
                let (st, prov) = self.rref.insert(lm, rhs, vec![bank_idx]);
                if st == RrefStatus::Inconsistent {
                    return self.emit_linear_derive(printer, y_lookup, Vec::new(), prov);
                }
            }
        }
        false
    }

    /// Exact causal backward pruning! Keeps ONLY steps reachable backward from the final
    /// contradiction step via `lin_refs` and `dsu` provenance edges, remapping `lin_refs` cleanly!
    fn extract_pruned_steps(&self) -> Vec<G4LeafStep> {
        debug_assert!(self.refuted && !self.steps.is_empty());
        let n_steps = self.steps.len();
        let mut needed = vec![false; n_steps];
        let mut queue = VecDeque::new();
        needed[n_steps - 1] = true;
        queue.push_back(n_steps - 1);

        let mut dep_buf = Vec::new();
        while let Some(s) = queue.pop_front() {
            let lrefs: &[usize] = match &self.steps[s] {
                G4LeafStep::LinearDerive { lin_refs, .. }
                | G4LeafStep::FactorForce { lin_refs, .. } => lin_refs,
            };
            for &k in lrefs {
                let prod = self.bank_producer[k];
                if !needed[prod] {
                    needed[prod] = true;
                    queue.push_back(prod);
                }
            }
            let mut rv = self.step_read_vars[s];
            while rv != 0 {
                let v = rv.trailing_zeros() as usize;
                rv &= rv - 1;
                dep_buf.clear();
                self.dsu.trace_var_deps(v, s + 1, &mut dep_buf);
                for &prod in &dep_buf {
                    if !needed[prod] {
                        needed[prod] = true;
                        queue.push_back(prod);
                    }
                }
            }
        }

        // Remap `lin_bank` indices for kept steps!
        let mut old_to_new: Vec<Option<usize>> = vec![None; self.lin_bank.len()];
        let mut new_bank_len = 0usize;
        for (old_k, &prod) in self.bank_producer.iter().enumerate() {
            if needed[prod] {
                old_to_new[old_k] = Some(new_bank_len);
                new_bank_len += 1;
            }
        }

        let mut pruned = Vec::new();
        for (s, step) in self.steps.iter().enumerate() {
            if !needed[s] {
                continue;
            }
            match step {
                G4LeafStep::LinearDerive { pins, lin_refs } => {
                    let nr: Vec<usize> = lin_refs
                        .iter()
                        .map(|&k| old_to_new[k].expect("pruned lin_ref must be kept"))
                        .collect();
                    pruned.push(G4LeafStep::LinearDerive {
                        pins: pins.clone(),
                        lin_refs: nr,
                    });
                }
                G4LeafStep::FactorForce {
                    pins,
                    lin_refs,
                    l1_mask,
                    l1_const,
                    l2_mask,
                    l2_const,
                } => {
                    let nr: Vec<usize> = lin_refs
                        .iter()
                        .map(|&k| old_to_new[k].expect("pruned lin_ref must be kept"))
                        .collect();
                    pruned.push(G4LeafStep::FactorForce {
                        pins: pins.clone(),
                        lin_refs: nr,
                        l1_mask: *l1_mask,
                        l1_const: *l1_const,
                        l2_mask: *l2_mask,
                        l2_const: *l2_const,
                    });
                }
            }
        }
        pruned
    }
}

// ---------------------------------------------------------------------------
// Strategies 1 & 4 — Unified `2XOR-Collapse` & `Bounded-CDCL-Avoid` Engine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct G4CollapseOpts {
    pub use_xor2_collapse: bool,
    pub use_and_force_one: bool,
    pub use_rref_mining: bool,
    pub use_2hop_factor: bool,
    pub use_cdcl_control: bool,
    pub node_budget: usize,
    pub max_depth: usize,
}

impl G4CollapseOpts {
    pub fn strategy_1_2xor_collapse(node_budget: usize) -> Self {
        Self {
            use_xor2_collapse: true,
            use_and_force_one: true,
            use_rref_mining: false,
            use_2hop_factor: false,
            use_cdcl_control: false,
            node_budget,
            max_depth: 16,
        }
    }

    pub fn ablation_factor_rref(node_budget: usize) -> Self {
        Self {
            use_xor2_collapse: true,
            use_and_force_one: true,
            use_rref_mining: true,
            use_2hop_factor: true,
            use_cdcl_control: false,
            node_budget,
            max_depth: 18,
        }
    }

    pub fn strategy_4_bounded_cdcl(node_budget: usize) -> Self {
        Self {
            use_xor2_collapse: true,
            use_and_force_one: true,
            use_rref_mining: true,
            use_2hop_factor: true,
            use_cdcl_control: true,
            node_budget,
            max_depth: 20,
        }
    }
}

/// Propagate ALL sound algebraic consequences from currently assigned pins (`y_lookup`) to fixed point!
fn propagate_assigned_fixed_point(
    printer: &QuadPrinter,
    trace: &mut LeafTrace,
    y_lookup: &impl Fn(usize) -> Option<bool>,
    opts: &G4CollapseOpts,
) -> bool {
    let n_out = printer.gates.len();
    let m = printer.m;
    let mut emitted_pin = vec![false; n_out];

    loop {
        if trace.refuted {
            return true;
        }
        if let Some(prov) = trace.ensure_rref() {
            if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                return true;
            }
            continue;
        }

        let mut progress = false;

        // 1. Harvest committed gates that reduced to pure linear (units, 2-XORs, or 3+ XORs)!
        for i in 0..n_out {
            if emitted_pin[i] {
                continue;
            }
            let Some(yb) = y_lookup(i) else {
                continue;
            };
            let g = trace.dsu.apply_gate(&printer.gates[i]);
            if !g.quad_pairs.is_empty() {
                continue;
            }
            let w = g.lin_mask.count_ones();
            if w == 0 {
                if g.const_bit != yb {
                    emitted_pin[i] = true;
                    if trace.emit_linear_derive(printer, y_lookup, vec![i], Vec::new()) {
                        return true;
                    }
                } else {
                    emitted_pin[i] = true;
                }
            } else if w == 1 || (w == 2 && opts.use_xor2_collapse) {
                emitted_pin[i] = true;
                if trace.emit_linear_derive(printer, y_lookup, vec![i], Vec::new()) {
                    return true;
                }
                progress = true;
                break;
            } else if opts.use_rref_mining || w >= 2 {
                // Check if linearly redundant first to avoid bloating `lin_bank`.
                if let Some(prov) = trace.ensure_rref() {
                    if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                        return true;
                    }
                    progress = true;
                    break;
                }
                if let Some((pred_rhs, mut lrefs)) = trace.rref.predict(g.lin_mask) {
                    emitted_pin[i] = true;
                    if pred_rhs != (g.const_bit ^ yb) {
                        lrefs.sort_unstable();
                        if trace.emit_linear_derive(printer, y_lookup, vec![i], lrefs) {
                            return true;
                        }
                    }
                } else {
                    emitted_pin[i] = true;
                    if trace.emit_linear_derive(printer, y_lookup, vec![i], Vec::new()) {
                        return true;
                    }
                    progress = true;
                }
            }
        }
        if progress {
            continue;
        }

        // 2. Dynamic RREF Gaussian substitution: mine derived units / 2-XORs from 3/4-XOR combinations!
        if opts.use_rref_mining {
            if let Some(prov) = trace.ensure_rref() {
                if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                    return true;
                }
                continue;
            }
            if let Some((_, _, prov)) = trace.rref.find_derived_low_weight(m) {
                trace.rref_mined += 1;
                if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                    return true;
                }
                continue;
            }
        }

        // 3. Committed `AndForceOne` (`x_u * x_v == 1` when `g.lin_mask` is 0 or in `rref` span)!
        if opts.use_and_force_one {
            if let Some(prov) = trace.ensure_rref() {
                if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                    return true;
                }
                continue;
            }
            let mut hit_ff = None;
            for i in 0..n_out {
                if emitted_pin[i] {
                    continue;
                }
                let Some(yb) = y_lookup(i) else {
                    continue;
                };
                let g = trace.dsu.apply_gate(&printer.gates[i]);
                if g.quad_pairs.len() != 1 {
                    continue;
                }
                let (u, v) = g.quad_pairs[0];
                if g.lin_mask == 0 {
                    if g.const_bit ^ yb {
                        hit_ff = Some((i, Vec::new(), u, v));
                        break;
                    }
                } else if opts.use_rref_mining {
                    if let Some((delta, refs)) = trace.rref.predict(g.lin_mask) {
                        if g.const_bit ^ yb ^ delta {
                            hit_ff = Some((i, refs, u, v));
                            break;
                        }
                    }
                }
            }
            if let Some((pin, refs, u, v)) = hit_ff {
                emitted_pin[pin] = true;
                if trace.emit_factor_force(
                    printer,
                    y_lookup,
                    vec![pin],
                    refs,
                    1u64 << u,
                    false,
                    1u64 << v,
                    false,
                ) {
                    return true;
                }
                continue;
            }
        }

        // 4. Committed `BeamNull` quadratic pair cancellation (two committed gates share contracted `(u, v)`!)
        if let Some(prov) = trace.ensure_rref() {
            if trace.emit_linear_derive(printer, y_lookup, Vec::new(), prov) {
                return true;
            }
            continue;
        }
        let mut q_seen: HashMap<(u8, u8), (usize, QuadGate, bool)> = HashMap::new();
        let mut bn_hit = None;
        for i in 0..n_out {
            if emitted_pin[i] {
                continue;
            }
            let Some(yb) = y_lookup(i) else {
                continue;
            };
            let g = trace.dsu.apply_gate(&printer.gates[i]);
            if g.quad_pairs.len() != 1 {
                continue;
            }
            let pair = g.quad_pairs[0];
            if let Some((p0, g0, y0)) = q_seen.get(&pair) {
                let comb_lin = g0.lin_mask ^ g.lin_mask;
                let comb_rhs = g0.const_bit ^ *y0 ^ g.const_bit ^ yb;
                if let Some((pred_rhs, lrefs)) = trace.rref.predict(comb_lin) {
                    if pred_rhs != comb_rhs {
                        bn_hit = Some((vec![*p0, i], lrefs, true));
                        break;
                    }
                } else if comb_lin.count_ones() <= 2 || opts.use_rref_mining {
                    bn_hit = Some((vec![*p0, i], Vec::new(), false));
                    break;
                }
            } else {
                q_seen.insert(pair, (i, g, yb));
            }
        }
        if let Some((pins, lrefs, _is_contra)) = bn_hit {
            if trace.emit_linear_derive(printer, y_lookup, pins, lrefs) {
                return true;
            }
            continue;
        }

        break;
    }

    trace.refuted
}

/// Try to refute the current node (given `init_dsu` and committed `y_star`) via causal tentative
/// cascade over uncommitted pins `U` + `BeamNull`.
/// If successful, commits ONLY the causally kept tentative pins into `y_star` and returns
/// `Some(pruned_steps)`! On failure, leaves `y_star` COMPLETELY UNCHANGED and returns `None`!
fn try_causal_leaf_refute(
    printer: &QuadPrinter,
    init_dsu: &WeightedDsu,
    y_star: &mut [Option<bool>],
    opts: &G4CollapseOpts,
    stats: &mut SolverStats,
) -> Option<Vec<G4LeafStep>> {
    let n_out = printer.gates.len();
    let m = printer.m;
    let mut trace = LeafTrace::new(m, init_dsu.clone());
    let mut tent_y: HashMap<usize, bool> = HashMap::new();

    // Helper: try immediate `BeamNull` contradiction across `F ∪ tent ∪ U` (0 extra steps!).
    let try_beam_null_now =
        |trace: &mut LeafTrace, tent_y: &mut HashMap<usize, bool>, y_star: &[Option<bool>]| -> bool {
            if let Some(prov) = trace.ensure_rref() {
                let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                return trace.emit_linear_derive(printer, &yl, Vec::new(), prov);
            }
            let mut eng = SparseBeamNullWithLin::from_rref(&trace.rref);
            // Insert all already-assigned (committed or tentative) quadratic gates!
            for i in 0..n_out {
                if let Some(yb) = y_star[i].or_else(|| tent_y.get(&i).copied()) {
                    let g = trace.dsu.apply_gate(&printer.gates[i]);
                    if let Some((cpins, crefs)) = eng.insert_gate(&g, yb, i) {
                        let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                        return trace.emit_linear_derive(printer, &yl, cpins, crefs);
                    }
                }
            }
            // Scan uncommitted gates: linear first, then quadratic!
            let mut u_lin = Vec::new();
            let mut u_quad = Vec::new();
            for i in 0..n_out {
                if y_star[i].is_none() && !tent_y.contains_key(&i) {
                    let g = trace.dsu.apply_gate(&printer.gates[i]);
                    if g.quad_pairs.is_empty() {
                        u_lin.push((i, g));
                    } else {
                        u_quad.push((i, g));
                    }
                }
            }
            for (i, g) in u_lin.into_iter().chain(u_quad.into_iter()) {
                if let Some((forced_y, mut cpins, crefs)) = eng.predict_gate(&g) {
                    let pick = !forced_y;
                    cpins.push(i);
                    cpins.sort_unstable();
                    for &p in &cpins {
                        if y_star[p].is_none() {
                            tent_y.entry(p).or_insert(if p == i { pick } else { false });
                        }
                    }
                    let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                    return trace.emit_linear_derive(printer, &yl, cpins, crefs);
                }
                let _ = eng.insert_gate(&g, false, i);
            }
            false
        };

    // Phase 0: propagate already-committed pins first!
    {
        let yl = |p: usize| y_star[p];
        if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
            let pruned = trace.extract_pruned_steps();
            stats.xor2_contractions += trace.xor2_merges;
            stats.factor_forces += trace.factor_forces;
            stats.rref_mined += trace.rref_mined;
            return Some(pruned);
        }
    }

    // Immediate zero-cascade `BeamNull` check!
    if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
        let pruned = trace.extract_pruned_steps();
        commit_pruned_tentative(&pruned, &tent_y, y_star);
        stats.xor2_contractions += trace.xor2_merges;
        stats.factor_forces += trace.factor_forces;
        stats.rref_mined += trace.rref_mined;
        return Some(pruned);
    }

    // Tentative causal cascade rounds (bounded by `m + 8` — strictly O(m) rounds!).
    for _round in 0..(m + 8) {
        if let Some(prov) = trace.ensure_rref() {
            let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
            if trace.emit_linear_derive(printer, &yl, Vec::new(), prov) {
                break;
            }
        }

        // Compute current quadratic degrees of live roots under `trace.dsu`!
        let mut qdeg = [0usize; 64];
        let mut reduced_u: Vec<(usize, QuadGate)> = Vec::new();
        for i in 0..n_out {
            if y_star[i].is_none() && !tent_y.contains_key(&i) {
                let g = trace.dsu.apply_gate(&printer.gates[i]);
                for &(u, v) in &g.quad_pairs {
                    qdeg[u as usize] += 1;
                    qdeg[v as usize] += 1;
                }
                reduced_u.push((i, g));
            }
        }

        // Tier 1: Direct uncommitted constant contradiction or weight-1 unit (force `x_v = 0`!)
        let mut u_const: Option<(usize, bool)> = None;
        let mut best_unit: Option<(usize, bool, usize)> = None;
        for &(i, ref g) in &reduced_u {
            if g.quad_pairs.is_empty() {
                if g.lin_mask == 0 {
                    u_const = Some((i, !g.const_bit));
                    break;
                } else if g.lin_mask.count_ones() == 1 {
                    let v = g.lin_mask.trailing_zeros() as usize;
                    let score = qdeg[v];
                    if best_unit.map(|b| score > b.2).unwrap_or(true) {
                        // Setting `y_i = g.const_bit` forces `x_v = 0`!
                        best_unit = Some((i, g.const_bit, score));
                    }
                }
            }
        }
        if let Some((pin_c, bit_c)) = u_const {
            tent_y.insert(pin_c, bit_c);
            let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
            let _ = trace.emit_linear_derive(printer, &yl, vec![pin_c], Vec::new());
            break;
        }
        if let Some((pin_u, y_for_zero, _)) = best_unit {
            tent_y.insert(pin_u, y_for_zero);
            let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
            if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
                break;
            }
            if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
                break;
            }
            continue;
        }

        // Tier 2: Uncommitted 1-gate `AndForceOne` (`x_u x_v == 1` mod `dsu`/`rref`)!
        if opts.use_and_force_one {
            let mut best_af: Option<(usize, bool, Vec<usize>, u8, u8, usize)> = None;
            for &(i, ref g) in &reduced_u {
                if g.quad_pairs.len() != 1 {
                    continue;
                }
                let (u, v) = g.quad_pairs[0];
                if g.lin_mask == 0 {
                    let score = qdeg[u as usize] + qdeg[v as usize] + 100;
                    if best_af.as_ref().map(|b| score > b.5).unwrap_or(true) {
                        best_af = Some((i, !g.const_bit, Vec::new(), u, v, score));
                    }
                } else if opts.use_rref_mining {
                    if let Some((delta, refs)) = trace.rref.predict(g.lin_mask) {
                        let score = qdeg[u as usize] + qdeg[v as usize];
                        if best_af.as_ref().map(|b| score > b.5).unwrap_or(true) {
                            best_af = Some((i, !(g.const_bit ^ delta), refs, u, v, score));
                        }
                    }
                }
            }
            if let Some((pin, y_bit, refs, u, v, _)) = best_af {
                tent_y.insert(pin, y_bit);
                let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                if trace.emit_factor_force(
                    printer,
                    &yl,
                    vec![pin],
                    refs,
                    1u64 << u,
                    false,
                    1u64 << v,
                    false,
                ) {
                    break;
                }
                if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
                    break;
                }
                if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
                    break;
                }
                continue;
            }
        }

        // Tier 3: Uncommitted 2-hop shared-AND crosstalk star `x_u * (x_{v1} ^ x_{v2}) == 1`!
        if opts.use_2hop_factor {
            let mut by_res_lin: HashMap<u64, Vec<(usize, u8, u8, bool)>> = HashMap::new();
            let mut star_hit: Option<(usize, usize, u8, u8, u8)> = None;
            'star_scan: for &(i, ref g) in &reduced_u {
                if g.quad_pairs.len() != 1 {
                    continue;
                }
                let (u, v) = g.quad_pairs[0];
                let res_m = trace.rref.reduce_mask_only(g.lin_mask);
                let bucket = by_res_lin.entry(res_m).or_default();
                for &(j, ju, jv, _) in bucket.iter() {
                    // Check if `(u, v)` and `(ju, jv)` share EXACTLY one dial!
                    let shared = if u == ju && v != jv {
                        Some((u, v, jv))
                    } else if u == jv && v != ju {
                        Some((u, v, ju))
                    } else if v == ju && u != jv {
                        Some((v, u, jv))
                    } else if v == jv && u != ju {
                        Some((v, u, ju))
                    } else {
                        None
                    };
                    if let Some((hub, v1, v2)) = shared {
                        star_hit = Some((j, i, hub, v1, v2));
                        break 'star_scan;
                    }
                }
                bucket.push((i, u, v, g.const_bit));
            }
            if let Some((p1, p2, hub, v1, v2)) = star_hit {
                let g1 = trace.dsu.apply_gate(&printer.gates[p1]);
                let g2 = trace.dsu.apply_gate(&printer.gates[p2]);
                let comb_lin = g1.lin_mask ^ g2.lin_mask;
                if let Some((delta, refs)) = trace.rref.predict(comb_lin) {
                    let y1 = false;
                    let y2 = !(g1.const_bit ^ g2.const_bit ^ delta ^ y1);
                    tent_y.insert(p1, y1);
                    tent_y.insert(p2, y2);
                    let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                    if trace.emit_factor_force(
                        printer,
                        &yl,
                        vec![p1, p2],
                        refs,
                        1u64 << hub,
                        false,
                        (1u64 << v1) | (1u64 << v2),
                        false,
                    ) {
                        break;
                    }
                    if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
                        break;
                    }
                    if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
                        break;
                    }
                    continue;
                }
            }
        }

        // Tier 4: Dynamic `2XOR-Collapse` contraction of highest-impact uncommitted pure 2-XOR!
        if opts.use_xor2_collapse {
            let mut quad_pair_set: HashSet<(u8, u8)> = HashSet::new();
            let mut lin2_counts: HashMap<u64, usize> = HashMap::new();
            let mut quad_adj_mask = [0u64; 64];
            for &(_, ref g) in &reduced_u {
                if g.quad_pairs.len() == 1 {
                    let (qu, qv) = g.quad_pairs[0];
                    quad_pair_set.insert((qu, qv));
                    quad_adj_mask[qu as usize] |= 1u64 << qv;
                    quad_adj_mask[qv as usize] |= 1u64 << qu;
                    if g.lin_mask.count_ones() == 2 {
                        *lin2_counts.entry(g.lin_mask).or_insert(0) += 1;
                    }
                }
            }
            let mut best_xor2: Option<(usize, bool, usize)> = None;
            for &(i, ref g) in &reduced_u {
                if g.quad_pairs.is_empty() && g.lin_mask.count_ones() == 2 {
                    let u = g.lin_mask.trailing_zeros() as usize;
                    let v = (g.lin_mask ^ (1u64 << u)).trailing_zeros() as usize;
                    let pair = ordered_pair(u, v);
                    let mut score = qdeg[u] + qdeg[v];
                    if quad_pair_set.contains(&pair) {
                        score += 1000;
                    }
                    if let Some(&cnt) = lin2_counts.get(&g.lin_mask) {
                        score += 500 * cnt;
                    }
                    let common_q_nbrs = (quad_adj_mask[u] & quad_adj_mask[v]).count_ones() as usize;
                    score += 120 * common_q_nbrs;
                    // Prefer `rhs = true` (`x_u ^ x_v = 1`): annihilates `x_u x_v -> 0` and alternates hub polarity!
                    let y_bit = g.const_bit ^ true;
                    if best_xor2.map(|b| score > b.2).unwrap_or(true) {
                        best_xor2 = Some((i, y_bit, score));
                    }
                }
            }
            if let Some((pin_x2, y_bit, _)) = best_xor2 {
                tent_y.insert(pin_x2, y_bit);
                let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
                    break;
                }
                if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
                    break;
                }
                continue;
            }
        }

        // Tier 5: Feed uncommitted 3+ XOR linear gates into RREF to mine hidden 2-XORs / units!
        if opts.use_rref_mining {
            let mut best_lin3: Option<(usize, usize)> = None;
            for &(i, ref g) in &reduced_u {
                if !g.quad_pairs.is_empty() || g.lin_mask.count_ones() < 3 {
                    continue;
                }
                let rem = trace.rref.reduce_mask_only(g.lin_mask);
                if rem == 0 {
                    continue;
                }
                let w = rem.count_ones() as usize;
                // Strongly prefer rows that immediately reduce to weight <= 2 or have minimum weight!
                let score = 100usize.saturating_sub(w * 10);
                if best_lin3.map(|b| score > b.1).unwrap_or(true) {
                    best_lin3 = Some((i, score));
                }
            }
            if let Some((pin_l3, _)) = best_lin3 {
                tent_y.insert(pin_l3, false);
                let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                if propagate_assigned_fixed_point(printer, &mut trace, &yl, opts) {
                    break;
                }
                if try_beam_null_now(&mut trace, &mut tent_y, y_star) {
                    break;
                }
                continue;
            }
        }

        break;
    }

    if trace.refuted {
        let pruned = trace.extract_pruned_steps();
        commit_pruned_tentative(&pruned, &tent_y, y_star);
        stats.xor2_contractions += trace.xor2_merges;
        stats.factor_forces += trace.factor_forces;
        stats.rref_mined += trace.rref_mined;
        Some(pruned)
    } else {
        None
    }
}

fn commit_pruned_tentative(
    pruned: &[G4LeafStep],
    tent_y: &HashMap<usize, bool>,
    y_star: &mut [Option<bool>],
) {
    for step in pruned {
        let pins: &[usize] = match step {
            G4LeafStep::LinearDerive { pins, .. } | G4LeafStep::FactorForce { pins, .. } => pins,
        };
        for &p in pins {
            if y_star[p].is_none() {
                if let Some(&b) = tent_y.get(&p) {
                    y_star[p] = Some(b);
                }
            }
        }
    }
}

/// Choose a small uncommitted 2-XOR component tree (1–3 edges) to pre-commit so splitting on ONE
/// root variable fixes 2–4 high-`qdeg` dials on BOTH children simultaneously!
fn find_best_2xor_component_pivot(
    printer: &QuadPrinter,
    dsu: &WeightedDsu,
    y_star: &[Option<bool>],
    qdeg: &[usize; 64],
    max_edges: usize,
) -> Option<(u8, Vec<(usize, bool)>)> {
    let n_out = printer.gates.len();
    let mut adj: Vec<Vec<(usize, usize, bool)>> = vec![Vec::new(); printer.m];
    for i in 0..n_out {
        if y_star[i].is_some() {
            continue;
        }
        let g = dsu.apply_gate(&printer.gates[i]);
        if g.quad_pairs.is_empty() && g.lin_mask.count_ones() == 2 {
            let u = g.lin_mask.trailing_zeros() as usize;
            let v = (g.lin_mask ^ (1u64 << u)).trailing_zeros() as usize;
            adj[u].push((v, i, g.const_bit));
            adj[v].push((u, i, g.const_bit));
        }
    }

    let mut best: Option<(usize, usize, u8, Vec<(usize, bool)>)> = None;
    let mut visited_global = [false; 64];
    for start in 0..printer.m {
        if visited_global[start] || adj[start].is_empty() {
            continue;
        }
        // BFS connected component of uncommitted 2-XORs, greedily keeping up to `max_edges` highest-qdeg edges!
        let mut comp_nodes = vec![start];
        visited_global[start] = true;
        let mut q = VecDeque::new();
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            for &(v, _, _) in &adj[u] {
                if !visited_global[v] {
                    visited_global[v] = true;
                    comp_nodes.push(v);
                    q.push_back(v);
                }
            }
        }
        // Pick highest-qdeg node in component as tree root, expand up to `max_edges` highest-qdeg neighbors.
        let root = *comp_nodes.iter().max_by_key(|&&v| qdeg[v]).unwrap();
        let mut in_tree = [false; 64];
        let mut tree_parity = [false; 64];
        in_tree[root] = true;
        let mut commits: Vec<(usize, bool)> = Vec::new();
        let mut qdeg_p0 = qdeg[root];
        let mut qdeg_p1 = 0usize;

        for _ in 0..max_edges {
            let mut best_e: Option<(usize, usize, usize, bool, usize)> = None;
            for u in 0..printer.m {
                if !in_tree[u] {
                    continue;
                }
                for &(v, pin, cbit) in &adj[u] {
                    if in_tree[v] || qdeg[v] == 0 {
                        continue;
                    }
                    let sc = qdeg[v];
                    if best_e.map(|b| sc > b.4).unwrap_or(true) {
                        best_e = Some((u, v, pin, cbit, sc));
                    }
                }
            }
            let Some((u, v, pin, cbit, _)) = best_e else {
                break;
            };
            in_tree[v] = true;
            // Choose parity of `v` opposite to whichever polarity currently has MORE `qdeg`!
            let want_v_par = qdeg_p0 >= qdeg_p1;
            let rhs = tree_parity[u] ^ want_v_par;
            tree_parity[v] = want_v_par;
            if want_v_par {
                qdeg_p1 += qdeg[v];
            } else {
                qdeg_p0 += qdeg[v];
            }
            commits.push((pin, cbit ^ rhs));
        }

        if !commits.is_empty() {
            let min_side = qdeg_p0.min(qdeg_p1);
            let tot = qdeg_p0 + qdeg_p1;
            if min_side >= 2 {
                let key = (min_side, tot);
                if best
                    .as_ref()
                    .map(|b| key > (b.0, b.1))
                    .unwrap_or(true)
                {
                    best = Some((min_side, tot, root as u8, commits));
                }
            }
        }
    }

    best.map(|(_, _, root, commits)| (root, commits))
}

/// Core recursive solver for Strategy 1 (`2XOR-Collapse`), Ablation, and Strategy 4 (`Bounded-CDCL-Avoid`).
pub fn solve_g4_collapse(printer: &QuadPrinter, opts: &G4CollapseOpts) -> Option<G4Witness> {
    let n_out = printer.gates.len();
    let m = printer.m;
    let mut y_star: Vec<Option<bool>> = vec![None; n_out];
    let mut stats = SolverStats::default();
    let mut nodes_left = opts.node_budget.max(1);
    let mut vsids = [0.0f64; 64];

    #[allow(clippy::too_many_arguments)]
    fn rec(
        printer: &QuadPrinter,
        dsu: &WeightedDsu,
        depth: usize,
        opts: &G4CollapseOpts,
        y_star: &mut Vec<Option<bool>>,
        nodes_left: &mut usize,
        stats: &mut SolverStats,
        vsids: &mut [f64; 64],
    ) -> Option<G4RefutationTree> {
        if *nodes_left == 0 {
            return None;
        }
        *nodes_left -= 1;
        stats.nodes_visited += 1;

        // Step 1: Attempt causal leaf refutation (0 splits)!
        if let Some(steps) = try_causal_leaf_refute(printer, dsu, y_star, opts, stats) {
            if opts.use_cdcl_control {
                // Bump VSIDS activity of all dials participating in conflict proof pins!
                for st in &steps {
                    let pins: &[usize] = match st {
                        G4LeafStep::LinearDerive { pins, .. }
                        | G4LeafStep::FactorForce { pins, .. } => pins,
                    };
                    for &p in pins {
                        let mut vm = printer.gates[p].var_mask();
                        while vm != 0 {
                            let v = vm.trailing_zeros() as usize;
                            vm &= vm - 1;
                            vsids[v] += 1.0;
                        }
                    }
                }
                for a in vsids.iter_mut() {
                    *a *= 0.95;
                }
            }
            return Some(G4RefutationTree::Leaf { steps });
        }

        if depth >= opts.max_depth || *nodes_left < 2 {
            return None;
        }

        // Step 2: Compute remaining live-root degrees under `dsu` (after propagating committed pins!).
        let eff_dsu = {
            let mut probe_trace = LeafTrace::new(printer.m, dsu.clone());
            let yl = |p: usize| y_star[p];
            if propagate_assigned_fixed_point(printer, &mut probe_trace, &yl, opts) {
                let pruned = probe_trace.extract_pruned_steps();
                return Some(G4RefutationTree::Leaf { steps: pruned });
            }
            probe_trace.dsu
        };

        let mut qdeg = [0usize; 64];
        let mut ldeg = [0usize; 64];
        for g_raw in &printer.gates {
            let g = eff_dsu.apply_gate(g_raw);
            for &(u, v) in &g.quad_pairs {
                qdeg[u as usize] += 1;
                qdeg[v as usize] += 1;
            }
            let mut lm = g.lin_mask;
            while lm != 0 {
                let v = lm.trailing_zeros() as usize;
                lm &= lm - 1;
                ldeg[v] += 1;
            }
        }

        // Step 3: Check for 2-XOR Component-Supernode Pivot (1 split fixes 2–4 hubs on BOTH children)!
        let snapshot = y_star.clone();
        let max_comp_edges = if opts.use_cdcl_control { 3 } else { 2 };
        let mut chosen_var: Option<u8> = None;

        if opts.use_xor2_collapse {
            if let Some((root_v, commits)) =
                find_best_2xor_component_pivot(printer, &eff_dsu, y_star, &qdeg, max_comp_edges)
            {
                // Make sure `root_v` is not already const in `dsu` (it's a free root of `eff_dsu`!).
                if !matches!(dsu.resolve_ro(root_v as usize), DsuVal::Const(_)) {
                    for (pin, bit) in commits {
                        y_star[pin] = Some(bit);
                    }
                    chosen_var = Some(root_v);
                }
            }
        }

        // Step 4: CDCL 1-Step Conflict Lookahead + 2-Cycle Pivot + VSIDS Hub Selection!
        if chosen_var.is_none() {
            // Collect top candidate free dials ranked by `(qdeg, ldeg, vsids)`!
            let mut cands: Vec<usize> = (0..printer.m)
                .filter(|&v| !matches!(dsu.resolve_ro(v), DsuVal::Const(_)) && !matches!(eff_dsu.resolve_ro(v), DsuVal::Const(_)))
                .collect();
            if cands.is_empty() {
                cands = (0..printer.m)
                    .filter(|&v| !matches!(dsu.resolve_ro(v), DsuVal::Const(_)))
                    .collect();
            }
            if cands.is_empty() {
                *y_star = snapshot;
                return None;
            }

            // Bonus score for dials appearing in length-2 linear cycles (2-term pure quadratic!)
            let mut cyc2_bonus = [0usize; 64];
            if opts.use_2hop_factor {
                let mut lin_map: HashMap<u64, (usize, u8, u8)> = HashMap::new();
                for (i, g_raw) in printer.gates.iter().enumerate() {
                    let g = eff_dsu.apply_gate(g_raw);
                    if g.quad_pairs.len() == 1 && g.lin_mask != 0 {
                        let (u, v) = g.quad_pairs[0];
                        if let Some(&(_, u0, v0)) = lin_map.get(&g.lin_mask) {
                            cyc2_bonus[u as usize] += 2;
                            cyc2_bonus[v as usize] += 2;
                            cyc2_bonus[u0 as usize] += 2;
                            cyc2_bonus[v0 as usize] += 2;
                        } else {
                            lin_map.insert(g.lin_mask, (i, u, v));
                        }
                    }
                }
            }

            cands.sort_by(|&a, &b| {
                let sa = (qdeg[a] as f64) * 3.0
                    + (cyc2_bonus[a] as f64) * 1.5
                    + (ldeg[a] as f64) * 0.25
                    + if opts.use_cdcl_control { vsids[a] * 0.5 } else { 0.0 };
                let sb = (qdeg[b] as f64) * 3.0
                    + (cyc2_bonus[b] as f64) * 1.5
                    + (ldeg[b] as f64) * 0.25
                    + if opts.use_cdcl_control { vsids[b] * 0.5 } else { 0.0 };
                sb.partial_cmp(&sa).unwrap_or(std::cmp::Ordering::Equal)
            });

            // 1-step conflict lookahead over top 4 candidates (only when CDCL control enabled & budget allows)!
            if opts.use_cdcl_control && depth < 12 && *nodes_left >= 8 {
                let look_k = cands.len().min(4);
                let mut instant_var = None;
                for &v in &cands[..look_k] {
                    // Check if `x_v = 1` (hard branch!) or `x_v = 0` immediately refutes in 0 extra splits!
                    let mut d1 = dsu.clone();
                    if d1.set_const(v, true, 0) != DsuRes::Contradiction {
                        let mut y_tmp = y_star.clone();
                        let mut dummy_stats = SolverStats::default();
                        if try_causal_leaf_refute(printer, &d1, &mut y_tmp, opts, &mut dummy_stats)
                            .is_some()
                        {
                            instant_var = Some(v as u8);
                            break;
                        }
                    }
                    let mut d0 = dsu.clone();
                    if d0.set_const(v, false, 0) != DsuRes::Contradiction {
                        let mut y_tmp = y_star.clone();
                        let mut dummy_stats = SolverStats::default();
                        if try_causal_leaf_refute(printer, &d0, &mut y_tmp, opts, &mut dummy_stats)
                            .is_some()
                        {
                            instant_var = Some(v as u8);
                            break;
                        }
                    }
                }
                chosen_var = Some(instant_var.unwrap_or(cands[0] as u8));
            } else {
                chosen_var = Some(cands[0] as u8);
            }
        }

        let split_var = chosen_var?;
        let mut d0 = dsu.clone();
        let mut d1 = dsu.clone();
        if d0.set_const(split_var as usize, false, 0) == DsuRes::Contradiction
            || d1.set_const(split_var as usize, true, 0) == DsuRes::Contradiction
        {
            *y_star = snapshot;
            return None;
        }

        // Step 5: Hardest-child-first (`x_v = 1` first when `use_cdcl_control`!) + CDCL Backjumping!
        let (first_is_one, first_dsu, second_dsu) = if opts.use_cdcl_control {
            (true, &d1, &d0)
        } else {
            (false, &d0, &d1)
        };

        if let Some(t_first) = rec(
            printer,
            first_dsu,
            depth + 1,
            opts,
            y_star,
            nodes_left,
            stats,
            vsids,
        ) {
            // CDCL Non-Chronological Backjump: if `t_first` NEVER referenced `split_var`,
            // it ALREADY refutes BOTH branches! Skip sibling and omit `Branch { var: split_var }`!
            if opts.use_cdcl_control
                && ((t_first.var_mask(printer) >> (split_var as usize)) & 1) == 0
            {
                stats.backjumps += 1;
                return Some(t_first);
            }
            if let Some(t_second) = rec(
                printer,
                second_dsu,
                depth + 1,
                opts,
                y_star,
                nodes_left,
                stats,
                vsids,
            ) {
                if opts.use_cdcl_control
                    && ((t_second.var_mask(printer) >> (split_var as usize)) & 1) == 0
                {
                    stats.backjumps += 1;
                    return Some(t_second);
                }
                let (zero, one) = if first_is_one {
                    (t_second, t_first)
                } else {
                    (t_first, t_second)
                };
                return Some(G4RefutationTree::Branch {
                    var: split_var,
                    zero: Box::new(zero),
                    one: Box::new(one),
                });
            }
        }

        // Roll back uncommitted pins on failure!
        *y_star = snapshot;
        None
    }

    let root_dsu = WeightedDsu::new(m);
    let tree = rec(
        printer,
        &root_dsu,
        0,
        opts,
        &mut y_star,
        &mut nodes_left,
        &mut stats,
        &mut vsids,
    )?;

    let mut ref_pins = HashSet::new();
    tree.collect_pins(&mut ref_pins);
    let mut clean_y = vec![None; n_out];
    for &p in &ref_pins {
        clean_y[p] = y_star[p];
    }
    let max_pin = ref_pins.iter().copied().max().unwrap_or(0);
    let td = tree.depth();
    let tl = tree.leaves();
    Some(G4Witness {
        y_star: clean_y,
        tree,
        k_star: max_pin + 1,
        pins_used: ref_pins.len(),
        tree_depth: td,
        tree_leaves: tl,
        stats,
    })
}

// ---------------------------------------------------------------------------
// Strategy 2 — `Cycle-Beam` (Linear-Cycle Pure-Quadratic Basis + Degree-2 Subspace Refutation)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct PureQuadCycle {
    pins: Vec<usize>,
    poly: QuadGate,
}

#[derive(Clone, Debug, Default)]
pub struct CycleDiag {
    pub dim_cycle_space: usize,
    pub num_2cycles: usize,
    #[allow(dead_code)]
    pub min_cycle_quad_wt: Option<usize>,
    pub depth0_factor_hits: usize,
}

/// Extract a shortest-cycle basis of `ker(L^T)` for all quadratic gates under `dsu`.
/// Uses parallel-edge 2-cycle harvest + BFS shortest fundamental cycles on 2-XOR edges,
/// followed by exact `GF(2)` nullspace extraction on `L^T` for any general linear rows (Goldreich-5!).
fn extract_pure_quad_cycles(printer: &QuadPrinter, dsu: &WeightedDsu) -> Vec<PureQuadCycle> {
    let n_out = printer.gates.len();
    let m = printer.m;
    let mut reduced: Vec<(usize, QuadGate)> = Vec::with_capacity(n_out);
    for (i, g_raw) in printer.gates.iter().enumerate() {
        reduced.push((i, dsu.apply_gate(g_raw)));
    }

    let mut cycles: Vec<PureQuadCycle> = Vec::new();
    let mut lin_pivots: [Option<(u64, Vec<usize>, QuadGate)>; 64] = [const { None }; 64];

    // Phase 1: Harvest ALL 2-cycles on identical weight-2 linear edges first!
    let mut edge_rep: HashMap<(u8, u8), (usize, QuadGate)> = HashMap::new();
    let mut unique_edges: Vec<(usize, u8, u8, QuadGate)> = Vec::new();
    let mut other_gates: Vec<(usize, QuadGate)> = Vec::new();

    for (i, g) in reduced {
        if g.lin_mask == 0 {
            cycles.push(PureQuadCycle {
                pins: vec![i],
                poly: g,
            });
        } else if g.lin_mask.count_ones() == 2 {
            let u = g.lin_mask.trailing_zeros() as u8;
            let v = (g.lin_mask ^ (1u64 << u)).trailing_zeros() as u8;
            let ep = ordered_pair(u as usize, v as usize);
            if let Some((p0, g0)) = edge_rep.get(&ep) {
                let mut poly = g0.clone();
                xor_poly_into(&mut poly, &g);
                poly.quad_pairs.sort_unstable();
                let mut pins = vec![*p0, i];
                pins.sort_unstable();
                cycles.push(PureQuadCycle { pins, poly });
            } else {
                edge_rep.insert(ep, (i, g.clone()));
                unique_edges.push((i, ep.0, ep.1, g));
            }
        } else {
            other_gates.push((i, g));
        }
    }

    // Phase 2: BFS spanning forest on `unique_edges` for shortest fundamental cycles!
    let mut tree_adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); m];
    let mut comp_dsu = WeightedDsu::new(m);
    let mut gate_by_pin: HashMap<usize, QuadGate> = HashMap::new();

    for (pin, u, v, g) in unique_edges {
        gate_by_pin.insert(pin, g.clone());
        if comp_dsu.add_xor2(u as usize, v as usize, false, 0) == DsuRes::Changed {
            tree_adj[u as usize].push((v as usize, pin));
            tree_adj[v as usize].push((u as usize, pin));
            // Also insert into `lin_pivots` so Phase 3 stays linearly consistent.
            insert_lin_basis(&mut lin_pivots, g.lin_mask, vec![pin], g);
        } else {
            // Find shortest path between `u` and `v` in `tree_adj` via BFS!
            let mut prev: Vec<Option<(usize, usize)>> = vec![None; m];
            let mut vis = vec![false; m];
            let mut q = VecDeque::new();
            vis[u as usize] = true;
            q.push_back(u as usize);
            while let Some(cur) = q.pop_front() {
                if cur == v as usize {
                    break;
                }
                for &(nxt, epin) in &tree_adj[cur] {
                    if !vis[nxt] {
                        vis[nxt] = true;
                        prev[nxt] = Some((cur, epin));
                        q.push_back(nxt);
                    }
                }
            }
            let mut pins = vec![pin];
            let mut poly = g;
            let mut cur = v as usize;
            while let Some((pnode, epin)) = prev[cur] {
                pins.push(epin);
                xor_poly_into(&mut poly, &gate_by_pin[&epin]);
                cur = pnode;
            }
            pins.sort_unstable();
            poly.quad_pairs.sort_unstable();
            debug_assert_eq!(poly.lin_mask, 0);
            cycles.push(PureQuadCycle { pins, poly });
        }
    }

    // Phase 3: General `ker(L^T)` nullspace extraction for weight != 2 rows (Goldreich-5 & restricted gates)!
    for (pin, g) in other_gates {
        if let Some(cyc) = insert_lin_basis(&mut lin_pivots, g.lin_mask, vec![pin], g) {
            cycles.push(cyc);
        }
    }

    cycles.sort_by_key(|c| (c.poly.quad_pairs.len(), c.pins.len()));
    cycles
}

fn insert_lin_basis(
    pivots: &mut [Option<(u64, Vec<usize>, QuadGate)>; 64],
    mut lin: u64,
    mut pins: Vec<usize>,
    mut poly: QuadGate,
) -> Option<PureQuadCycle> {
    while lin != 0 {
        let bit = lin.trailing_zeros() as usize;
        if let Some((blin, bpins, bpoly)) = &pivots[bit] {
            lin ^= *blin;
            xor_sorted_vec(&mut pins, bpins);
            xor_poly_into(&mut poly, bpoly);
        } else {
            poly.quad_pairs.sort_unstable();
            pivots[bit] = Some((lin, pins, poly));
            return None;
        }
    }
    poly.quad_pairs.sort_unstable();
    debug_assert_eq!(poly.lin_mask, 0);
    Some(PureQuadCycle { pins, poly })
}

/// Strategy 2 — `Cycle-Beam`: Pure-quadratic cycle cancellation (`Cycle-Null`) + Dickson rank-2
/// cycle factorization (`Cycle-Factor`) + shallow cycle-guided hub pinning (`depth <= 4`, `B <= 64`)!
pub fn solve_cycle_beam(
    printer: &QuadPrinter,
    max_depth: usize,
    node_budget: usize,
) -> (Option<G4Witness>, CycleDiag) {
    let n_out = printer.gates.len();
    let m = printer.m;
    let root_dsu = WeightedDsu::new(m);

    // Collect depth-0 cycle diagnostics!
    let root_cycles = extract_pure_quad_cycles(printer, &root_dsu);
    let mut diag = CycleDiag {
        dim_cycle_space: root_cycles.len(),
        num_2cycles: root_cycles.iter().filter(|c| c.pins.len() == 2).count(),
        min_cycle_quad_wt: root_cycles
            .iter()
            .map(|c| c.poly.quad_pairs.len())
            .min(),
        depth0_factor_hits: 0,
    };
    for c in &root_cycles {
        if c.poly.quad_pairs.is_empty() || try_factor_rank2(&c.poly, None).is_some() {
            diag.depth0_factor_hits += 1;
        }
    }

    let mut y_star: Vec<Option<bool>> = vec![None; n_out];
    let mut stats = SolverStats::default();
    let mut nodes_left = node_budget.max(1);

    /// Try degree-2 subspace nulling (`Cycle-Null`) and rank-2 factorization (`Cycle-Factor`) at a leaf!
    fn try_cycle_leaf(
        printer: &QuadPrinter,
        init_dsu: &WeightedDsu,
        y_star: &mut [Option<bool>],
        stats: &mut SolverStats,
    ) -> Option<Vec<G4LeafStep>> {
        let m = printer.m;
        let mut trace = LeafTrace::new(m, init_dsu.clone());
        let mut tent_y: HashMap<usize, bool> = HashMap::new();
        let simple_opts = G4CollapseOpts {
            use_xor2_collapse: true,
            use_and_force_one: true,
            use_rref_mining: true,
            use_2hop_factor: false,
            use_cdcl_control: false,
            node_budget: 1,
            max_depth: 0,
        };

        // Propagate already-committed pins first!
        {
            let yl = |p: usize| y_star[p];
            if propagate_assigned_fixed_point(printer, &mut trace, &yl, &simple_opts) {
                let pruned = trace.extract_pruned_steps();
                stats.xor2_contractions += trace.xor2_merges;
                stats.factor_forces += trace.factor_forces;
                return Some(pruned);
            }
        }

        for _round in 0..8 {
            let cycles = extract_pure_quad_cycles(printer, &trace.dsu);
            if cycles.is_empty() {
                break;
            }

            // 1. `Cycle-Null`: GF(2) Gaussian elimination over quadratic monomials of `{Q_C}`!
            let mut q_basis: HashMap<(u8, u8), (Vec<(u8, u8)>, Vec<usize>, bool)> = HashMap::new();
            for cyc in &cycles {
                let mut pairs = cyc.poly.quad_pairs.clone();
                let mut pins = cyc.pins.clone();
                let mut cbit = cyc.poly.const_bit;
                while let Some(&lead) = pairs.first() {
                    if let Some((bpairs, bpins, bc)) = q_basis.get(&lead) {
                        for &p in bpairs {
                            if let Some(pos) = pairs.iter().position(|&x| x == p) {
                                pairs.swap_remove(pos);
                            } else {
                                pairs.push(p);
                            }
                        }
                        pairs.sort_unstable();
                        xor_sorted_vec(&mut pins, bpins);
                        cbit ^= *bc;
                    } else {
                        q_basis.insert(lead, (pairs.clone(), pins.clone(), cbit));
                        break;
                    }
                }
                if pairs.is_empty() && !pins.is_empty() {
                    // Check if we can set `XOR_{p in pins} y_p == !cbit` (`0 = 1` contradiction)!
                    let mut known_xor = false;
                    let mut free_pin = None;
                    for &p in &pins {
                        if let Some(b) = y_star[p].or_else(|| tent_y.get(&p).copied()) {
                            known_xor ^= b;
                        } else if free_pin.is_none() {
                            free_pin = Some(p);
                        } else {
                            tent_y.insert(p, false);
                        }
                    }
                    let want_xor = !cbit;
                    if let Some(fp) = free_pin {
                        tent_y.insert(fp, known_xor ^ want_xor);
                        let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                        if trace.emit_linear_derive(printer, &yl, pins, Vec::new()) {
                            let pruned = trace.extract_pruned_steps();
                            commit_pruned_tentative(&pruned, &tent_y, y_star);
                            stats.xor2_contractions += trace.xor2_merges;
                            stats.factor_forces += trace.factor_forces;
                            return Some(pruned);
                        }
                    } else if known_xor == want_xor {
                        let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                        if trace.emit_linear_derive(printer, &yl, pins, Vec::new()) {
                            let pruned = trace.extract_pruned_steps();
                            commit_pruned_tentative(&pruned, &tent_y, y_star);
                            stats.xor2_contractions += trace.xor2_merges;
                            stats.factor_forces += trace.factor_forces;
                            return Some(pruned);
                        }
                    }
                }
            }

            // 2. `Cycle-Factor`: Check every single cycle (and pairwise XOR of shortest cycles!) for
            //    Dickson rank-2 factorization `Q_C == (L1 ^ c1)(L2 ^ c2) ^ c0` -> `FactorForce`!
            let mut factor_hit: Option<(Vec<usize>, FactorMatch)> = None;
            let can_force = |pins: &[usize], c0: bool, tent_y: &HashMap<usize, bool>| -> bool {
                let mut known_xor = false;
                let mut any_free = false;
                for &p in pins {
                    if let Some(b) = y_star[p].or_else(|| tent_y.get(&p).copied()) {
                        known_xor ^= b;
                    } else {
                        any_free = true;
                    }
                }
                any_free || (known_xor ^ c0)
            };

            for cyc in &cycles {
                if let Some(fm) = try_factor_rank2(&cyc.poly, None) {
                    if can_force(&cyc.pins, fm.c0, &tent_y) {
                        factor_hit = Some((cyc.pins.clone(), fm));
                        break;
                    }
                }
            }
            if factor_hit.is_none() {
                let limit = cycles.len().min(20);
                'pair_cyc: for i in 0..limit {
                    for j in (i + 1)..limit {
                        let mut poly = cycles[i].poly.clone();
                        xor_poly_into(&mut poly, &cycles[j].poly);
                        poly.quad_pairs.sort_unstable();
                        if poly.quad_pairs.is_empty() {
                            continue;
                        }
                        if let Some(fm) = try_factor_rank2(&poly, None) {
                            let mut pins = cycles[i].pins.clone();
                            xor_sorted_vec(&mut pins, &cycles[j].pins);
                            if !pins.is_empty() && can_force(&pins, fm.c0, &tent_y) {
                                factor_hit = Some((pins, fm));
                                break 'pair_cyc;
                            }
                        }
                    }
                }
            }

            if let Some((pins, fm)) = factor_hit {
                let mut known_xor = false;
                let mut free_pin = None;
                for &p in &pins {
                    if let Some(b) = y_star[p].or_else(|| tent_y.get(&p).copied()) {
                        known_xor ^= b;
                    } else if free_pin.is_none() {
                        free_pin = Some(p);
                    } else {
                        tent_y.insert(p, false);
                    }
                }
                if let Some(fp) = free_pin {
                    // Want `c0 ^ total_y_xor == true` so `P == (l1^c1)(l2^c2) ^ 1`!
                    tent_y.insert(fp, !(fm.c0 ^ known_xor));
                }
                let yl = |p: usize| y_star[p].or_else(|| tent_y.get(&p).copied());
                let hit = trace.emit_factor_force(
                    printer,
                    &yl,
                    pins,
                    Vec::new(),
                    fm.l1_mask,
                    fm.l1_const,
                    fm.l2_mask,
                    fm.l2_const,
                );
                if hit || propagate_assigned_fixed_point(printer, &mut trace, &yl, &simple_opts) {
                    let pruned = trace.extract_pruned_steps();
                    commit_pruned_tentative(&pruned, &tent_y, y_star);
                    stats.xor2_contractions += trace.xor2_merges;
                    stats.factor_forces += trace.factor_forces;
                    return Some(pruned);
                }
                continue;
            }

            break;
        }
        None
    }

    fn rec_cycle(
        printer: &QuadPrinter,
        dsu: &WeightedDsu,
        depth: usize,
        max_depth: usize,
        y_star: &mut Vec<Option<bool>>,
        nodes_left: &mut usize,
        stats: &mut SolverStats,
    ) -> Option<G4RefutationTree> {
        if *nodes_left == 0 {
            return None;
        }
        *nodes_left -= 1;
        stats.nodes_visited += 1;

        if let Some(steps) = try_cycle_leaf(printer, dsu, y_star, stats) {
            return Some(G4RefutationTree::Leaf { steps });
        }
        if depth >= max_depth || *nodes_left < 2 {
            return None;
        }

        // Score every unfixed dial by how many SHORT pure-quadratic cycles it collapses!
        let cycles = extract_pure_quad_cycles(printer, dsu);
        let mut cyc_score = [0usize; 64];
        let mut qdeg = [0usize; 64];
        for c in &cycles {
            let wt = c.poly.quad_pairs.len();
            if wt == 0 {
                continue;
            }
            let bonus = if wt <= 2 {
                50
            } else if wt <= 4 {
                15
            } else if wt <= 8 {
                4
            } else {
                1
            };
            let mut seen_v = 0u64;
            for &(u, v) in &c.poly.quad_pairs {
                seen_v |= (1u64 << u) | (1u64 << v);
            }
            while seen_v != 0 {
                let v = seen_v.trailing_zeros() as usize;
                seen_v &= seen_v - 1;
                cyc_score[v] += bonus;
            }
        }
        for g_raw in &printer.gates {
            let g = dsu.apply_gate(g_raw);
            for &(u, v) in &g.quad_pairs {
                qdeg[u as usize] += 1;
                qdeg[v as usize] += 1;
            }
        }

        let mut best_v = None;
        let mut best_key = (0usize, 0usize);
        for v in 0..printer.m {
            if matches!(dsu.resolve_ro(v), DsuVal::Const(_)) {
                continue;
            }
            let key = (cyc_score[v], qdeg[v]);
            if best_v.is_none() || key > best_key {
                best_key = key;
                best_v = Some(v as u8);
            }
        }
        let split_var = best_v?;
        let snapshot = y_star.clone();
        let mut d0 = dsu.clone();
        let mut d1 = dsu.clone();
        if d0.set_const(split_var as usize, false, 0) == DsuRes::Contradiction
            || d1.set_const(split_var as usize, true, 0) == DsuRes::Contradiction
        {
            return None;
        }

        // Solve `x_v = 1` first, then `x_v = 0`!
        if let Some(t1) = rec_cycle(printer, &d1, depth + 1, max_depth, y_star, nodes_left, stats) {
            if ((t1.var_mask(printer) >> (split_var as usize)) & 1) == 0 {
                stats.backjumps += 1;
                return Some(t1);
            }
            if let Some(t0) =
                rec_cycle(printer, &d0, depth + 1, max_depth, y_star, nodes_left, stats)
            {
                if ((t0.var_mask(printer) >> (split_var as usize)) & 1) == 0 {
                    stats.backjumps += 1;
                    return Some(t0);
                }
                return Some(G4RefutationTree::Branch {
                    var: split_var,
                    zero: Box::new(t0),
                    one: Box::new(t1),
                });
            }
        }
        *y_star = snapshot;
        None
    }

    let wit = rec_cycle(
        printer,
        &root_dsu,
        0,
        max_depth,
        &mut y_star,
        &mut nodes_left,
        &mut stats,
    )
    .map(|tree| {
        let mut ref_pins = HashSet::new();
        tree.collect_pins(&mut ref_pins);
        let mut clean_y = vec![None; n_out];
        for &p in &ref_pins {
            clean_y[p] = y_star[p];
        }
        let max_pin = ref_pins.iter().copied().max().unwrap_or(0);
        let td = tree.depth();
        let tl = tree.leaves();
        G4Witness {
            y_star: clean_y,
            tree,
            k_star: max_pin + 1,
            pins_used: ref_pins.len(),
            tree_depth: td,
            tree_leaves: tl,
            stats,
        }
    });

    (wit, diag)
}

// ---------------------------------------------------------------------------
// Strategy 3 — `PolyBend-Proxy` (Smooth Polynomial-Bending BP + Cavity Symmetry-Breaking)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct BentFactor {
    vars: Vec<usize>,
    /// Weighted assignments `(mask, weight)` for arity `k <= 5`.
    entries: Vec<(u8, f64)>,
}

#[derive(Clone, Debug)]
struct BentFactorGraphBp {
    m: usize,
    factors: Vec<BentFactor>,
    var_edges: Vec<Vec<(usize, usize)>>,
    beliefs: Vec<f64>,
}

impl BentFactorGraphBp {
    fn new(m: usize) -> Self {
        Self {
            m,
            factors: Vec::new(),
            var_edges: vec![Vec::new(); m],
            beliefs: vec![0.5; m],
        }
    }

    /// Add smoothly bent single-quad gate factor at bend `t in (0, 1]`:
    /// `x_c x_d -> t * x_c x_d` (hard linear when `x_c x_d == 0`, soft flip prob `t` when `x_c x_d == 1`).
    fn add_bent_gate(&mut self, gate: &QuadGate, target_bit: bool, bend_t: f64) {
        let vm = gate.var_mask();
        let k = vm.count_ones() as usize;
        assert!(k <= 5, "BentFactorGraphBp supports gate arity <= 5");
        let mut vars = Vec::with_capacity(k);
        let mut tmp = vm;
        while tmp != 0 {
            let v = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            vars.push(v);
        }
        let mut entries = Vec::with_capacity(1 << k);
        for mask in 0..(1usize << k) {
            let mut x = 0u64;
            for (j, &v) in vars.iter().enumerate() {
                if ((mask >> j) & 1) != 0 {
                    x |= 1u64 << v;
                }
            }
            let lin_bit = gate.const_bit ^ (((gate.lin_mask & x).count_ones() & 1) != 0);
            let mut and_bit = false;
            for &(u, v) in &gate.quad_pairs {
                if (((x >> u) & (x >> v)) & 1) != 0 {
                    and_bit ^= true;
                }
            }
            let w = if !and_bit {
                if lin_bit == target_bit { 1.0 } else { 0.0 }
            } else if (lin_bit ^ true) == target_bit {
                bend_t
            } else {
                1.0 - bend_t
            };
            if w > 1e-12 {
                entries.push((mask as u8, w));
            }
        }
        let f_idx = self.factors.len();
        for (j, &v) in vars.iter().enumerate() {
            self.var_edges[v].push((f_idx, j));
        }
        self.factors.push(BentFactor { vars, entries });
    }

    /// Run damped weighted Sum-Product BP under cavity clamps `clamps: &[(var, val)]`.
    /// Returns `Some(beliefs)` if feasible (`Z > 0`), `None` on local contradiction!
    fn run_clamped(
        &self,
        clamps: &[(usize, bool)],
        max_iters: usize,
        damping: f64,
        tol: f64,
    ) -> Option<Vec<f64>> {
        let mut clamp_arr: [Option<bool>; 64] = [None; 64];
        for &(v, b) in clamps {
            clamp_arr[v] = Some(b);
        }
        let nf = self.factors.len();
        if nf == 0 {
            let mut b = vec![0.5; self.m];
            for &(v, val) in clamps {
                b[v] = if val { 1.0 } else { 0.0 };
            }
            return Some(b);
        }

        let mut f2v: Vec<Vec<f64>> = self
            .factors
            .iter()
            .map(|f| vec![0.5; f.vars.len()])
            .collect();
        let mut v2f: Vec<Vec<f64>> = self
            .factors
            .iter()
            .map(|f| vec![0.5; f.vars.len()])
            .collect();

        for _iter in 0..max_iters {
            // 1. Variable -> Factor messages.
            for v in 0..self.m {
                let edges = &self.var_edges[v];
                if edges.is_empty() {
                    continue;
                }
                if let Some(cv) = clamp_arr[v] {
                    let fixed_p = if cv { 1.0 } else { 0.0 };
                    for &(tf, tj) in edges {
                        v2f[tf][tj] = fixed_p;
                    }
                    continue;
                }
                for (e_idx, &(target_f, target_j)) in edges.iter().enumerate() {
                    let mut p0 = 1.0f64;
                    let mut p1 = 1.0f64;
                    let mut n_zero = 0usize;
                    let mut n_one = 0usize;
                    for (o_idx, &(other_f, other_j)) in edges.iter().enumerate() {
                        if o_idx == e_idx {
                            continue;
                        }
                        let msg = f2v[other_f][other_j];
                        if msg <= 1e-14 {
                            n_zero += 1;
                        } else if msg >= 1.0 - 1e-14 {
                            n_one += 1;
                        } else {
                            p0 *= 1.0 - msg;
                            p1 *= msg;
                            let s = p0 + p1;
                            if s > 0.0 {
                                p0 /= s;
                                p1 /= s;
                            }
                        }
                    }
                    if n_zero > 0 && n_one > 0 {
                        return None;
                    }
                    v2f[target_f][target_j] = if n_zero > 0 {
                        0.0
                    } else if n_one > 0 {
                        1.0
                    } else {
                        let s = p0 + p1;
                        if s <= 1e-300 { 0.5 } else { p1 / s }
                    };
                }
            }

            // 2. Factor -> Variable messages.
            let mut max_delta = 0.0f64;
            for f_idx in 0..nf {
                let fac = &self.factors[f_idx];
                let k = fac.vars.len();
                if fac.entries.is_empty() {
                    return None;
                }
                let mut new_msgs = [0.5f64; 5];
                for j in 0..k {
                    let mut sum0 = 0.0f64;
                    let mut sum1 = 0.0f64;
                    for &(mask, base_w) in &fac.entries {
                        let mut w = base_w;
                        for r in 0..k {
                            if r == j {
                                continue;
                            }
                            let pr = v2f[f_idx][r];
                            w *= if ((mask >> r) & 1) != 0 { pr } else { 1.0 - pr };
                        }
                        if ((mask >> j) & 1) != 0 {
                            sum1 += w;
                        } else {
                            sum0 += w;
                        }
                    }
                    let tot = sum0 + sum1;
                    if tot <= 1e-300 {
                        return None;
                    }
                    new_msgs[j] = sum1 / tot;
                }
                for j in 0..k {
                    let updated = (1.0 - damping) * f2v[f_idx][j] + damping * new_msgs[j];
                    let delta = (updated - f2v[f_idx][j]).abs();
                    if delta > max_delta {
                        max_delta = delta;
                    }
                    f2v[f_idx][j] = updated;
                }
            }

            if max_delta < tol {
                break;
            }
        }

        // 3. Variable marginals (checking clamped variables for contradiction!).
        let mut beliefs = vec![0.5; self.m];
        for v in 0..self.m {
            let edges = &self.var_edges[v];
            let mut p0 = 1.0f64;
            let mut p1 = 1.0f64;
            let mut n_zero = 0usize;
            let mut n_one = 0usize;
            for &(f_idx, j) in edges {
                let msg = f2v[f_idx][j];
                if msg <= 1e-14 {
                    n_zero += 1;
                } else if msg >= 1.0 - 1e-14 {
                    n_one += 1;
                } else {
                    p0 *= 1.0 - msg;
                    p1 *= msg;
                    let s = p0 + p1;
                    if s > 0.0 {
                        p0 /= s;
                        p1 /= s;
                    }
                }
            }
            if let Some(cv) = clamp_arr[v] {
                if (!cv && n_one > 0) || (cv && n_zero > 0) {
                    return None;
                }
                beliefs[v] = if cv { 1.0 } else { 0.0 };
            } else {
                if n_zero > 0 && n_one > 0 {
                    return None;
                }
                beliefs[v] = if n_zero > 0 {
                    0.0
                } else if n_one > 0 {
                    1.0
                } else {
                    let s = p0 + p1;
                    if s <= 1e-300 { 0.5 } else { p1 / s }
                };
            }
        }
        Some(beliefs)
    }

    /// Evaluate exact product-of-marginals `Pr[gate(x) = 1 | beliefs]`!
    fn eval_gate_prob_under(gate: &QuadGate, beliefs: &[f64]) -> f64 {
        let vm = gate.var_mask();
        let k = vm.count_ones() as usize;
        let mut vars = [0usize; 5];
        let mut idx = 0usize;
        let mut tmp = vm;
        while tmp != 0 {
            vars[idx] = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            idx += 1;
        }
        let mut p1 = 0.0f64;
        for mask in 0..(1usize << k) {
            let mut x = 0u64;
            let mut w = 1.0f64;
            for j in 0..k {
                let bv = beliefs[vars[j]];
                if ((mask >> j) & 1) != 0 {
                    x |= 1u64 << vars[j];
                    w *= bv;
                } else {
                    w *= 1.0 - bv;
                }
            }
            if gate.eval(x) {
                p1 += w;
            }
        }
        p1.clamp(0.0, 1.0)
    }

    /// Predict `Pr[gate(x) = 1]` using `clamp_dials` (`1` or `2`) symmetry-breaking cavity clamps!
    fn predict_cavity_clamped(&self, gate: &QuadGate, clamp_dials: usize) -> f64 {
        // Choose the highest-degree linear dials of `gate` to clamp (maximizes symmetry-breaking wave!).
        let mut lin_vars = Vec::new();
        let mut lm = gate.lin_mask;
        while lm != 0 {
            let v = lm.trailing_zeros() as usize;
            lm &= lm - 1;
            lin_vars.push(v);
        }
        lin_vars.sort_by(|&a, &b| self.var_edges[b].len().cmp(&self.var_edges[a].len()));

        let k_clamp = clamp_dials.min(lin_vars.len());
        if k_clamp == 0 {
            return Self::eval_gate_prob_under(gate, &self.beliefs);
        }
        let chosen = &lin_vars[..k_clamp];
        let mut sum_p = 0.0f64;
        let mut ok_cnt = 0usize;
        let mut clamp_buf = Vec::with_capacity(k_clamp);
        for assign in 0..(1usize << k_clamp) {
            clamp_buf.clear();
            for (j, &v) in chosen.iter().enumerate() {
                clamp_buf.push((v, ((assign >> j) & 1) != 0));
            }
            if let Some(bel) = self.run_clamped(&clamp_buf, 22, 0.55, 1e-7) {
                sum_p += Self::eval_gate_prob_under(gate, &bel);
                ok_cnt += 1;
            }
        }
        if ok_cnt == 0 {
            0.5
        } else {
            (sum_p / (ok_cnt as f64)).clamp(0.0, 1.0)
        }
    }
}

#[derive(Clone, Debug)]
struct ProxyOutcome {
    avoided: bool,
    true_k_star: Option<usize>,
    minority_hits: usize,
    nontied_steps: usize,
    ties: usize,
    total_steps: usize,
}

/// Evaluate `PolyBend-Proxy` (at bend `t`, `clamp_dials ∈ {1, 2}`) with an invisible exact `#SAT`
/// referee (`m <= 16`)!
fn eval_polybend_proxy(printer: &QuadPrinter, bend_t: f64, clamp_dials: usize) -> ProxyOutcome {
    assert!(printer.m <= 16);
    let mut bp = BentFactorGraphBp::new(printer.m);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut true_k = None;
    let mut hits = 0usize;
    let mut nontied = 0usize;
    let mut ties = 0usize;
    let mut steps = 0usize;

    for (t, gate) in printer.gates.iter().enumerate() {
        if alive.is_empty() {
            break;
        }
        steps += 1;
        let est_p = bp.predict_cavity_clamped(gate, clamp_dials);
        if (est_p - 0.5).abs() < 1e-7 {
            ties += 1;
        }
        let pick = est_p < 0.5 - 1e-12;

        // Invisible external exact referee!
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        if n0 != n1 {
            nontied += 1;
            if pick == (n1 < n0) {
                hits += 1;
            }
        }
        alive.retain(|&x| gate.eval(x as u64) == pick);
        if alive.is_empty() {
            true_k = Some(t + 1);
            break;
        }
        bp.add_bent_gate(gate, pick, bend_t);
    }

    ProxyOutcome {
        avoided: true_k.is_some(),
        true_k_star: true_k,
        minority_hits: hits,
        nontied_steps: nontied,
        ties,
        total_steps: steps,
    }
}

/// Unclamped raw Sum-Product BP baseline (Wave 18 `BPSteer` raw fixed-point reference, supporting
/// both arity-4 Goldreich-4 and arity-5 Goldreich-5!).
fn eval_raw_bp_baseline(printer: &QuadPrinter) -> ProxyOutcome {
    assert!(printer.m <= 16);
    // For arity <= 4, use exact `FactorGraphBp` from `beam_eraser`; for arity 5, use `BentFactorGraphBp` at `t=1.0, clamp=0`!
    let mut bp_bent = BentFactorGraphBp::new(printer.m);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut true_k = None;
    let mut hits = 0usize;
    let mut nontied = 0usize;
    let mut ties = 0usize;
    let mut steps = 0usize;

    let mut opt_bp4 = printer
        .to_local_gates()
        .map(|lg| (FactorGraphBp::new(printer.m), lg));

    for (t, gate) in printer.gates.iter().enumerate() {
        if alive.is_empty() {
            break;
        }
        steps += 1;
        let est_p = if let Some((ref bp4, ref lg)) = opt_bp4 {
            bp4.predict_gate_prob(&lg[t])
        } else {
            let bel = bp_bent
                .run_clamped(&[], 22, 0.55, 1e-7)
                .unwrap_or_else(|| vec![0.5; printer.m]);
            BentFactorGraphBp::eval_gate_prob_under(gate, &bel)
        };
        if (est_p - 0.5).abs() < 1e-7 {
            ties += 1;
        }
        let pick = est_p < 0.5 - 1e-12;

        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        if n0 != n1 {
            nontied += 1;
            if pick == (n1 < n0) {
                hits += 1;
            }
        }
        alive.retain(|&x| gate.eval(x as u64) == pick);
        if alive.is_empty() {
            true_k = Some(t + 1);
            break;
        }
        if let Some((ref mut bp4, ref lg)) = opt_bp4 {
            bp4.add_gate_factor(&lg[t], pick);
            let _ = bp4.run(25, 0.55, 1e-7);
        } else {
            bp_bent.add_bent_gate(gate, pick, 1.0);
        }
    }

    ProxyOutcome {
        avoided: true_k.is_some(),
        true_k_star: true_k,
        minority_hits: hits,
        nontied_steps: nontied,
        ties,
        total_steps: steps,
    }
}

fn eval_rand_coin(printer: &QuadPrinter, seed: u64) -> ProxyOutcome {
    assert!(printer.m <= 16);
    let mut rng = SplitMix64::new(seed);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut true_k = None;
    let mut hits = 0usize;
    let mut nontied = 0usize;
    let mut steps = 0usize;

    for (t, gate) in printer.gates.iter().enumerate() {
        if alive.is_empty() {
            break;
        }
        steps += 1;
        let pick = (rng.next_u64() & 1) != 0;
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        if n0 != n1 {
            nontied += 1;
            if pick == (n1 < n0) {
                hits += 1;
            }
        }
        alive.retain(|&x| gate.eval(x as u64) == pick);
        if alive.is_empty() {
            true_k = Some(t + 1);
            break;
        }
    }

    ProxyOutcome {
        avoided: true_k.is_some(),
        true_k_star: true_k,
        minority_hits: hits,
        nontied_steps: nontied,
        ties: 0,
        total_steps: steps,
    }
}

// ---------------------------------------------------------------------------
// Report Data Structures (Experiments 1, 2, 3, 4)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct FrontierRow {
    family: String,
    m: usize,
    n_out: usize,
    stretch: String,
    trials: usize,
    // Wave 18 baseline: SplitBranch_Adaptive (s_max = 8)
    w18_ok: f64,
    w18_leaves: Option<f64>,
    w18_depth: Option<f64>,
    w18_ms: f64,
    // Strategy 1: 2XOR-Collapse
    x2c_ok: f64,
    x2c_nodes: Option<f64>,
    x2c_leaves: Option<f64>,
    x2c_depth: Option<f64>,
    x2c_pins: Option<f64>,
    x2c_ms: f64,
    // Strategy 2: Cycle-Beam (depth <= 4, B <= 64)
    cyc_ok: f64,
    cyc_nodes: Option<f64>,
    cyc_dim_mean: f64,
    cyc_2cyc_mean: f64,
    cyc_d0_fac_rate: f64,
    cyc_ms: f64,
    // Strategy 4: Bounded-CDCL-Avoid (B_nodes <= 512)
    cdcl_ok: f64,
    cdcl_nodes: Option<f64>,
    cdcl_leaves: Option<f64>,
    cdcl_depth: Option<f64>,
    cdcl_pins: Option<f64>,
    cdcl_bj: Option<f64>,
    cdcl_x2: Option<f64>,
    cdcl_ff: Option<f64>,
    cdcl_rref: Option<f64>,
    cdcl_ms: f64,
    // Verification
    all_certs_ok: bool,
    all_exh_ok: bool,
}

#[derive(Clone, Debug)]
struct PhaseRow {
    family: String,
    m: usize,
    d2_ceil: usize,
    trials: usize,
    w18_n100: Option<usize>,
    w18_n_mean: Option<f64>,
    x2c_n100: Option<usize>,
    x2c_n_mean: Option<f64>,
    cdcl_n100: Option<usize>,
    cdcl_n_mean: Option<f64>,
    cdcl_ratio_m: Option<f64>,
    all_certs_ok: bool,
}

#[derive(Clone, Debug)]
struct TreeScaleRow {
    family: String,
    stretch: String,
    m: usize,
    n_out: usize,
    trials: usize,
    budget: usize,
    cdcl_ok: f64,
    nodes_mean: Option<f64>,
    nodes_median: Option<f64>,
    leaves_mean: Option<f64>,
    depth_mean: Option<f64>,
    bj_mean: Option<f64>,
    x2_mean: Option<f64>,
    ff_mean: Option<f64>,
    rref_mean: Option<f64>,
    ms_mean: f64,
    all_certs_ok: bool,
}

#[derive(Clone, Debug)]
struct TreeScaleFit {
    family: String,
    stretch: String,
    power_gamma: Option<f64>,
    power_r2: Option<f64>,
    exp2_alpha: Option<f64>,
    exp2_r2: Option<f64>,
}

#[derive(Clone, Debug)]
struct PolyBendRow {
    family: String,
    m: usize,
    n_out: usize,
    stretch: String,
    trials: usize,
    greedy_k: f64,
    true_tie_rate: f64,
    rand_avoid: f64,
    rand_acc: f64,
    raw_bp_avoid: f64,
    raw_bp_acc: f64,
    raw_bp_tie: f64,
    pb025_avoid: f64,
    pb025_k: Option<f64>,
    pb025_acc: f64,
    pb025_tie: f64,
    pb050_avoid: f64,
    pb050_k: Option<f64>,
    pb050_acc: f64,
    pb050_tie: f64,
    pb075_avoid: f64,
    pb075_k: Option<f64>,
    pb075_acc: f64,
    pb075_tie: f64,
    pb100_avoid: f64,
    pb100_k: Option<f64>,
    pb100_acc: f64,
    pb100_tie: f64,
    pb2d_avoid: f64,
    pb2d_k: Option<f64>,
    pb2d_acc: f64,
    pb2d_tie: f64,
}

#[derive(Clone, Debug)]
struct AblationRow {
    m: usize,
    n_out: usize,
    stretch: String,
    trials: usize,
    w18_ok: f64,
    w18_leaves: Option<f64>,
    x2c_ok: f64,
    x2c_nodes: Option<f64>,
    fr_ok: f64,
    fr_nodes: Option<f64>,
    cdcl_ok: f64,
    cdcl_nodes: Option<f64>,
    cdcl_bj: Option<f64>,
    all_certs_ok: bool,
}

#[derive(Clone, Debug)]
pub struct G4EraserReport {
    pub elapsed_secs: f64,
    pub threads: usize,
    pub node_budget: usize,
    pub all_certs_verified: bool,
    pub all_exhaustive_verified: bool,
    frontier_rows: Vec<FrontierRow>,
    phase_rows: Vec<PhaseRow>,
    tree_scale_rows: Vec<TreeScaleRow>,
    tree_scale_fits: Vec<TreeScaleFit>,
    polybend_rows: Vec<PolyBendRow>,
    ablation_rows: Vec<AblationRow>,
}

// ---------------------------------------------------------------------------
// Minimum-Stretch Binary Search Helper
// ---------------------------------------------------------------------------

fn min_prefix_g4<F>(printer: &QuadPrinter, n_max: usize, solver: F) -> Option<(usize, G4Witness)>
where
    F: Fn(&QuadPrinter) -> Option<G4Witness>,
{
    let full = printer.prefix(n_max);
    let wit_hi = solver(&full)?;
    assert!(verify_g4_tree(&full, &wit_hi));

    let mut lo = (printer.m + 1).min(n_max);
    let mut hi = n_max;
    let mut best = wit_hi;

    // Fast check at `m + 1` first! (Huge speedup on `Goldreich4_Hub` & small `m`!)
    {
        let p_lo = printer.prefix(lo);
        if let Some(w) = solver(&p_lo) {
            if verify_g4_tree(&p_lo, &w) {
                return Some((lo, w));
            }
        }
        lo += 1;
    }

    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let sub = printer.prefix(mid);
        if let Some(w) = solver(&sub) {
            if verify_g4_tree(&sub, &w) {
                hi = mid;
                best = w;
                continue;
            }
        }
        lo = mid + 1;
    }
    Some((hi, best))
}

fn min_prefix_w18(printer: &QuadPrinter, n_max: usize, s_max: usize) -> Option<usize> {
    let full = printer.prefix(n_max);
    let wit_hi = solve_split_branch_adaptive(&full, s_max)?;
    assert!(verify_refutation_tree(&full, &wit_hi));

    let mut lo = (printer.m + 1).min(n_max);
    let mut hi = n_max;
    {
        let p_lo = printer.prefix(lo);
        if let Some(w) = solve_split_branch_adaptive(&p_lo, s_max) {
            if verify_refutation_tree(&p_lo, &w) {
                return Some(lo);
            }
        }
        lo += 1;
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let sub = printer.prefix(mid);
        if let Some(w) = solve_split_branch_adaptive(&sub, s_max) {
            if verify_refutation_tree(&sub, &w) {
                hi = mid;
                continue;
            }
        }
        lo = mid + 1;
    }
    Some(hi)
}

// ---------------------------------------------------------------------------
// Top-Level 32-Core Time-Boxed Benchmark Runner (`< 45s` guaranteed!)
// ---------------------------------------------------------------------------

pub fn run_g4_eraser(cfg: &G4EraserConfig) -> G4EraserReport {
    let t0 = Instant::now();
    let all_ms: Vec<usize> = [12, 16, 20, 24, 32, 48, 64]
        .into_iter()
        .filter(|&m| m <= cfg.max_m)
        .collect();
    let families = ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich4_DenseLin"];

    let opt_x2c = G4CollapseOpts::strategy_1_2xor_collapse(cfg.node_budget);
    let opt_cdcl = G4CollapseOpts::strategy_4_bounded_cdcl(cfg.node_budget);

    // -----------------------------------------------------------------------
    // Experiment 1: Frontier Matrix (All 3 Families × 7 m-values × 5 Tight Stretches)
    // -----------------------------------------------------------------------
    let mut exp1_jobs: Vec<(String, usize, usize, String, usize)> = Vec::new();
    for &fam in &families {
        for &m in &all_ms {
            let trials = if m >= 48 {
                cfg.trials.min(10)
            } else {
                cfg.trials
            };
            let stretches = [
                (m + 1, "m+1"),
                (((11 * m + 5) / 10).max(m + 2), "1.1m"),
                ((5 * m) / 4, "1.25m"),
                ((3 * m) / 2, "1.5m"),
                (2 * m, "2m"),
            ];
            for (n_out, lbl) in stretches {
                exp1_jobs.push((fam.to_string(), m, n_out, lbl.to_string(), trials));
            }
        }
    }

    let frontier_rows: Vec<FrontierRow> = parallel_map(&exp1_jobs, cfg.threads, |job| {
        let (fam, m, n_out, stretch, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;

        let mut w18_leaves = Vec::new();
        let mut w18_depths = Vec::new();
        let mut w18_ms = 0.0;

        let mut x2c_nodes = Vec::new();
        let mut x2c_leaves = Vec::new();
        let mut x2c_depths = Vec::new();
        let mut x2c_pins = Vec::new();
        let mut x2c_ms = 0.0;

        let mut cyc_nodes = Vec::new();
        let mut cyc_dims = Vec::new();
        let mut cyc_2cs = Vec::new();
        let mut cyc_d0_fac_any = 0usize;
        let mut cyc_ms = 0.0;

        let mut cdcl_nodes = Vec::new();
        let mut cdcl_leaves = Vec::new();
        let mut cdcl_depths = Vec::new();
        let mut cdcl_pins = Vec::new();
        let mut cdcl_bjs = Vec::new();
        let mut cdcl_x2s = Vec::new();
        let mut cdcl_ffs = Vec::new();
        let mut cdcl_rrefs = Vec::new();
        let mut cdcl_ms = 0.0;

        let mut all_certs_ok = true;
        let mut all_exh_ok = true;

        for tr in 0..trials {
            let seed = 0x64F0_0000u64
                ^ hash_tag(fam)
                ^ ((m as u64) << 32)
                ^ ((n_out as u64) << 16)
                ^ (tr as u64);
            let pr = gen_g4_printer(fam, m, n_out, seed);

            // Baseline: Wave 18 `SplitBranch_Adaptive` (s_max = 8)
            let tw = Instant::now();
            let w18 = solve_split_branch_adaptive(&pr, 8);
            w18_ms += tw.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = w18 {
                if !verify_refutation_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16
                    && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star))
                {
                    all_exh_ok = false;
                }
                w18_leaves.push(w.tree_leaves as f64);
                w18_depths.push(w.tree_depth as f64);
            }

            // Strategy 1: `2XOR-Collapse`
            let tx = Instant::now();
            let x2c = solve_g4_collapse(&pr, &opt_x2c);
            x2c_ms += tx.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = x2c {
                if !verify_g4_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16
                    && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star))
                {
                    all_exh_ok = false;
                }
                x2c_nodes.push(w.stats.nodes_visited as f64);
                x2c_leaves.push(w.tree_leaves as f64);
                x2c_depths.push(w.tree_depth as f64);
                x2c_pins.push(w.pins_used as f64);
            }

            // Strategy 2: `Cycle-Beam` (depth <= 4, B <= 64)
            let tc = Instant::now();
            let (cyc, cdiag) = solve_cycle_beam(&pr, 4, 64);
            cyc_ms += tc.elapsed().as_secs_f64() * 1000.0;
            cyc_dims.push(cdiag.dim_cycle_space as f64);
            cyc_2cs.push(cdiag.num_2cycles as f64);
            if cdiag.depth0_factor_hits > 0 {
                cyc_d0_fac_any += 1;
            }
            if let Some(w) = cyc {
                if !verify_g4_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16
                    && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star))
                {
                    all_exh_ok = false;
                }
                cyc_nodes.push(w.stats.nodes_visited as f64);
            }

            // Strategy 4: `Bounded-CDCL-Avoid`
            let td = Instant::now();
            let cdcl = solve_g4_collapse(&pr, &opt_cdcl);
            cdcl_ms += td.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = cdcl {
                if !verify_g4_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16
                    && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star))
                {
                    all_exh_ok = false;
                }
                cdcl_nodes.push(w.stats.nodes_visited as f64);
                cdcl_leaves.push(w.tree_leaves as f64);
                cdcl_depths.push(w.tree_depth as f64);
                cdcl_pins.push(w.pins_used as f64);
                cdcl_bjs.push(w.stats.backjumps as f64);
                cdcl_x2s.push(w.stats.xor2_contractions as f64);
                cdcl_ffs.push(w.stats.factor_forces as f64);
                cdcl_rrefs.push(w.stats.rref_mined as f64);
            }
        }

        let tf = trials as f64;
        FrontierRow {
            family: fam.clone(),
            m,
            n_out,
            stretch: stretch.clone(),
            trials,
            w18_ok: (w18_leaves.len() as f64) / tf,
            w18_leaves: mean_opt(&w18_leaves),
            w18_depth: mean_opt(&w18_depths),
            w18_ms: w18_ms / tf,
            x2c_ok: (x2c_nodes.len() as f64) / tf,
            x2c_nodes: mean_opt(&x2c_nodes),
            x2c_leaves: mean_opt(&x2c_leaves),
            x2c_depth: mean_opt(&x2c_depths),
            x2c_pins: mean_opt(&x2c_pins),
            x2c_ms: x2c_ms / tf,
            cyc_ok: (cyc_nodes.len() as f64) / tf,
            cyc_nodes: mean_opt(&cyc_nodes),
            cyc_dim_mean: mean_opt(&cyc_dims).unwrap_or(0.0),
            cyc_2cyc_mean: mean_opt(&cyc_2cs).unwrap_or(0.0),
            cyc_d0_fac_rate: (cyc_d0_fac_any as f64) / tf,
            cyc_ms: cyc_ms / tf,
            cdcl_ok: (cdcl_nodes.len() as f64) / tf,
            cdcl_nodes: mean_opt(&cdcl_nodes),
            cdcl_leaves: mean_opt(&cdcl_leaves),
            cdcl_depth: mean_opt(&cdcl_depths),
            cdcl_pins: mean_opt(&cdcl_pins),
            cdcl_bj: mean_opt(&cdcl_bjs),
            cdcl_x2: mean_opt(&cdcl_x2s),
            cdcl_ff: mean_opt(&cdcl_ffs),
            cdcl_rref: mean_opt(&cdcl_rrefs),
            cdcl_ms: cdcl_ms / tf,
            all_certs_ok,
            all_exh_ok,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment 2A: Exact Phase-Transition Stretch `N*(m)` (Binary Search `[m+1, n_max]`)
    // -----------------------------------------------------------------------
    let mut phase_jobs: Vec<(String, usize, usize)> = Vec::new();
    for &fam in &families {
        for &m in &all_ms {
            let trials = if m >= 48 { 8 } else { 10 };
            phase_jobs.push((fam.to_string(), m, trials));
        }
    }

    let phase_rows: Vec<PhaseRow> = parallel_map(&phase_jobs, cfg.threads, |&(ref fam, m, trials)| {
        let d2 = d2_monomial_dim(m);
        let n_max = match fam.as_str() {
            "Goldreich4_Hub" => (4 * m).min(d2 + 16),
            "Goldreich4_Unif" => (5 * m).min(d2 + 16),
            _ => (6 * m).min(d2 + 16),
        };
        let mut w18_ks = Vec::new();
        let mut x2c_ks = Vec::new();
        let mut cdcl_ks = Vec::new();
        let mut all_ok = true;

        for tr in 0..trials {
            let seed = 0x5CA4_0000u64 ^ hash_tag(fam) ^ ((m as u64) << 24) ^ (tr as u64);
            let pr = gen_g4_printer(fam, m, n_max, seed);

            if let Some(k) = min_prefix_w18(&pr, n_max, 8) {
                w18_ks.push(k);
            }
            if let Some((k, w)) = min_prefix_g4(&pr, n_max, |sub| solve_g4_collapse(sub, &opt_x2c)) {
                let sub = pr.prefix(k);
                if !verify_g4_tree(&sub, &w) {
                    all_ok = false;
                }
                x2c_ks.push(k);
            }
            if let Some((k, w)) = min_prefix_g4(&pr, n_max, |sub| solve_g4_collapse(sub, &opt_cdcl)) {
                let sub = pr.prefix(k);
                if !verify_g4_tree(&sub, &w) {
                    all_ok = false;
                }
                cdcl_ks.push(k);
            }
        }

        let to_f = |v: &[usize]| -> Vec<f64> { v.iter().map(|&x| x as f64).collect() };
        let n100 = |v: &[usize]| -> Option<usize> {
            if v.len() == trials {
                v.iter().copied().max()
            } else {
                None
            }
        };
        let cdcl_mean = mean_opt(&to_f(&cdcl_ks));
        PhaseRow {
            family: fam.clone(),
            m,
            d2_ceil: d2 + 1,
            trials,
            w18_n100: n100(&w18_ks),
            w18_n_mean: mean_opt(&to_f(&w18_ks)),
            x2c_n100: n100(&x2c_ks),
            x2c_n_mean: mean_opt(&to_f(&x2c_ks)),
            cdcl_n100: n100(&cdcl_ks),
            cdcl_n_mean: cdcl_mean,
            cdcl_ratio_m: cdcl_mean.map(|v| v / (m as f64)),
            all_certs_ok: all_ok,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment 2B: Dedicated Tree-Size Scaling `T(m)` Exponential-Knee Probe (`B_nodes = 1536`)
    // -----------------------------------------------------------------------
    let scale_ms: Vec<usize> = [12, 16, 20, 24, 28, 32, 40, 48, 64]
        .into_iter()
        .filter(|&m| m <= cfg.max_m)
        .collect();
    let tree_budget = cfg.node_budget.max(1536);
    let opt_scale = G4CollapseOpts::strategy_4_bounded_cdcl(tree_budget);

    let mut ts_jobs: Vec<(String, String, usize, usize, usize)> = Vec::new();
    for &(fam, stretch_lbl) in &[
        ("Goldreich4_Unif", "m+1"),
        ("Goldreich4_Unif", "1.25m"),
        ("Goldreich4_Unif", "1.5m"),
        ("Goldreich4_Hub", "m+1"),
        ("Goldreich4_DenseLin", "1.5m"),
    ] {
        for &m in &scale_ms {
            let n_out = match stretch_lbl {
                "m+1" => m + 1,
                "1.25m" => (5 * m) / 4,
                "1.5m" => (3 * m) / 2,
                _ => unreachable!(),
            };
            let trials = if m >= 48 { 8 } else if m >= 32 { 12 } else { 16 };
            ts_jobs.push((fam.to_string(), stretch_lbl.to_string(), m, n_out, trials));
        }
    }

    let tree_scale_rows: Vec<TreeScaleRow> = parallel_map(&ts_jobs, cfg.threads, |job| {
        let (fam, stretch, m, n_out, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;
        let mut nodes = Vec::new();
        let mut leaves = Vec::new();
        let mut depths = Vec::new();
        let mut bjs = Vec::new();
        let mut x2s = Vec::new();
        let mut ffs = Vec::new();
        let mut rrefs = Vec::new();
        let mut ms_tot = 0.0;
        let mut all_ok = true;

        for tr in 0..trials {
            let seed = 0x7AEE_0000u64
                ^ hash_tag(fam)
                ^ hash_tag(stretch)
                ^ ((m as u64) << 24)
                ^ (tr as u64);
            let pr = gen_g4_printer(fam, m, n_out, seed);
            let ts = Instant::now();
            let res = solve_g4_collapse(&pr, &opt_scale);
            ms_tot += ts.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = res {
                if !verify_g4_tree(&pr, &w) {
                    all_ok = false;
                }
                nodes.push(w.stats.nodes_visited as f64);
                leaves.push(w.tree_leaves as f64);
                depths.push(w.tree_depth as f64);
                bjs.push(w.stats.backjumps as f64);
                x2s.push(w.stats.xor2_contractions as f64);
                ffs.push(w.stats.factor_forces as f64);
                rrefs.push(w.stats.rref_mined as f64);
            }
        }

        TreeScaleRow {
            family: fam.clone(),
            stretch: stretch.clone(),
            m,
            n_out,
            trials,
            budget: tree_budget,
            cdcl_ok: (nodes.len() as f64) / (trials as f64),
            nodes_mean: mean_opt(&nodes),
            nodes_median: median_opt(&nodes),
            leaves_mean: mean_opt(&leaves),
            depth_mean: mean_opt(&depths),
            bj_mean: mean_opt(&bjs),
            x2_mean: mean_opt(&x2s),
            ff_mean: mean_opt(&ffs),
            rref_mean: mean_opt(&rrefs),
            ms_mean: ms_tot / (trials as f64),
            all_certs_ok: all_ok,
        }
    });

    // Fit `T(m)` power-law `m^gamma` AND exponential `2^(alpha * m)` over rows with `>= 75%` solve rate!
    let mut tree_scale_fits = Vec::new();
    for &(fam, stretch_lbl) in &[
        ("Goldreich4_Unif", "m+1"),
        ("Goldreich4_Unif", "1.25m"),
        ("Goldreich4_Unif", "1.5m"),
        ("Goldreich4_Hub", "m+1"),
        ("Goldreich4_DenseLin", "1.5m"),
    ] {
        let pts: Vec<(f64, f64)> = tree_scale_rows
            .iter()
            .filter(|r| r.family == fam && r.stretch == stretch_lbl && r.cdcl_ok >= 0.75)
            .filter_map(|r| r.nodes_mean.map(|y| (r.m as f64, y)))
            .collect();
        let p_fit = fit_power_law(&pts);
        let e_fit = fit_exp_base2_rate(&pts);
        tree_scale_fits.push(TreeScaleFit {
            family: fam.to_string(),
            stretch: stretch_lbl.to_string(),
            power_gamma: p_fit.map(|x| x.0),
            power_r2: p_fit.map(|x| x.1),
            exp2_alpha: e_fit.map(|x| x.0),
            exp2_r2: e_fit.map(|x| x.1),
        });
    }

    // -----------------------------------------------------------------------
    // Experiment 3: Strategy 3 (`PolyBend-Proxy`) at `t = 0.25, 0.50, 0.75, 1.00` + 2-Dial Probe
    // -----------------------------------------------------------------------
    let mut pb_jobs: Vec<(String, usize, usize, String, usize)> = Vec::new();
    for &fam in &[
        "Goldreich3_Unif",
        "Goldreich4_Unif",
        "Goldreich4_Hub",
        "Goldreich4_DenseLin",
    ] {
        for &m in &[12usize, 16] {
            if m > cfg.max_m {
                continue;
            }
            let trials = if m == 16 { 16 } else { 24 };
            pb_jobs.push((fam.to_string(), m, m + 1, "m+1".to_string(), trials));
            pb_jobs.push((fam.to_string(), m, (3 * m) / 2, "1.5m".to_string(), trials));
        }
    }

    let polybend_rows: Vec<PolyBendRow> = parallel_map(&pb_jobs, cfg.threads, |job| {
        let (fam, m, n_out, stretch, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;

        let mut g_ks = Vec::new();
        let acc_run = |outs: &[ProxyOutcome]| -> (f64, Option<f64>, f64, f64) {
            let av = outs.iter().filter(|o| o.avoided).count() as f64 / (outs.len().max(1) as f64);
            let ks: Vec<f64> = outs
                .iter()
                .filter_map(|o| o.true_k_star.map(|k| k as f64))
                .collect();
            let hits: usize = outs.iter().map(|o| o.minority_hits).sum();
            let nt: usize = outs.iter().map(|o| o.nontied_steps).sum();
            let ties: usize = outs.iter().map(|o| o.ties).sum();
            let tot: usize = outs.iter().map(|o| o.total_steps).sum();
            let acc = if nt > 0 { hits as f64 / nt as f64 } else { 0.0 };
            let tr = if tot > 0 { ties as f64 / tot as f64 } else { 0.0 };
            (av, mean_opt(&ks), acc, tr)
        };

        let mut rand_o = Vec::with_capacity(trials);
        let mut raw_o = Vec::with_capacity(trials);
        let mut pb025_o = Vec::with_capacity(trials);
        let mut pb050_o = Vec::with_capacity(trials);
        let mut pb075_o = Vec::with_capacity(trials);
        let mut pb100_o = Vec::with_capacity(trials);
        let mut pb2d_o = Vec::with_capacity(trials);

        for tr in 0..trials {
            let seed = 0xB3AD_0000u64
                ^ hash_tag(fam)
                ^ ((m as u64) << 24)
                ^ ((n_out as u64) << 12)
                ^ (tr as u64);
            let pr = gen_g4_printer(fam, m, n_out, seed);
            let (gk, _) = greedy_exact_freeze_quad(&pr);
            if let Some(k) = gk {
                g_ks.push(k as f64);
            }
            rand_o.push(eval_rand_coin(&pr, seed ^ 0x5A5A_A5A5));
            raw_o.push(eval_raw_bp_baseline(&pr));
            pb025_o.push(eval_polybend_proxy(&pr, 0.25, 1));
            pb050_o.push(eval_polybend_proxy(&pr, 0.50, 1));
            pb075_o.push(eval_polybend_proxy(&pr, 0.75, 1));
            pb100_o.push(eval_polybend_proxy(&pr, 1.00, 1));
            pb2d_o.push(eval_polybend_proxy(&pr, 0.50, 2));
        }

        let (r_av, _, r_acc, _) = acc_run(&rand_o);
        let (rb_av, _, rb_acc, rb_tie) = acc_run(&raw_o);
        let (p25_av, p25_k, p25_acc, p25_tie) = acc_run(&pb025_o);
        let (p50_av, p50_k, p50_acc, p50_tie) = acc_run(&pb050_o);
        let (p75_av, p75_k, p75_acc, p75_tie) = acc_run(&pb075_o);
        let (p10_av, p10_k, p10_acc, p10_tie) = acc_run(&pb100_o);
        let (p2d_av, p2d_k, p2d_acc, p2d_tie) = acc_run(&pb2d_o);
        let exact_nt: usize = raw_o.iter().map(|o| o.nontied_steps).sum();
        let exact_tot: usize = raw_o.iter().map(|o| o.total_steps).sum();
        let true_tie_rate = if exact_tot > 0 {
            1.0 - (exact_nt as f64) / (exact_tot as f64)
        } else {
            0.0
        };

        PolyBendRow {
            family: fam.clone(),
            m,
            n_out,
            stretch: stretch.clone(),
            trials,
            greedy_k: mean_opt(&g_ks).unwrap_or(0.0),
            true_tie_rate,
            rand_avoid: r_av,
            rand_acc: r_acc,
            raw_bp_avoid: rb_av,
            raw_bp_acc: rb_acc,
            raw_bp_tie: rb_tie,
            pb025_avoid: p25_av,
            pb025_k: p25_k,
            pb025_acc: p25_acc,
            pb025_tie: p25_tie,
            pb050_avoid: p50_av,
            pb050_k: p50_k,
            pb050_acc: p50_acc,
            pb050_tie: p50_tie,
            pb075_avoid: p75_av,
            pb075_k: p75_k,
            pb075_acc: p75_acc,
            pb075_tie: p75_tie,
            pb100_avoid: p10_av,
            pb100_k: p10_k,
            pb100_acc: p10_acc,
            pb100_tie: p10_tie,
            pb2d_avoid: p2d_av,
            pb2d_k: p2d_k,
            pb2d_acc: p2d_acc,
            pb2d_tie: p2d_tie,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment 4: Mechanism Ablation on `Goldreich4_Unif` (`m = 32, 48, 64`)
    // -----------------------------------------------------------------------
    let opt_fr = G4CollapseOpts::ablation_factor_rref(cfg.node_budget);
    let mut abl_jobs: Vec<(usize, usize, String, usize)> = Vec::new();
    for &m in &[32usize, 48, 64] {
        if m > cfg.max_m {
            continue;
        }
        let trials = 12usize;
        for (n_out, lbl) in [(m + 1, "m+1"), ((5 * m) / 4, "1.25m"), ((3 * m) / 2, "1.5m")] {
            abl_jobs.push((m, n_out, lbl.to_string(), trials));
        }
    }

    let ablation_rows: Vec<AblationRow> = parallel_map(&abl_jobs, cfg.threads, |job| {
        let (m, n_out, stretch, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;
        let mut w18_l = Vec::new();
        let mut x2c_n = Vec::new();
        let mut fr_n = Vec::new();
        let mut cdcl_n = Vec::new();
        let mut cdcl_bj = Vec::new();
        let mut all_ok = true;

        for tr in 0..trials {
            let seed = 0xAB1A_0000u64 ^ ((m as u64) << 24) ^ ((n_out as u64) << 12) ^ (tr as u64);
            let pr = gen_g4_printer("Goldreich4_Unif", m, n_out, seed);

            if let Some(w) = solve_split_branch_adaptive(&pr, 8) {
                if !verify_refutation_tree(&pr, &w) {
                    all_ok = false;
                }
                w18_l.push(w.tree_leaves as f64);
            }
            if let Some(w) = solve_g4_collapse(&pr, &opt_x2c) {
                if !verify_g4_tree(&pr, &w) {
                    all_ok = false;
                }
                x2c_n.push(w.stats.nodes_visited as f64);
            }
            if let Some(w) = solve_g4_collapse(&pr, &opt_fr) {
                if !verify_g4_tree(&pr, &w) {
                    all_ok = false;
                }
                fr_n.push(w.stats.nodes_visited as f64);
            }
            if let Some(w) = solve_g4_collapse(&pr, &opt_cdcl) {
                if !verify_g4_tree(&pr, &w) {
                    all_ok = false;
                }
                cdcl_n.push(w.stats.nodes_visited as f64);
                cdcl_bj.push(w.stats.backjumps as f64);
            }
        }

        let tf = trials as f64;
        AblationRow {
            m,
            n_out,
            stretch: stretch.clone(),
            trials,
            w18_ok: w18_l.len() as f64 / tf,
            w18_leaves: mean_opt(&w18_l),
            x2c_ok: x2c_n.len() as f64 / tf,
            x2c_nodes: mean_opt(&x2c_n),
            fr_ok: fr_n.len() as f64 / tf,
            fr_nodes: mean_opt(&fr_n),
            cdcl_ok: cdcl_n.len() as f64 / tf,
            cdcl_nodes: mean_opt(&cdcl_n),
            cdcl_bj: mean_opt(&cdcl_bj),
            all_certs_ok: all_ok,
        }
    });

    let all_certs_verified = frontier_rows.iter().all(|r| r.all_certs_ok)
        && phase_rows.iter().all(|r| r.all_certs_ok)
        && tree_scale_rows.iter().all(|r| r.all_certs_ok)
        && ablation_rows.iter().all(|r| r.all_certs_ok);
    let all_exhaustive_verified = frontier_rows.iter().all(|r| r.all_exh_ok);

    let report = G4EraserReport {
        elapsed_secs: t0.elapsed().as_secs_f64(),
        threads: cfg.threads,
        node_budget: cfg.node_budget,
        all_certs_verified,
        all_exhaustive_verified,
        frontier_rows,
        phase_rows,
        tree_scale_rows,
        tree_scale_fits,
        polybend_rows,
        ablation_rows,
    };

    if let Some(ref path) = cfg.out_path {
        write_report_json(path, &report);
    }

    report
}

// ---------------------------------------------------------------------------
// JSON Serialization (Pure `std`, Zero Crates)
// ---------------------------------------------------------------------------

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn opt_f64_json(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.5}"),
        _ => "null".to_string(),
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    match v {
        Some(x) => format!("{x}"),
        None => "null".to_string(),
    }
}

fn write_report_json(path: &str, rep: &G4EraserReport) {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create g4_eraser output dir");
        }
    }
    let mut out = String::with_capacity(1 << 17);
    out.push_str("{\n");
    out.push_str(&format!("  \"elapsed_secs\": {:.4},\n", rep.elapsed_secs));
    out.push_str(&format!("  \"threads\": {},\n", rep.threads));
    out.push_str(&format!("  \"node_budget\": {},\n", rep.node_budget));
    out.push_str(&format!(
        "  \"all_certs_verified\": {},\n",
        rep.all_certs_verified
    ));
    out.push_str(&format!(
        "  \"all_exhaustive_verified\": {},\n",
        rep.all_exhaustive_verified
    ));

    out.push_str("  \"exp1_frontier\": [\n");
    for (i, r) in rep.frontier_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"n_out\": {}, \"stretch\": {}, \"trials\": {}, \"w18_ok\": {:.4}, \"w18_leaves\": {}, \"w18_depth\": {}, \"w18_ms\": {:.4}, \"x2c_ok\": {:.4}, \"x2c_nodes\": {}, \"x2c_leaves\": {}, \"x2c_depth\": {}, \"x2c_pins\": {}, \"x2c_ms\": {:.4}, \"cyc_ok\": {:.4}, \"cyc_nodes\": {}, \"cyc_dim\": {:.2}, \"cyc_2cyc\": {:.2}, \"cyc_d0_fac_rate\": {:.4}, \"cyc_ms\": {:.4}, \"cdcl_ok\": {:.4}, \"cdcl_nodes\": {}, \"cdcl_leaves\": {}, \"cdcl_depth\": {}, \"cdcl_pins\": {}, \"cdcl_bj\": {}, \"cdcl_x2\": {}, \"cdcl_ff\": {}, \"cdcl_rref\": {}, \"cdcl_ms\": {:.4}, \"certs_ok\": {}, \"exh_ok\": {}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.n_out,
            json_escape(&r.stretch),
            r.trials,
            r.w18_ok,
            opt_f64_json(r.w18_leaves),
            opt_f64_json(r.w18_depth),
            r.w18_ms,
            r.x2c_ok,
            opt_f64_json(r.x2c_nodes),
            opt_f64_json(r.x2c_leaves),
            opt_f64_json(r.x2c_depth),
            opt_f64_json(r.x2c_pins),
            r.x2c_ms,
            r.cyc_ok,
            opt_f64_json(r.cyc_nodes),
            r.cyc_dim_mean,
            r.cyc_2cyc_mean,
            r.cyc_d0_fac_rate,
            r.cyc_ms,
            r.cdcl_ok,
            opt_f64_json(r.cdcl_nodes),
            opt_f64_json(r.cdcl_leaves),
            opt_f64_json(r.cdcl_depth),
            opt_f64_json(r.cdcl_pins),
            opt_f64_json(r.cdcl_bj),
            opt_f64_json(r.cdcl_x2),
            opt_f64_json(r.cdcl_ff),
            opt_f64_json(r.cdcl_rref),
            r.cdcl_ms,
            r.all_certs_ok,
            r.all_exh_ok,
            if i + 1 < rep.frontier_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp2a_phase_transition\": [\n");
    for (i, r) in rep.phase_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"d2_ceil\": {}, \"trials\": {}, \"w18_n100\": {}, \"w18_n_mean\": {}, \"x2c_n100\": {}, \"x2c_n_mean\": {}, \"cdcl_n100\": {}, \"cdcl_n_mean\": {}, \"cdcl_ratio_m\": {}, \"certs_ok\": {}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.d2_ceil,
            r.trials,
            opt_usize_json(r.w18_n100),
            opt_f64_json(r.w18_n_mean),
            opt_usize_json(r.x2c_n100),
            opt_f64_json(r.x2c_n_mean),
            opt_usize_json(r.cdcl_n100),
            opt_f64_json(r.cdcl_n_mean),
            opt_f64_json(r.cdcl_ratio_m),
            r.all_certs_ok,
            if i + 1 < rep.phase_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp2b_tree_scaling\": [\n");
    for (i, r) in rep.tree_scale_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"stretch\": {}, \"m\": {}, \"n_out\": {}, \"trials\": {}, \"budget\": {}, \"cdcl_ok\": {:.4}, \"nodes_mean\": {}, \"nodes_median\": {}, \"leaves_mean\": {}, \"depth_mean\": {}, \"bj_mean\": {}, \"x2_mean\": {}, \"ff_mean\": {}, \"rref_mean\": {}, \"ms_mean\": {:.4}, \"certs_ok\": {}}}{}\n",
            json_escape(&r.family),
            json_escape(&r.stretch),
            r.m,
            r.n_out,
            r.trials,
            r.budget,
            r.cdcl_ok,
            opt_f64_json(r.nodes_mean),
            opt_f64_json(r.nodes_median),
            opt_f64_json(r.leaves_mean),
            opt_f64_json(r.depth_mean),
            opt_f64_json(r.bj_mean),
            opt_f64_json(r.x2_mean),
            opt_f64_json(r.ff_mean),
            opt_f64_json(r.rref_mean),
            r.ms_mean,
            r.all_certs_ok,
            if i + 1 < rep.tree_scale_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp2b_tree_fits\": [\n");
    for (i, r) in rep.tree_scale_fits.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"stretch\": {}, \"power_gamma\": {}, \"power_r2\": {}, \"exp2_alpha\": {}, \"exp2_r2\": {}}}{}\n",
            json_escape(&r.family),
            json_escape(&r.stretch),
            opt_f64_json(r.power_gamma),
            opt_f64_json(r.power_r2),
            opt_f64_json(r.exp2_alpha),
            opt_f64_json(r.exp2_r2),
            if i + 1 < rep.tree_scale_fits.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp3_polybend\": [\n");
    for (i, r) in rep.polybend_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"n_out\": {}, \"stretch\": {}, \"trials\": {}, \"greedy_k\": {:.2}, \"true_tie_rate\": {:.4}, \"rand_avoid\": {:.4}, \"rand_acc\": {:.4}, \"raw_bp_avoid\": {:.4}, \"raw_bp_acc\": {:.4}, \"raw_bp_tie\": {:.4}, \"pb025_avoid\": {:.4}, \"pb025_k\": {}, \"pb025_acc\": {:.4}, \"pb025_tie\": {:.4}, \"pb050_avoid\": {:.4}, \"pb050_k\": {}, \"pb050_acc\": {:.4}, \"pb050_tie\": {:.4}, \"pb075_avoid\": {:.4}, \"pb075_k\": {}, \"pb075_acc\": {:.4}, \"pb075_tie\": {:.4}, \"pb100_avoid\": {:.4}, \"pb100_k\": {}, \"pb100_acc\": {:.4}, \"pb100_tie\": {:.4}, \"pb2d_avoid\": {:.4}, \"pb2d_k\": {}, \"pb2d_acc\": {:.4}, \"pb2d_tie\": {:.4}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.n_out,
            json_escape(&r.stretch),
            r.trials,
            r.greedy_k,
            r.true_tie_rate,
            r.rand_avoid,
            r.rand_acc,
            r.raw_bp_avoid,
            r.raw_bp_acc,
            r.raw_bp_tie,
            r.pb025_avoid,
            opt_f64_json(r.pb025_k),
            r.pb025_acc,
            r.pb025_tie,
            r.pb050_avoid,
            opt_f64_json(r.pb050_k),
            r.pb050_acc,
            r.pb050_tie,
            r.pb075_avoid,
            opt_f64_json(r.pb075_k),
            r.pb075_acc,
            r.pb075_tie,
            r.pb100_avoid,
            opt_f64_json(r.pb100_k),
            r.pb100_acc,
            r.pb100_tie,
            r.pb2d_avoid,
            opt_f64_json(r.pb2d_k),
            r.pb2d_acc,
            r.pb2d_tie,
            if i + 1 < rep.polybend_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp4_ablation\": [\n");
    for (i, r) in rep.ablation_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"m\": {}, \"n_out\": {}, \"stretch\": {}, \"trials\": {}, \"w18_ok\": {:.4}, \"w18_leaves\": {}, \"x2c_ok\": {:.4}, \"x2c_nodes\": {}, \"fr_ok\": {:.4}, \"fr_nodes\": {}, \"cdcl_ok\": {:.4}, \"cdcl_nodes\": {}, \"cdcl_bj\": {}, \"certs_ok\": {}}}{}\n",
            r.m,
            r.n_out,
            json_escape(&r.stretch),
            r.trials,
            r.w18_ok,
            opt_f64_json(r.w18_leaves),
            r.x2c_ok,
            opt_f64_json(r.x2c_nodes),
            r.fr_ok,
            opt_f64_json(r.fr_nodes),
            r.cdcl_ok,
            opt_f64_json(r.cdcl_nodes),
            opt_f64_json(r.cdcl_bj),
            r.all_certs_ok,
            if i + 1 < rep.ablation_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    let mut file = fs::File::create(path).expect("create g4_eraser json");
    file.write_all(out.as_bytes()).expect("write g4_eraser json");
}

// ---------------------------------------------------------------------------
// Console Report Printer
// ---------------------------------------------------------------------------

fn fmt_opt_f(v: Option<f64>, w: usize) -> String {
    match v {
        Some(x) => format!("{x:>w$.1}"),
        None => format!("{:>w$}", "—"),
    }
}

fn fmt_opt_u(v: Option<usize>, w: usize) -> String {
    match v {
        Some(x) => format!("{x:>w$}"),
        None => format!("{:>w$}", "—"),
    }
}

pub fn print_g4_eraser_report(rep: &G4EraserReport) {
    println!("=======================================================================================================================");
    println!(
        "RhoFloor G4-Eraser (Sketch 09) — {} threads, B_nodes={}, {:.2}s wall-clock | Certs: {} | Exhaustive(m<=16): {}",
        rep.threads,
        rep.node_budget,
        rep.elapsed_secs,
        if rep.all_certs_verified { "100% OK" } else { "FAIL" },
        if rep.all_exhaustive_verified { "100% OK" } else { "FAIL" }
    );
    println!("=======================================================================================================================");

    println!("\n--- EXPERIMENT 1: Goldreich-4/Hub/5 Frontier Matrix (W18_SBa vs 2XOR-Collapse vs Cycle-Beam vs Bounded-CDCL) ---");
    println!(
        "{:>19} {:>3} {:>4} {:>5} | {:>5} {:>5} {:>4} | {:>5} {:>6} {:>4} | {:>5} {:>5} {:>4} {:>4} | {:>5} {:>6} {:>5} {:>4} {:>4} {:>4} {:>6}",
        "family", "m", "N", "str", "W18%", "W18lv", "dep", "X2C%", "X2Cnd", "dep", "Cyc%", "dimC", "2cy", "d0F%", "CDCL%", "CDnd", "CDlv", "dep", "bj", "ff", "CD_ms"
    );
    for r in &rep.frontier_rows {
        println!(
            "{:>19} {:>3} {:>4} {:>5} | {:>4.0}% {} {} | {:>4.0}% {} {} | {:>4.0}% {:>5.1} {:>4.1} {:>3.0}% | {:>4.0}% {} {} {} {} {} {:>6.2}",
            r.family,
            r.m,
            r.n_out,
            r.stretch,
            r.w18_ok * 100.0,
            fmt_opt_f(r.w18_leaves, 5),
            fmt_opt_f(r.w18_depth, 4),
            r.x2c_ok * 100.0,
            fmt_opt_f(r.x2c_nodes, 6),
            fmt_opt_f(r.x2c_depth, 4),
            r.cyc_ok * 100.0,
            r.cyc_dim_mean,
            r.cyc_2cyc_mean,
            r.cyc_d0_fac_rate * 100.0,
            r.cdcl_ok * 100.0,
            fmt_opt_f(r.cdcl_nodes, 6),
            fmt_opt_f(r.cdcl_leaves, 5),
            fmt_opt_f(r.cdcl_depth, 4),
            fmt_opt_f(r.cdcl_bj, 4),
            fmt_opt_f(r.cdcl_ff, 4),
            r.cdcl_ms
        );
    }

    println!("\n--- EXPERIMENT 2A: Exact Phase-Transition Stretch N*(m) (B_nodes = {}) ---", rep.node_budget);
    println!(
        "{:>19} {:>3} {:>5} | {:>6} {:>6} | {:>6} {:>6} | {:>6} {:>6} {:>6}",
        "family", "m", "D2+1", "W18_100", "W18_m", "X2C_100", "X2C_m", "CD_100", "CD_m", "CD/m"
    );
    for r in &rep.phase_rows {
        println!(
            "{:>19} {:>3} {:>5} | {} {} | {} {} | {} {} {}",
            r.family,
            r.m,
            r.d2_ceil,
            fmt_opt_u(r.w18_n100, 6),
            fmt_opt_f(r.w18_n_mean, 6),
            fmt_opt_u(r.x2c_n100, 6),
            fmt_opt_f(r.x2c_n_mean, 6),
            fmt_opt_u(r.cdcl_n100, 6),
            fmt_opt_f(r.cdcl_n_mean, 6),
            fmt_opt_f(r.cdcl_ratio_m, 6),
        );
    }

    println!("\n--- EXPERIMENT 2B: Branch-Tree Size Scaling T(m) & Exponential-Knee Probe ---");
    println!(
        "{:>19} {:>5} {:>3} {:>4} | {:>5} {:>7} {:>7} {:>6} {:>5} | {:>5} {:>5} {:>5} {:>5} {:>6}",
        "family", "str", "m", "N", "OK%", "nd_mn", "nd_med", "leaves", "dep", "bj", "x2m", "ff", "rref", "ms"
    );
    for r in &rep.tree_scale_rows {
        println!(
            "{:>19} {:>5} {:>3} {:>4} | {:>4.0}% {} {} {} {} | {} {} {} {} {:>6.2}",
            r.family,
            r.stretch,
            r.m,
            r.n_out,
            r.cdcl_ok * 100.0,
            fmt_opt_f(r.nodes_mean, 7),
            fmt_opt_f(r.nodes_median, 7),
            fmt_opt_f(r.leaves_mean, 6),
            fmt_opt_f(r.depth_mean, 5),
            fmt_opt_f(r.bj_mean, 5),
            fmt_opt_f(r.x2_mean, 5),
            fmt_opt_f(r.ff_mean, 5),
            fmt_opt_f(r.rref_mean, 5),
            r.ms_mean
        );
    }
    println!("\n  Tree-Size Fits (over rows with >= 75% solve rate):");
    for f in &rep.tree_scale_fits {
        let g = f
            .power_gamma
            .map(|v| format!("{v:.3}"))
            .unwrap_or_else(|| "—".to_string());
        let gr2 = f
            .power_r2
            .map(|v| format!("{v:.4}"))
            .unwrap_or_else(|| "—".to_string());
        let a = f
            .exp2_alpha
            .map(|v| format!("{v:.4}"))
            .unwrap_or_else(|| "—".to_string());
        let ar2 = f
            .exp2_r2
            .map(|v| format!("{v:.4}"))
            .unwrap_or_else(|| "—".to_string());
        println!(
            "    {:>19} {:>5}:  power T(m)~m^{} (R²={})  |  exp T(m)~2^({}*m) (R²={})",
            f.family, f.stretch, g, gr2, a, ar2
        );
    }

    println!("\n--- EXPERIMENT 3: PolyBend-Proxy (t = 0.25, 0.50, 0.75, 1.00 & 2-Dial) vs RawBP vs RandCoin (m <= 16) ---");
    println!(
        "{:>19} {:>2} {:>4} | {:>4} {:>4} | {:>4} {:>4} | {:>4} {:>4} {:>4} | {:>4} {:>4} {:>4} | {:>4} {:>4} {:>4} | {:>4} {:>4} {:>4} | {:>4} {:>4} {:>4} | {:>4} {:>4} {:>4}",
        "family", "m", "str", "Grdk", "Ttie", "Rnd%", "Racc", "BP%", "Bacc", "Btie", "25%", "acc", "tie", "50%", "acc", "tie", "75%", "acc", "tie", "100%", "acc", "tie", "2d%", "acc", "tie"
    );
    for r in &rep.polybend_rows {
        println!(
            "{:>19} {:>2} {:>4} | {:>4.1} {:>3.0}% | {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}% | {:>3.0}% {:>3.0}% {:>3.0}%",
            r.family,
            r.m,
            r.stretch,
            r.greedy_k,
            r.true_tie_rate * 100.0,
            r.rand_avoid * 100.0,
            r.rand_acc * 100.0,
            r.raw_bp_avoid * 100.0,
            r.raw_bp_acc * 100.0,
            r.raw_bp_tie * 100.0,
            r.pb025_avoid * 100.0,
            r.pb025_acc * 100.0,
            r.pb025_tie * 100.0,
            r.pb050_avoid * 100.0,
            r.pb050_acc * 100.0,
            r.pb050_tie * 100.0,
            r.pb075_avoid * 100.0,
            r.pb075_acc * 100.0,
            r.pb075_tie * 100.0,
            r.pb100_avoid * 100.0,
            r.pb100_acc * 100.0,
            r.pb100_tie * 100.0,
            r.pb2d_avoid * 100.0,
            r.pb2d_acc * 100.0,
            r.pb2d_tie * 100.0
        );
    }

    println!("\n--- EXPERIMENT 4: Mechanism Ablation on Goldreich4_Unif (W18 -> +2XOR -> +Factor/RREF -> +CDCL_Full) ---");
    println!(
        "{:>3} {:>4} {:>5} | {:>5} {:>6} | {:>5} {:>6} | {:>5} {:>6} | {:>5} {:>6} {:>5}",
        "m", "N", "str", "W18%", "W18lv", "X2C%", "X2Cnd", "FR%", "FRnd", "CDCL%", "CDnd", "CDbj"
    );
    for r in &rep.ablation_rows {
        println!(
            "{:>3} {:>4} {:>5} | {:>4.0}% {} | {:>4.0}% {} | {:>4.0}% {} | {:>4.0}% {} {}",
            r.m,
            r.n_out,
            r.stretch,
            r.w18_ok * 100.0,
            fmt_opt_f(r.w18_leaves, 6),
            r.x2c_ok * 100.0,
            fmt_opt_f(r.x2c_nodes, 6),
            r.fr_ok * 100.0,
            fmt_opt_f(r.fr_nodes, 6),
            r.cdcl_ok * 100.0,
            fmt_opt_f(r.cdcl_nodes, 6),
            fmt_opt_f(r.cdcl_bj, 5)
        );
    }
}

// ---------------------------------------------------------------------------
// Comprehensive Unit Tests (Exhaustive 2^m Soundness, DSU Collapse, Dickson Factor, PolyBend)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weighted_dsu_dynamic_2xor_collapse_and_self_annihilation() {
        // Test exact algebraic identities of `WeightedDsu::apply_gate`:
        // 1. `x_0 ^ x_1 = 1` => `x_0 * x_1 = 0` IDENTICALLY (quadratic annihilation!).
        // 2. `x_0 ^ x_1 = 0` => `x_0 * x_1 = x_0` (quadratic -> linear!).
        // 3. `x_0 ^ x_1 = 1` substituted into `x_0 * x_2` => `(x_1 ^ 1) * x_2 = x_1 x_2 ^ x_2`!
        let mut dsu_diff = WeightedDsu::new(4);
        assert_eq!(dsu_diff.add_xor2(0, 1, true, 1), DsuRes::Changed);

        let g_self = QuadGate {
            lin_mask: (1 << 2) | (1 << 3),
            const_bit: false,
            quad_pairs: vec![(0, 1)],
        };
        let r_self = dsu_diff.apply_gate(&g_self);
        assert!(r_self.quad_pairs.is_empty(), "x0 * x1 must vanish when x0 ^ x1 = 1");
        assert_eq!(r_self.lin_mask, (1 << 2) | (1 << 3));
        assert!(!r_self.const_bit);

        let g_cross = QuadGate {
            lin_mask: 1 << 3,
            const_bit: false,
            quad_pairs: vec![(1, 2)],
        };
        // Since root(1) = 0 with parity 1, `x_1 = x_0 ^ 1`, so `x_1 x_2 = x_0 x_2 ^ x_2`!
        let r_cross = dsu_diff.apply_gate(&g_cross);
        assert_eq!(r_cross.quad_pairs, vec![(0, 2)]);
        assert_eq!(r_cross.lin_mask, (1 << 2) | (1 << 3));

        // Exhaustive check over all 2^4 = 16 assignments satisfying `x0 ^ x1 = 1`!
        for x in 0..16u64 {
            if (((x >> 0) ^ (x >> 1)) & 1) == 1 {
                assert_eq!(g_self.eval(x), r_self.eval(x));
                assert_eq!(g_cross.eval(x), r_cross.eval(x));
            }
        }

        // Same-parity `x_0 ^ x_1 = 0` => `x_0 * x_1 = x_0`!
        let mut dsu_eq = WeightedDsu::new(4);
        assert_eq!(dsu_eq.add_xor2(0, 1, false, 1), DsuRes::Changed);
        let r_eq = dsu_eq.apply_gate(&g_self);
        assert!(r_eq.quad_pairs.is_empty());
        assert_eq!(r_eq.lin_mask, (1 << 0) | (1 << 2) | (1 << 3));
        for x in 0..16u64 {
            if (((x >> 0) ^ (x >> 1)) & 1) == 0 {
                assert_eq!(g_self.eval(x), r_eq.eval(x));
            }
        }
    }

    #[test]
    fn test_dickson_rank2_factorizer_exactness() {
        // 1. Single AND: `x_1 * x_3`
        let p1 = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: vec![(1, 3)],
        };
        let f1 = try_factor_rank2(&p1, None).expect("single AND must factor");
        let rec1 = poly_product_xor_one(f1.l1_mask, f1.l1_const, f1.l2_mask, f1.l2_const);
        for x in 0..16u64 {
            assert_eq!(p1.eval(x) ^ f1.c0 ^ true, rec1.eval(x));
        }

        // 2. 2-hop star: `x_0 * (x_1 ^ x_2) = x_0 x_1 ^ x_0 x_2`
        let p2 = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: vec![(0, 1), (0, 2)],
        };
        let f2 = try_factor_rank2(&p2, None).expect("star must factor");
        let rec2 = poly_product_xor_one(f2.l1_mask, f2.l1_const, f2.l2_mask, f2.l2_const);
        for x in 0..8u64 {
            assert_eq!(p2.eval(x) ^ f2.c0 ^ true, rec2.eval(x));
        }

        // 3. K_{2,2}: `(x_0 ^ x_1) * (x_2 ^ x_3)`
        let p3 = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: vec![(0, 2), (0, 3), (1, 2), (1, 3)],
        };
        let f3 = try_factor_rank2(&p3, None).expect("K_{2,2} must factor");
        let rec3 = poly_product_xor_one(f3.l1_mask, f3.l1_const, f3.l2_mask, f3.l2_const);
        for x in 0..16u64 {
            assert_eq!(p3.eval(x) ^ f3.c0 ^ true, rec3.eval(x));
        }

        // 4. Maj_3 = `x_0 x_1 ^ x_0 x_2 ^ x_1 x_2` (no linear terms!) does NOT factor over GF(2)!
        let maj3 = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: vec![(0, 1), (0, 2), (1, 2)],
        };
        assert!(
            try_factor_rank2(&maj3, None).is_none(),
            "Maj_3 without linear term must NOT factor as L1*L2!"
        );

        // 5. Rank-4 `x_0 x_1 ^ x_2 x_3` MUST NOT factor!
        let r4 = QuadGate {
            lin_mask: 0,
            const_bit: false,
            quad_pairs: vec![(0, 1), (2, 3)],
        };
        assert!(
            try_factor_rank2(&r4, None).is_none(),
            "rank-4 quadratic form must NOT factor!"
        );
    }

    #[test]
    fn test_all_certified_g4_solvers_exhaustive_2m_and_tamper_rejection() {
        // Exhaustively verify `2XOR-Collapse`, `Cycle-Beam`, and `Bounded-CDCL-Avoid` against
        // BOTH `verify_g4_tree` AND brute-force `2^m` enumeration across all 3 families at m = 12!
        let opt_x2c = G4CollapseOpts::strategy_1_2xor_collapse(512);
        let opt_cdcl = G4CollapseOpts::strategy_4_bounded_cdcl(512);

        for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich4_DenseLin"] {
            for (n_out, tr) in [(13usize, 0u64), (18usize, 1u64), (24usize, 2u64)] {
                let pr = gen_g4_printer(fam, 12, n_out, 0x7E57_0000 ^ hash_tag(fam) ^ tr);

                if let Some(w) = solve_g4_collapse(&pr, &opt_x2c) {
                    assert!(verify_g4_tree(&pr, &w), "2XOR-Collapse tree failed verify on {fam} N={n_out}");
                    assert!(
                        verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)),
                        "2XOR-Collapse failed exhaustive 2^12 check on {fam} N={n_out}!"
                    );
                }

                let (cyc_opt, diag) = solve_cycle_beam(&pr, 4, 64);
                assert!(diag.dim_cycle_space >= 1, "cycle space must be >= 1 for N > m");
                if let Some(w) = cyc_opt {
                    assert!(verify_g4_tree(&pr, &w), "Cycle-Beam tree failed verify on {fam} N={n_out}");
                    assert!(
                        verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)),
                        "Cycle-Beam failed exhaustive 2^12 check on {fam} N={n_out}!"
                    );
                }

                if let Some(w) = solve_g4_collapse(&pr, &opt_cdcl) {
                    assert!(verify_g4_tree(&pr, &w), "Bounded-CDCL tree failed verify on {fam} N={n_out}");
                    assert!(
                        verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)),
                        "Bounded-CDCL failed exhaustive 2^12 check on {fam} N={n_out}!"
                    );

                    // Tamper test: flipping a committed bit MUST be rejected by `verify_g4_tree`!
                    if w.tree_leaves == 1 {
                        let mut bad = w.clone();
                        let p0 = bad.y_star.iter().position(|o| o.is_some()).unwrap();
                        bad.y_star[p0] = Some(!bad.y_star[p0].unwrap());
                        assert!(
                            !verify_g4_tree(&pr, &bad),
                            "tampered G4 leaf witness must be rejected!"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn test_polybend_breaks_goldreich4_2cycle_exact_marginal() {
        // Construct exact Goldreich-4 2-cycle on m = 6 dials:
        // g0: x0 ^ x1 ^ (x2 & x3) = 0   (24/32 have x0^x1=0, 8/32 have x0^x1=1)
        // g1: x0 ^ x1 ^ (x4 & x5)       => exact Pr[g1 = 1 | g0 = 0] = 6/16 = 0.375!
        let g0 = QuadGate {
            lin_mask: (1 << 0) | (1 << 1),
            const_bit: false,
            quad_pairs: vec![(2, 3)],
        };
        let g1 = QuadGate {
            lin_mask: (1 << 0) | (1 << 1),
            const_bit: false,
            quad_pairs: vec![(4, 5)],
        };

        // Raw unclamped BP is trapped at 0.500 (paramagnetic fixed point!)
        let mut raw_bp = FactorGraphBp::new(6);
        raw_bp.add_gate_factor(&g0.to_local_gate().unwrap(), false);
        assert!(raw_bp.run(40, 0.6, 1e-12));
        let p_raw = raw_bp.predict_gate_prob(&g1.to_local_gate().unwrap());
        assert!((p_raw - 0.5).abs() < 1e-12, "raw BP must stay at 0.5 tie, got {p_raw}");

        // `PolyBend-Proxy` at `t = 1.0` with 1-dial cavity clamping recovers EXACT 0.375!
        let mut pb = BentFactorGraphBp::new(6);
        pb.add_bent_gate(&g0, false, 1.0);
        let p_pb = pb.predict_cavity_clamped(&g1, 1);
        assert!(
            (p_pb - 0.375).abs() < 1e-6,
            "PolyBend(t=1.0) must recover exact 0.375 on 2-cycle, got {p_pb}"
        );

        // And at `t = 0.5`, coupling strengthens to `J(0.5) = 0.75`, giving stronger bias `< 0.375`!
        let mut pb05 = BentFactorGraphBp::new(6);
        pb05.add_bent_gate(&g0, false, 0.5);
        let p_pb05 = pb05.predict_cavity_clamped(&g1, 1);
        assert!(
            p_pb05 < 0.35,
            "PolyBend(t=0.5) must amplify 2-cycle minority signal below 0.35, got {p_pb05}"
        );
    }

    #[test]
    fn test_goldreich4_hub_m64_certified_avoidance() {
        // Verify `Bounded-CDCL-Avoid` refutes hub-heavy `Goldreich4_Hub` at m = 64 (`2^64` dials!),
        // tight stretch `N = 65` (`m + 1`), within `B_nodes <= 512`, with 100% independent verification!
        let pr64 = gen_g4_printer("Goldreich4_Hub", 64, 65, 0x644B_CAFE);
        let opt = G4CollapseOpts::strategy_4_bounded_cdcl(512);
        let w = solve_g4_collapse(&pr64, &opt)
            .expect("Bounded-CDCL-Avoid should refute Goldreich4_Hub at m=64, N=65");
        assert!(verify_g4_tree(&pr64, &w));
        assert!(w.stats.nodes_visited <= 512);
    }

    #[test]
    fn test_goldreich4_unif_m64_n65_and_goldreich5_rref_mining() {
        // 1. Uniform 1-resilient `Goldreich4_Unif` at m = 64 (`2^64` dials!), minimal stretch N = 65 (`m + 1`)!
        let pr_u64 = gen_g4_printer("Goldreich4_Unif", 64, 65, 0x6400_1234);
        let opt = G4CollapseOpts::strategy_4_bounded_cdcl(512);
        let wu = solve_g4_collapse(&pr_u64, &opt)
            .expect("Bounded-CDCL-Avoid must refute Goldreich4_Unif at m=64, N=65 within B=512!");
        assert!(verify_g4_tree(&pr_u64, &wu));
        assert!(wu.stats.nodes_visited <= 512);

        // 2. 2-resilient `Goldreich4_DenseLin` (`Goldreich5`) at m = 48, N = 49 (`m + 1`),
        //    verifying RREF mining + dynamic 2-XOR collapse + 100% independent verification!
        let pr_g5 = gen_g4_printer("Goldreich4_DenseLin", 48, 49, 0x6548_ABCD);
        let w5 = solve_g4_collapse(&pr_g5, &opt)
            .expect("Bounded-CDCL-Avoid must refute Goldreich5 at m=48, N=49 within B=512!");
        assert!(verify_g4_tree(&pr_g5, &w5));
        assert!(w5.stats.rref_mined > 0, "Goldreich5 must engage dynamic RREF mining!");
        assert!(w5.stats.nodes_visited <= 512);
    }
}
