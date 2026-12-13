use crate::secp::{
    BETA, CurvePoint, P, U256, WitnessStep, batch_inv_mod_p, ec_add_with_inv, ec_dbl,
    ec_glv, ec_neg, prune_witness_tree, verify_witness_tree,
};
use std::collections::HashSet;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

pub struct EcSetCoverConfig {
    pub pool_size: usize,
    pub threads: usize,
    pub out_dir: Option<String>,
    pub run_5var: bool,
}

impl Default for EcSetCoverConfig {
    fn default() -> Self {
        Self {
            pool_size: 4096,
            threads: std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1),
            out_dir: None,
            run_5var: true,
        }
    }
}

pub struct CandidatePool {
    pub tree_points: Vec<CurvePoint>,
    pub tree_steps: Vec<WitnessStep>,
    /// Indices into `tree_points` whose scalars `k` strictly satisfy `2^256 - n <= k < n`.
    pub eligible_tree_idx: Vec<usize>,
    /// Point-major 256-bit keys for eligible candidates (`len == eligible_tree_idx.len()`).
    pub k_pts: Vec<[u64; 4]>,
    /// Point-major 512-bit coordinates `[x0..x3, y0..y3]` for eligible candidates.
    pub x_pts: Vec<[u64; 8]>,
}

/// Builds a rich shallow addition/doubling/GLV/negation tree rooted at `G` with `>= target_eligible`
/// distinct witness points in the unique recovery range `[2^256 - n, n)`.
pub fn build_candidate_pool(target_eligible: usize) -> CandidatePool {
    let mut pts: Vec<CurvePoint> = Vec::with_capacity(target_eligible + 256);
    let mut steps: Vec<WitnessStep> = Vec::with_capacity(target_eligible + 256);
    let mut seen_x: HashSet<U256> = HashSet::with_capacity(target_eligible * 2);
    let mut seen_k: HashSet<U256> = HashSet::with_capacity(target_eligible * 2);

    let push_pt = |pt: CurvePoint,
                   st: WitnessStep,
                   pts: &mut Vec<CurvePoint>,
                   steps: &mut Vec<WitnessStep>,
                   seen_x: &mut HashSet<U256>,
                   seen_k: &mut HashSet<U256>|
     -> Option<usize> {
        if pt.k.is_zero() || pt.y.is_zero() || !seen_k.insert(pt.k) {
            return None;
        }
        seen_x.insert(pt.x);
        let idx = pts.len();
        pts.push(pt);
        steps.push(st);
        Some(idx)
    };

    // Spine: G, lam*G, lam^2*G, plus 18-step doubling chains of G and lam*G, plus Glv/Neg!
    // Every `2^t * lam mod n` wraps modulo `n` starting at t=2, producing completely independent
    // 256-bit pseudorandom scalars with tiny depth <= 21 and tiny shared ancestor base (~76 nodes)!
    push_pt(CurvePoint::G, WitnessStep::Gen, &mut pts, &mut steps, &mut seen_x, &mut seen_k);
    let lam_g = ec_glv(pts[0]);
    let lam_idx = push_pt(
        lam_g,
        WitnessStep::Glv { parent: 0, x: lam_g.x, y: lam_g.y },
        &mut pts,
        &mut steps,
        &mut seen_x,
        &mut seen_k,
    )
    .unwrap();
    let lam2_g = ec_glv(pts[lam_idx]);
    push_pt(
        lam2_g,
        WitnessStep::Glv { parent: lam_idx, x: lam2_g.x, y: lam2_g.y },
        &mut pts,
        &mut steps,
        &mut seen_x,
        &mut seen_k,
    );

    // 20-step doubling chain of lam*G (indices recorded)
    let mut lam_chain = vec![lam_idx];
    let mut cur = lam_idx;
    for _ in 0..20 {
        let (dbl_pt, slope) = ec_dbl(pts[cur]).unwrap();
        let next = push_pt(
            dbl_pt,
            WitnessStep::Dbl { parent: cur, slope, x: dbl_pt.x, y: dbl_pt.y },
            &mut pts,
            &mut steps,
            &mut seen_x,
            &mut seen_k,
        )
        .unwrap();
        lam_chain.push(next);
        cur = next;
    }
    // GLV and Neg of the lam*G doubling chain (+40 base nodes, depth <= 22)
    for &idx in &lam_chain[1..] {
        let g1 = ec_glv(pts[idx]);
        push_pt(g1, WitnessStep::Glv { parent: idx, x: g1.x, y: g1.y }, &mut pts, &mut steps, &mut seen_x, &mut seen_k);
        let ng = ec_neg(pts[idx]);
        push_pt(ng, WitnessStep::Neg { parent: idx }, &mut pts, &mut steps, &mut seen_x, &mut seen_k);
    }
    // 18-step doubling chain of G + Neg (+36 base nodes, gives small-offset + dense mixes)
    let mut g_cur = 0usize;
    for _ in 0..18 {
        let (dbl_pt, slope) = ec_dbl(pts[g_cur]).unwrap();
        let next = push_pt(
            dbl_pt,
            WitnessStep::Dbl { parent: g_cur, slope, x: dbl_pt.x, y: dbl_pt.y },
            &mut pts,
            &mut steps,
            &mut seen_x,
            &mut seen_k,
        )
        .unwrap();
        g_cur = next;
    }

    let base_len = pts.len();
    let mut eligible_count = pts.iter().filter(|p| p.k.in_unique_range()).count();

    // Tier 2: batch pairwise sums of base_len nodes (~C(81,2) = 3,240 distinct sums!), pre-filtering `seen_k`!
    let mut planned_k: HashSet<U256> = seen_k.clone();
    let mut pairs_t2 = Vec::new();
    'outer: for i in 0..base_len {
        for j in (i + 1)..base_len {
            if pts[i].x == pts[j].x {
                continue;
            }
            let k_sum = pts[i].k.add_mod_n(pts[j].k);
            if k_sum.is_zero() || !planned_k.insert(k_sum) {
                continue;
            }
            pairs_t2.push((i, j));
            if k_sum.in_unique_range() {
                eligible_count += 1;
                if eligible_count >= target_eligible {
                    break 'outer;
                }
            }
        }
    }
    let dxs_t2: Vec<U256> = pairs_t2.iter().map(|&(i, j)| pts[j].x.sub_mod_p(pts[i].x)).collect();
    let invs_t2 = batch_inv_mod_p(&dxs_t2);
    for (&(i, j), &inv) in pairs_t2.iter().zip(invs_t2.iter()) {
        let (pt, slope) = ec_add_with_inv(pts[i], pts[j], inv);
        push_pt(
            pt,
            WitnessStep::Add { left: i, right: j, slope, x: pt.x, y: pt.y },
            &mut pts,
            &mut steps,
            &mut seen_x,
            &mut seen_k,
        );
    }

    // Apply GLV and Neg to Tier 2 points (each gives 2x more unique-range points at +1 step, zero inversions!)
    let cur_len = pts.len();
    let mut cur_elig = pts.iter().filter(|p| p.k.in_unique_range()).count();
    for i in base_len..cur_len {
        if cur_elig >= target_eligible {
            break;
        }
        let g1 = ec_glv(pts[i]);
        if push_pt(g1, WitnessStep::Glv { parent: i, x: g1.x, y: g1.y }, &mut pts, &mut steps, &mut seen_x, &mut seen_k).is_some()
            && g1.k.in_unique_range()
        {
            cur_elig += 1;
        }
        if cur_elig >= target_eligible {
            break;
        }
        let ng = ec_neg(pts[i]);
        if push_pt(ng, WitnessStep::Neg { parent: i }, &mut pts, &mut steps, &mut seen_x, &mut seen_k).is_some()
            && ng.k.in_unique_range()
        {
            cur_elig += 1;
        }
    }

    // Fallback Tier 3 sums if target_eligible > ~9,500
    if cur_elig < target_eligible {
        let mut pairs_t3 = Vec::new();
        let mut planned3 = seen_k.clone();
        let limit = pts.len();
        'outer3: for i in 0..base_len {
            for j in base_len..limit {
                if pts[i].x == pts[j].x {
                    continue;
                }
                let k_sum = pts[i].k.add_mod_n(pts[j].k);
                if k_sum.is_zero() || !planned3.insert(k_sum) {
                    continue;
                }
                pairs_t3.push((i, j));
                if k_sum.in_unique_range() {
                    cur_elig += 1;
                    if cur_elig >= target_eligible {
                        break 'outer3;
                    }
                }
            }
        }
        let dxs_t3: Vec<U256> = pairs_t3.iter().map(|&(i, j)| pts[j].x.sub_mod_p(pts[i].x)).collect();
        let invs_t3 = batch_inv_mod_p(&dxs_t3);
        for (&(i, j), &inv) in pairs_t3.iter().zip(invs_t3.iter()) {
            let (pt, slope) = ec_add_with_inv(pts[i], pts[j], inv);
            push_pt(
                pt,
                WitnessStep::Add { left: i, right: j, slope, x: pt.x, y: pt.y },
                &mut pts,
                &mut steps,
                &mut seen_x,
                &mut seen_k,
            );
        }
    }

    assert!(
        pts.iter().filter(|p| p.k.in_unique_range()).count() >= target_eligible,
        "pool generation produced fewer than target_eligible points"
    );

    // Filter eligible candidates strictly inside [2^256 - n, n) and keep up to `target_eligible`
    let mut eligible_tree_idx = Vec::with_capacity(target_eligible);
    let mut k_pts = Vec::with_capacity(target_eligible);
    let mut x_pts = Vec::with_capacity(target_eligible);
    for (idx, pt) in pts.iter().enumerate() {
        if pt.k.in_unique_range() {
            eligible_tree_idx.push(idx);
            k_pts.push(pt.k.0);
            x_pts.push(pt.coords_u64x8());
            if eligible_tree_idx.len() == target_eligible {
                break;
            }
        }
    }

    CandidatePool {
        tree_points: pts,
        tree_steps: steps,
        eligible_tree_idx,
        k_pts,
        x_pts,
    }
}

/// Bit-sliced view of an active witness subset `W` (indices into `CandidatePool::eligible_tree_idx`).
struct SubsetView {
    w_len: usize,
    w_words: usize,
    last_mask: u64,
    k_pts: Vec<[u64; 4]>,
    x_pts: Vec<[u64; 8]>,
    /// `k_slice[j * w_words + w]`
    k_slice: Vec<u64>,
    /// `x_slice[a * w_words + w]`
    x_slice: Vec<u64>,
}

impl SubsetView {
    fn from_subset(pool: &CandidatePool, subset: &[usize]) -> Self {
        let w_len = subset.len();
        let w_words = (w_len + 63) / 64;
        let rem = w_len & 63;
        let last_mask = if rem == 0 { !0u64 } else { (1u64 << rem) - 1 };
        let mut k_pts = Vec::with_capacity(w_len);
        let mut x_pts = Vec::with_capacity(w_len);
        let mut k_slice = vec![0u64; 256 * w_words];
        let mut x_slice = vec![0u64; 512 * w_words];

        for (pos, &cand_idx) in subset.iter().enumerate() {
            let kp = pool.k_pts[cand_idx];
            let xp = pool.x_pts[cand_idx];
            k_pts.push(kp);
            x_pts.push(xp);
            let word = pos >> 6;
            let bit = 1u64 << (pos & 63);
            for j in 0..256 {
                if ((kp[j >> 6] >> (j & 63)) & 1) != 0 {
                    k_slice[j * w_words + word] |= bit;
                }
            }
            for a in 0..512 {
                if ((xp[a >> 6] >> (a & 63)) & 1) != 0 {
                    x_slice[a * w_words + word] |= bit;
                }
            }
        }

        Self {
            w_len,
            w_words,
            last_mask,
            k_pts,
            x_pts,
            k_slice,
            x_slice,
        }
    }

    #[inline]
    fn x_word(&self, a: usize, w: usize) -> u64 {
        self.x_slice[a * self.w_words + w]
    }

    #[inline]
    fn k_word(&self, j: usize, w: usize) -> u64 {
        self.k_slice[j * self.w_words + w]
    }
}

/// Fast SWAR 32x32 bit-matrix transpose (`out[c]` bit `r` == `in[r]` bit `c`).
#[inline]
fn transpose_32x32(a: &mut [u32; 32]) {
    let mut m: u32 = 0x0000_FFFF;
    let mut j: usize = 16;
    while j != 0 {
        let mut k = 0;
        while k < 32 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k + j] ^= t;
            a[k] ^= t << j;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Transpose 32 points' `[u64; 4]` keys into `[u32; 256]` (bit `r` of `out[j]` == `k_pts[pts[r]][j]`).
#[inline]
fn transpose_k32(k_pts: &[[u64; 4]], pts: &[u16], out: &mut [u32; 256]) {
    let cnt = pts.len().min(32);
    for blk in 0..8 {
        let limb = blk >> 1;
        let shift = (blk & 1) * 32;
        let mut mat = [0u32; 32];
        for r in 0..cnt {
            mat[r] = (k_pts[pts[r] as usize][limb] >> shift) as u32;
        }
        transpose_32x32(&mut mat);
        out[blk * 32..(blk + 1) * 32].copy_from_slice(&mat);
    }
}

/// Transpose 32 points' `[u64; 8]` coords starting at 32-bit block `start_blk..16` into `out[start_blk*32..512]`.
#[inline]
fn transpose_x32_from(x_pts: &[[u64; 8]], pts: &[u16], start_blk: usize, out: &mut [u32; 512]) {
    let cnt = pts.len().min(32);
    for blk in start_blk..16 {
        let limb = blk >> 1;
        let shift = (blk & 1) * 32;
        let mut mat = [0u32; 32];
        for r in 0..cnt {
            mat[r] = (x_pts[pts[r] as usize][limb] >> shift) as u32;
        }
        transpose_32x32(&mut mat);
        out[blk * 32..(blk + 1) * 32].copy_from_slice(&mat);
    }
}

/// Helper: pre-set bits `0..=hi` (so only bits `> hi` need to saturate in `any1`/`all1`).
#[inline]
fn prefix_mask_u64x8(hi_inclusive: usize) -> [u64; 8] {
    let mut m = [0u64; 8];
    let full = (hi_inclusive + 1) >> 6;
    let rem = (hi_inclusive + 1) & 63;
    for w in 0..full.min(8) {
        m[w] = !0u64;
    }
    if full < 8 && rem > 0 {
        m[full] = (1u64 << rem) - 1;
    }
    m
}

#[inline]
fn prefix_mask_u64x4(hi_inclusive: usize) -> [u64; 4] {
    let mut m = [0u64; 4];
    let full = (hi_inclusive + 1) >> 6;
    let rem = (hi_inclusive + 1) & 63;
    for w in 0..full.min(4) {
        m[w] = !0u64;
    }
    if full < 4 && rem > 0 {
        m[full] = (1u64 << rem) - 1;
    }
    m
}

// ============================================================================
// Generic Parallel Greedy Set-Cover Engine on Residual Uncovered Constraints
// ============================================================================

/// Runs exact parallel greedy set-cover on `uncovered` items using a `covers(cand_idx, item)` predicate.
fn greedy_cover_residual<T: Sync + Copy, F: Fn(usize, T) -> bool + Sync>(
    n_cands: usize,
    subset: &mut Vec<usize>,
    mut uncovered: Vec<T>,
    threads: usize,
    covers: F,
) {
    let mut chosen = vec![false; n_cands];
    for &idx in subset.iter() {
        chosen[idx] = true;
    }
    let covers_ref = &covers;

    while !uncovered.is_empty() {
        let unc_slice = uncovered.as_slice();
        let chosen_ref = &chosen;
        let n_threads = threads.max(1).min(n_cands);
        let chunk = (n_cands + n_threads - 1) / n_threads;
        let mut best_per_thread = vec![(0usize, usize::MAX); n_threads];

        std::thread::scope(|sc| {
            for (tid, slot) in best_per_thread.iter_mut().enumerate() {
                let start = tid * chunk;
                let end = (start + chunk).min(n_cands);
                if start >= end {
                    continue;
                }
                sc.spawn(move || {
                    let mut best_cnt = 0usize;
                    let mut best_c = usize::MAX;
                    for c in start..end {
                        if chosen_ref[c] {
                            continue;
                        }
                        let mut cnt = 0usize;
                        for &item in unc_slice {
                            if covers_ref(c, item) {
                                cnt += 1;
                            }
                        }
                        if cnt > best_cnt {
                            best_cnt = cnt;
                            best_c = c;
                        }
                    }
                    *slot = (best_cnt, best_c);
                });
            }
        });

        let (best_cnt, best_c) = best_per_thread
            .into_iter()
            .max_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)))
            .unwrap_or((0, usize::MAX));

        if best_cnt == 0 || best_c == usize::MAX {
            break;
        }
        chosen[best_c] = true;
        subset.push(best_c);
        uncovered.retain(|&item| !covers(best_c, item));
    }
}

// ============================================================================
// Target 1a: Push #7 all16 on (k_j, x_a, x_b, x_c) — 91.09B constraints
// ============================================================================

#[derive(Copy, Clone, Debug)]
struct Uncov1a {
    j: u16,
    a: u16,
    b: u16,
    c: u16,
    pat: u8, // bit0=sj, bit1=sa, bit2=sb, bit3=sc
}

#[inline]
fn covers_1a(pool: &CandidatePool, cand: usize, u: Uncov1a) -> bool {
    let kp = &pool.k_pts[cand];
    let xp = &pool.x_pts[cand];
    let kj = ((kp[(u.j >> 6) as usize] >> (u.j & 63)) & 1) as u8;
    if kj != (u.pat & 1) {
        return false;
    }
    let xa = ((xp[(u.a >> 6) as usize] >> (u.a & 63)) & 1) as u8;
    if xa != ((u.pat >> 1) & 1) {
        return false;
    }
    let xb = ((xp[(u.b >> 6) as usize] >> (u.b & 63)) & 1) as u8;
    if xb != ((u.pat >> 2) & 1) {
        return false;
    }
    let xc = ((xp[(u.c >> 6) as usize] >> (u.c & 63)) & 1) as u8;
    xc == ((u.pat >> 3) & 1)
}

/// Exact parallel scan of ALL 256 * C(512, 3) * 16 = 91,089,797,120 constraints for Target 1a!
fn scan_1a_exact(view: &SubsetView, threads: usize) -> Vec<Uncov1a> {
    let next_task = AtomicUsize::new(0);
    let mut results: Vec<Vec<Uncov1a>> = (0..threads).map(|_| Vec::new()).collect();
    let w_words = view.w_words;
    let last_mask = view.last_mask;

    std::thread::scope(|sc| {
        for out in results.iter_mut() {
            let next_ref = &next_task;
            sc.spawn(move || {
                let mut local_x_pts: Vec<[u64; 8]> = Vec::with_capacity(view.w_len);
                let mut local_x_slice: Vec<u64> = Vec::new();
                while let task = next_ref.fetch_add(1, Ordering::Relaxed)
                    && task < 512
                {
                    let j = task >> 1;
                    let sj = (task & 1) as u8;
                    // Build compact sub-slice S_{j, sj}
                    local_x_pts.clear();
                    for w in 0..w_words {
                        let mut mask = view.k_word(j, w);
                        if sj == 0 {
                            mask = !mask;
                        }
                        if w + 1 == w_words {
                            mask &= last_mask;
                        }
                        while mask != 0 {
                            let bit = mask.trailing_zeros() as usize;
                            local_x_pts.push(view.x_pts[(w << 6) + bit]);
                            mask &= mask - 1;
                        }
                    }
                    let m_len = local_x_pts.len();
                    let m_words = (m_len + 63) / 64;
                    let m_rem = m_len & 63;
                    let m_last = if m_rem == 0 { !0u64 } else { (1u64 << m_rem) - 1 };
                    local_x_slice.clear();
                    local_x_slice.resize(512 * m_words, 0u64);
                    for (pos, xp) in local_x_pts.iter().enumerate() {
                        let w = pos >> 6;
                        let b = 1u64 << (pos & 63);
                        for a in 0..512 {
                            if ((xp[a >> 6] >> (a & 63)) & 1) != 0 {
                                local_x_slice[a * m_words + w] |= b;
                            }
                        }
                    }

                    for a in 0..510usize {
                        let xa_base = a * m_words;
                        for b in (a + 1)..511usize {
                            let xb_base = b * m_words;
                            let pref = prefix_mask_u64x8(b);
                            let w0 = (b + 1) >> 6;

                            for pat_ab in 0..4u8 {
                                let sa = pat_ab & 1;
                                let sb = (pat_ab >> 1) & 1;
                                let mut any1 = pref;
                                let mut all1 = [
                                    !pref[0], !pref[1], !pref[2], !pref[3],
                                    !pref[4], !pref[5], !pref[6], !pref[7],
                                ];
                                let mut done = false;
                                'word_loop: for w in 0..m_words {
                                    let wa = if sa == 1 {
                                        local_x_slice[xa_base + w]
                                    } else {
                                        !local_x_slice[xa_base + w]
                                    };
                                    let wb = if sb == 1 {
                                        local_x_slice[xb_base + w]
                                    } else {
                                        !local_x_slice[xb_base + w]
                                    };
                                    let mut m = wa & wb;
                                    if w + 1 == m_words {
                                        m &= m_last;
                                    }
                                    while m != 0 {
                                        let bit = m.trailing_zeros() as usize;
                                        let xp = &local_x_pts[(w << 6) + bit];
                                        let mut acc_any = !0u64;
                                        let mut acc_all = 0u64;
                                        for k in w0..8 {
                                            any1[k] |= xp[k];
                                            all1[k] &= xp[k];
                                            acc_any &= any1[k];
                                            acc_all |= all1[k];
                                        }
                                        if acc_any == !0u64 && acc_all == 0 {
                                            done = true;
                                            break 'word_loop;
                                        }
                                        m &= m - 1;
                                    }
                                }
                                if !done {
                                    for k in w0..8 {
                                        let mut miss1 = !any1[k];
                                        while miss1 != 0 {
                                            let bit = miss1.trailing_zeros() as usize;
                                            let c = (k << 6) + bit;
                                            out.push(Uncov1a {
                                                j: j as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                c: c as u16,
                                                pat: sj | (sa << 1) | (sb << 2) | (1 << 3),
                                            });
                                            miss1 &= miss1 - 1;
                                        }
                                        let mut miss0 = all1[k];
                                        while miss0 != 0 {
                                            let bit = miss0.trailing_zeros() as usize;
                                            let c = (k << 6) + bit;
                                            out.push(Uncov1a {
                                                j: j as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                c: c as u16,
                                                pat: sj | (sa << 1) | (sb << 2),
                                            });
                                            miss0 &= miss0 - 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            });
        }
    });

    results.into_iter().flatten().collect()
}

// ============================================================================
// Target 1b: Push #7 all16 on (k_{j1}, k_{j2}, x_a, x_b) — 68.32B tuples
// ============================================================================

#[derive(Copy, Clone, Debug)]
struct Uncov1b {
    j1: u16,
    j2: u16,
    a: u16,
    b: u16,
    pat: u8, // bit0=s1, bit1=s2, bit2=sa, bit3=sb
}

#[inline]
fn covers_1b(pool: &CandidatePool, cand: usize, u: Uncov1b) -> bool {
    let kp = &pool.k_pts[cand];
    let xp = &pool.x_pts[cand];
    if (((kp[(u.j1 >> 6) as usize] >> (u.j1 & 63)) & 1) as u8) != (u.pat & 1) {
        return false;
    }
    if (((kp[(u.j2 >> 6) as usize] >> (u.j2 & 63)) & 1) as u8) != ((u.pat >> 1) & 1) {
        return false;
    }
    if (((xp[(u.a >> 6) as usize] >> (u.a & 63)) & 1) as u8) != ((u.pat >> 2) & 1) {
        return false;
    }
    (((xp[(u.b >> 6) as usize] >> (u.b & 63)) & 1) as u8) == ((u.pat >> 3) & 1)
}

/// Exact parallel scan of ALL C(256, 2) * C(512, 2) * 16 = 68,317,347,840 constraints for Target 1b!
fn scan_1b_exact(view: &SubsetView, threads: usize) -> Vec<Uncov1b> {
    let next_a = AtomicUsize::new(0);
    let mut results: Vec<Vec<Uncov1b>> = (0..threads).map(|_| Vec::new()).collect();
    let w_words = view.w_words;
    let last_mask = view.last_mask;

    std::thread::scope(|sc| {
        for out in results.iter_mut() {
            let next_ref = &next_a;
            sc.spawn(move || {
                let mut pts: Vec<[u64; 4]> = Vec::with_capacity(view.w_len);
                while let a = next_ref.fetch_add(1, Ordering::Relaxed)
                    && a < 511
                {
                    for b in (a + 1)..512usize {
                        for pat_ab in 0..4u8 {
                            let sa = pat_ab & 1;
                            let sb = (pat_ab >> 1) & 1;
                            pts.clear();
                            for w in 0..w_words {
                                let wa = if sa == 1 { view.x_word(a, w) } else { !view.x_word(a, w) };
                                let wb = if sb == 1 { view.x_word(b, w) } else { !view.x_word(b, w) };
                                let mut m = wa & wb;
                                if w + 1 == w_words {
                                    m &= last_mask;
                                }
                                while m != 0 {
                                    let bit = m.trailing_zeros() as usize;
                                    pts.push(view.k_pts[(w << 6) + bit]);
                                    m &= m - 1;
                                }
                            }
                            for j1 in 0..255usize {
                                let pref = prefix_mask_u64x4(j1);
                                let w0 = (j1 + 1) >> 6;
                                let l1 = j1 >> 6;
                                let b1 = j1 & 63;

                                let mut any1_0 = pref;
                                let mut all1_0 = [!pref[0], !pref[1], !pref[2], !pref[3]];
                                let mut any1_1 = pref;
                                let mut all1_1 = [!pref[0], !pref[1], !pref[2], !pref[3]];
                                let mut sat0 = false;
                                let mut sat1 = false;

                                for kp in &pts {
                                    if ((kp[l1] >> b1) & 1) == 0 {
                                        if !sat0 {
                                            let mut aa = !0u64;
                                            let mut bb = 0u64;
                                            for k in w0..4 {
                                                any1_0[k] |= kp[k];
                                                all1_0[k] &= kp[k];
                                                aa &= any1_0[k];
                                                bb |= all1_0[k];
                                            }
                                            if aa == !0u64 && bb == 0 {
                                                sat0 = true;
                                                if sat1 {
                                                    break;
                                                }
                                            }
                                        }
                                    } else if !sat1 {
                                        let mut aa = !0u64;
                                        let mut bb = 0u64;
                                        for k in w0..4 {
                                            any1_1[k] |= kp[k];
                                            all1_1[k] &= kp[k];
                                            aa &= any1_1[k];
                                            bb |= all1_1[k];
                                        }
                                        if aa == !0u64 && bb == 0 {
                                            sat1 = true;
                                            if sat0 {
                                                break;
                                            }
                                        }
                                    }
                                }

                                if !sat0 {
                                    for k in w0..4 {
                                        let mut miss1 = !any1_0[k];
                                        while miss1 != 0 {
                                            let bit = miss1.trailing_zeros() as usize;
                                            out.push(Uncov1b {
                                                j1: j1 as u16,
                                                j2: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                pat: (1 << 1) | (sa << 2) | (sb << 3),
                                            });
                                            miss1 &= miss1 - 1;
                                        }
                                        let mut miss0 = all1_0[k];
                                        while miss0 != 0 {
                                            let bit = miss0.trailing_zeros() as usize;
                                            out.push(Uncov1b {
                                                j1: j1 as u16,
                                                j2: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                pat: (sa << 2) | (sb << 3),
                                            });
                                            miss0 &= miss0 - 1;
                                        }
                                    }
                                }
                                if !sat1 {
                                    for k in w0..4 {
                                        let mut miss1 = !any1_1[k];
                                        while miss1 != 0 {
                                            let bit = miss1.trailing_zeros() as usize;
                                            out.push(Uncov1b {
                                                j1: j1 as u16,
                                                j2: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                pat: 1 | (1 << 1) | (sa << 2) | (sb << 3),
                                            });
                                            miss1 &= miss1 - 1;
                                        }
                                        let mut miss0 = all1_1[k];
                                        while miss0 != 0 {
                                            let bit = miss0.trailing_zeros() as usize;
                                            out.push(Uncov1b {
                                                j1: j1 as u16,
                                                j2: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                b: b as u16,
                                                pat: 1 | (sa << 2) | (sb << 3),
                                            });
                                            miss0 &= miss0 - 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            });
        }
    });

    results.into_iter().flatten().collect()
}

// ============================================================================
// Target 1c: Push #7 all16 on (k_{j1}, k_{j2}, k_{j3}, x_a) — 22.64B constraints
// ============================================================================

#[derive(Copy, Clone, Debug)]
struct Uncov1c {
    j1: u16,
    j2: u16,
    j3: u16,
    a: u16,
    pat: u8, // bit0=s1, bit1=s2, bit2=s3, bit3=sa
}

#[inline]
fn covers_1c(pool: &CandidatePool, cand: usize, u: Uncov1c) -> bool {
    let kp = &pool.k_pts[cand];
    let xp = &pool.x_pts[cand];
    if (((kp[(u.j1 >> 6) as usize] >> (u.j1 & 63)) & 1) as u8) != (u.pat & 1) {
        return false;
    }
    if (((kp[(u.j2 >> 6) as usize] >> (u.j2 & 63)) & 1) as u8) != ((u.pat >> 1) & 1) {
        return false;
    }
    if (((kp[(u.j3 >> 6) as usize] >> (u.j3 & 63)) & 1) as u8) != ((u.pat >> 2) & 1) {
        return false;
    }
    (((xp[(u.a >> 6) as usize] >> (u.a & 63)) & 1) as u8) == ((u.pat >> 3) & 1)
}

/// Exact parallel scan of ALL C(256, 3) * 512 * 16 = 22,638,755,840 constraints for Target 1c!
fn scan_1c_exact(view: &SubsetView, threads: usize) -> Vec<Uncov1c> {
    let next_task = AtomicUsize::new(0);
    let mut results: Vec<Vec<Uncov1c>> = (0..threads).map(|_| Vec::new()).collect();
    let w_words = view.w_words;
    let last_mask = view.last_mask;

    std::thread::scope(|sc| {
        for out in results.iter_mut() {
            let next_ref = &next_task;
            sc.spawn(move || {
                let mut local_k_pts: Vec<[u64; 4]> = Vec::with_capacity(view.w_len);
                let mut local_k_slice: Vec<u64> = Vec::new();
                while let task = next_ref.fetch_add(1, Ordering::Relaxed)
                    && task < 1024
                {
                    let a = task >> 1;
                    let sa = (task & 1) as u8;
                    local_k_pts.clear();
                    for w in 0..w_words {
                        let mut m = view.x_word(a, w);
                        if sa == 0 {
                            m = !m;
                        }
                        if w + 1 == w_words {
                            m &= last_mask;
                        }
                        while m != 0 {
                            let bit = m.trailing_zeros() as usize;
                            local_k_pts.push(view.k_pts[(w << 6) + bit]);
                            m &= m - 1;
                        }
                    }
                    let m_len = local_k_pts.len();
                    let m_words = (m_len + 63) / 64;
                    let m_rem = m_len & 63;
                    let m_last = if m_rem == 0 { !0u64 } else { (1u64 << m_rem) - 1 };
                    local_k_slice.clear();
                    local_k_slice.resize(256 * m_words, 0u64);
                    for (pos, kp) in local_k_pts.iter().enumerate() {
                        let w = pos >> 6;
                        let b = 1u64 << (pos & 63);
                        for j in 0..256 {
                            if ((kp[j >> 6] >> (j & 63)) & 1) != 0 {
                                local_k_slice[j * m_words + w] |= b;
                            }
                        }
                    }

                    for j1 in 0..254usize {
                        let j1_base = j1 * m_words;
                        for j2 in (j1 + 1)..255usize {
                            let j2_base = j2 * m_words;
                            let pref = prefix_mask_u64x4(j2);
                            let w0 = (j2 + 1) >> 6;

                            for pat12 in 0..4u8 {
                                let s1 = pat12 & 1;
                                let s2 = (pat12 >> 1) & 1;
                                let mut any1 = pref;
                                let mut all1 = [!pref[0], !pref[1], !pref[2], !pref[3]];
                                let mut done = false;
                                'wl: for w in 0..m_words {
                                    let w1 = if s1 == 1 {
                                        local_k_slice[j1_base + w]
                                    } else {
                                        !local_k_slice[j1_base + w]
                                    };
                                    let w2 = if s2 == 1 {
                                        local_k_slice[j2_base + w]
                                    } else {
                                        !local_k_slice[j2_base + w]
                                    };
                                    let mut m = w1 & w2;
                                    if w + 1 == m_words {
                                        m &= m_last;
                                    }
                                    while m != 0 {
                                        let bit = m.trailing_zeros() as usize;
                                        let kp = &local_k_pts[(w << 6) + bit];
                                        let mut aa = !0u64;
                                        let mut bb = 0u64;
                                        for k in w0..4 {
                                            any1[k] |= kp[k];
                                            all1[k] &= kp[k];
                                            aa &= any1[k];
                                            bb |= all1[k];
                                        }
                                        if aa == !0u64 && bb == 0 {
                                            done = true;
                                            break 'wl;
                                        }
                                        m &= m - 1;
                                    }
                                }
                                if !done {
                                    for k in w0..4 {
                                        let mut miss1 = !any1[k];
                                        while miss1 != 0 {
                                            let bit = miss1.trailing_zeros() as usize;
                                            out.push(Uncov1c {
                                                j1: j1 as u16,
                                                j2: j2 as u16,
                                                j3: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                pat: s1 | (s2 << 1) | (1 << 2) | (sa << 3),
                                            });
                                            miss1 &= miss1 - 1;
                                        }
                                        let mut miss0 = all1[k];
                                        while miss0 != 0 {
                                            let bit = miss0.trailing_zeros() as usize;
                                            out.push(Uncov1c {
                                                j1: j1 as u16,
                                                j2: j2 as u16,
                                                j3: ((k << 6) + bit) as u16,
                                                a: a as u16,
                                                pat: s1 | (s2 << 1) | (sa << 3),
                                            });
                                            miss0 &= miss0 - 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            });
        }
    });

    results.into_iter().flatten().collect()
}

// ============================================================================
// Target 2: XOR-shifted 4-var all16 on (k_j ^ x_a, x_b, x_c, x_d) — 46.4T constraints!
// ============================================================================

#[derive(Copy, Clone, Debug)]
struct UncovXor16 {
    j: u16,
    a: u16,
    b: u16,
    c: u16,
    d: u16,
    pat: u8, // bit0=s_xor, bit1=sb, bit2=sc, bit3=sd
}

#[inline]
fn covers_xor16(pool: &CandidatePool, cand: usize, u: UncovXor16) -> bool {
    let kp = &pool.k_pts[cand];
    let xp = &pool.x_pts[cand];
    let kj = ((kp[(u.j >> 6) as usize] >> (u.j & 63)) & 1) as u8;
    let xa = ((xp[(u.a >> 6) as usize] >> (u.a & 63)) & 1) as u8;
    if (kj ^ xa) != (u.pat & 1) {
        return false;
    }
    if (((xp[(u.b >> 6) as usize] >> (u.b & 63)) & 1) as u8) != ((u.pat >> 1) & 1) {
        return false;
    }
    if (((xp[(u.c >> 6) as usize] >> (u.c & 63)) & 1) as u8) != ((u.pat >> 2) & 1) {
        return false;
    }
    (((xp[(u.d >> 6) as usize] >> (u.d & 63)) & 1) as u8) == ((u.pat >> 3) & 1)
}

/// Exact parallel scan of ALL 256 * 512 * C(511, 3) * 16 = 46,363,906,539,520 constraints for Target 2!
/// Uses the exact algebraic identity: `k_j ^ x_a` misses a value on slice `S` iff `canon(k_S[j]) == canon(x_S[a])`,
/// checked via 32-point SWAR transpose + dual 2048-bit Bloom filters + full-slice exact confirmation!
fn scan_xor16_exact(view: &SubsetView, threads: usize) -> Vec<UncovXor16> {
    let next_b = AtomicUsize::new(0);
    let mut results: Vec<Vec<UncovXor16>> = (0..threads).map(|_| Vec::new()).collect();
    let w_words = view.w_words;
    let last_mask = view.last_mask;

    std::thread::scope(|sc| {
        for out in results.iter_mut() {
            let next_ref = &next_b;
            sc.spawn(move || {
                let mut pts: Vec<u16> = Vec::with_capacity(view.w_len);
                let mut bc = vec![0u64; 4 * w_words];
                let mut k32 = [0u32; 256];
                let mut x32 = [0u32; 512];
                let mut ck = [0u32; 256];

                while let b = next_ref.fetch_add(1, Ordering::Relaxed)
                    && b < 510
                {
                    for c in (b + 1)..511usize {
                        for w in 0..w_words {
                            let xb = view.x_word(b, w);
                            let xc = view.x_word(c, w);
                            let lm = if w + 1 == w_words { last_mask } else { !0u64 };
                            bc[w] = (!xb) & (!xc) & lm;
                            bc[w_words + w] = xb & (!xc) & lm;
                            bc[2 * w_words + w] = (!xb) & xc & lm;
                            bc[3 * w_words + w] = xb & xc & lm;
                        }
                        for d in (c + 1)..512usize {
                            for pat_bc in 0..4usize {
                                let sb = (pat_bc & 1) as u8;
                                let sc_bit = ((pat_bc >> 1) & 1) as u8;
                                let bc_off = pat_bc * w_words;
                                for sd in 0..2u8 {
                                    pts.clear();
                                    for w in 0..w_words {
                                        let xd = if sd == 1 {
                                            view.x_word(d, w)
                                        } else {
                                            !view.x_word(d, w)
                                        };
                                        let mut m = bc[bc_off + w] & xd;
                                        while m != 0 {
                                            let bit = m.trailing_zeros() as usize;
                                            pts.push(((w << 6) + bit) as u16);
                                            m &= m - 1;
                                        }
                                    }
                                    let cnt = pts.len();
                                    if cnt == 0 {
                                        // Empty slice: every (j, a != b,c,d) misses both 0 and 1!
                                        for j in 0..256u16 {
                                            for a in 0..512u16 {
                                                if a as usize == b || a as usize == c || a as usize == d {
                                                    continue;
                                                }
                                                let base_pat = (sb << 1) | (sc_bit << 2) | (sd << 3);
                                                out.push(UncovXor16 { j, a, b: b as u16, c: c as u16, d: d as u16, pat: base_pat });
                                                out.push(UncovXor16 { j, a, b: b as u16, c: c as u16, d: d as u16, pat: base_pat | 1 });
                                            }
                                        }
                                        continue;
                                    }
                                    if cnt == 1 {
                                        let p0 = pts[0] as usize;
                                        let kp0 = &view.k_pts[p0];
                                        let xp0 = &view.x_pts[p0];
                                        let base_pat = (sb << 1) | (sc_bit << 2) | (sd << 3);
                                        for j in 0..256usize {
                                            let kj = ((kp0[j >> 6] >> (j & 63)) & 1) as u8;
                                            for a in 0..512usize {
                                                if a == b || a == c || a == d {
                                                    continue;
                                                }
                                                let xa = ((xp0[a >> 6] >> (a & 63)) & 1) as u8;
                                                let missing = (kj ^ xa) ^ 1;
                                                out.push(UncovXor16 {
                                                    j: j as u16,
                                                    a: a as u16,
                                                    b: b as u16,
                                                    c: c as u16,
                                                    d: d as u16,
                                                    pat: base_pat | missing,
                                                });
                                            }
                                        }
                                        continue;
                                    }

                                    let n32 = cnt.min(32);
                                    let mask32 = if n32 == 32 { !0u32 } else { (1u32 << n32) - 1 };
                                    transpose_k32(&view.k_pts, &pts[..n32], &mut k32);
                                    transpose_x32_from(&view.x_pts, &pts[..n32], 0, &mut x32);

                                    let mut bloom1 = [0u64; 32]; // 2048 bits
                                    let mut bloom2 = [0u64; 32]; // 2048 bits
                                    for j in 0..256 {
                                        let v = k32[j];
                                        let cv = if (v & 1) != 0 { (!v) & mask32 } else { v };
                                        ck[j] = cv;
                                        let h1 = ((cv >> 1) & 2047) as usize;
                                        let h2 = ((cv >> 12) & 2047) as usize;
                                        bloom1[h1 >> 6] |= 1u64 << (h1 & 63);
                                        bloom2[h2 >> 6] |= 1u64 << (h2 & 63);
                                    }

                                    let base_pat = (sb << 1) | (sc_bit << 2) | (sd << 3);
                                    for a in 0..512usize {
                                        if a == b || a == c || a == d {
                                            continue;
                                        }
                                        let v = x32[a];
                                        let cx = if (v & 1) != 0 { (!v) & mask32 } else { v };
                                        let h1 = ((cx >> 1) & 2047) as usize;
                                        if ((bloom1[h1 >> 6] >> (h1 & 63)) & 1) == 0 {
                                            continue;
                                        }
                                        let h2 = ((cx >> 12) & 2047) as usize;
                                        if ((bloom2[h2 >> 6] >> (h2 & 63)) & 1) == 0 {
                                            continue;
                                        }
                                        // Rare Bloom hit (~8/512): check exact match in ck[0..256]
                                        for j in 0..256usize {
                                            if ck[j] == cx {
                                                // Verify across ALL `cnt` points in slice!
                                                let first_val = ((k32[j] ^ x32[a]) & 1) as u8;
                                                let mut all_same = true;
                                                let jw = j >> 6;
                                                let jb = j & 63;
                                                let aw = a >> 6;
                                                let ab = a & 63;
                                                for &p_u16 in &pts[n32..] {
                                                    let p = p_u16 as usize;
                                                    let kj = ((view.k_pts[p][jw] >> jb) & 1) as u8;
                                                    let xa = ((view.x_pts[p][aw] >> ab) & 1) as u8;
                                                    if (kj ^ xa) != first_val {
                                                        all_same = false;
                                                        break;
                                                    }
                                                }
                                                if all_same {
                                                    out.push(UncovXor16 {
                                                        j: j as u16,
                                                        a: a as u16,
                                                        b: b as u16,
                                                        c: c as u16,
                                                        d: d as u16,
                                                        pat: base_pat | (first_val ^ 1),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            });
        }
    });

    results.into_iter().flatten().collect()
}

// ============================================================================
// Target 3: 5-var all32 on (k_j, x_a, x_b, x_c, x_d) — 23.18 TRILLION constraints!
// ============================================================================

#[derive(Copy, Clone, Debug)]
struct Uncov32 {
    j: u16,
    a: u16,
    b: u16,
    c: u16,
    d: u16,
    pat: u8, // bit0=sj, bit1=sa, bit2=sb, bit3=sc, bit4=sd
}

#[inline]
fn covers_32(pool: &CandidatePool, cand: usize, u: Uncov32) -> bool {
    let kp = &pool.k_pts[cand];
    let xp = &pool.x_pts[cand];
    if (((kp[(u.j >> 6) as usize] >> (u.j & 63)) & 1) as u8) != (u.pat & 1) {
        return false;
    }
    if (((xp[(u.a >> 6) as usize] >> (u.a & 63)) & 1) as u8) != ((u.pat >> 1) & 1) {
        return false;
    }
    if (((xp[(u.b >> 6) as usize] >> (u.b & 63)) & 1) as u8) != ((u.pat >> 2) & 1) {
        return false;
    }
    if (((xp[(u.c >> 6) as usize] >> (u.c & 63)) & 1) as u8) != ((u.pat >> 3) & 1) {
        return false;
    }
    (((xp[(u.d >> 6) as usize] >> (u.d & 63)) & 1) as u8) == ((u.pat >> 4) & 1)
}

/// Checks full slice `pts` for a specific `(j, d)` pair and emits any missing `(sj, sd)` patterns!
#[cold]
fn verify_pair_full_slice_32(
    view: &SubsetView,
    pts: &[u16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    j: usize,
    base_pat: u8,
    out: &mut Vec<Uncov32>,
) {
    let jw = j >> 6;
    let jb = j & 63;
    let dw = d >> 6;
    let db = d & 63;
    let mut seen: u8 = 0;
    for &p_u16 in pts {
        let p = p_u16 as usize;
        let kj = ((view.k_pts[p][jw] >> jb) & 1) as u8;
        let xd = ((view.x_pts[p][dw] >> db) & 1) as u8;
        seen |= 1u8 << (kj | (xd << 1));
        if seen == 0xF {
            return;
        }
    }
    for p2 in 0..4u8 {
        if (seen & (1u8 << p2)) == 0 {
            let sj = p2 & 1;
            let sd = (p2 >> 1) & 1;
            out.push(Uncov32 {
                j: j as u16,
                a: a as u16,
                b: b as u16,
                c: c as u16,
                d: d as u16,
                pat: sj | base_pat | (sd << 4),
            });
        }
    }
}

/// Portable scalar fallback for checking `d ∈ (c+1)..512` against `k32[0..256]` on 32 points.
fn check_slice_32_scalar(
    view: &SubsetView,
    pts: &[u16],
    k32: &[u32; 256],
    x32: &[u32; 512],
    a: usize,
    b: usize,
    c: usize,
    base_pat: u8,
    out: &mut Vec<Uncov32>,
) {
    for d in (c + 1)..512usize {
        let xd = x32[d];
        for j in 0..256usize {
            let kj = k32[j];
            let and = kj & xd;
            let or = kj | xd;
            if and == 0 || and == kj || and == xd || or == !0u32 {
                verify_pair_full_slice_32(view, pts, a, b, c, d, j, base_pat, out);
            }
        }
    }
}

/// Blazing-fast AVX-512 kernel checking ALL 256 `j` against ALL `d ∈ (c+1)..512` on 32 points
/// (16 `u32` lanes per ZMM register — all 256 `k32` values live in `zmm0..zmm15`!).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn check_slice_32_avx512(
    view: &SubsetView,
    pts: &[u16],
    k32: &[u32; 256],
    x32: &[u32; 512],
    a: usize,
    b: usize,
    c: usize,
    base_pat: u8,
    out: &mut Vec<Uncov32>,
) {
    use std::arch::x86_64::*;

    let ptr = k32.as_ptr() as *const __m512i;
    let k0 = unsafe { _mm512_loadu_si512(ptr.add(0)) };
    let k1 = unsafe { _mm512_loadu_si512(ptr.add(1)) };
    let k2 = unsafe { _mm512_loadu_si512(ptr.add(2)) };
    let k3 = unsafe { _mm512_loadu_si512(ptr.add(3)) };
    let k4 = unsafe { _mm512_loadu_si512(ptr.add(4)) };
    let k5 = unsafe { _mm512_loadu_si512(ptr.add(5)) };
    let k6 = unsafe { _mm512_loadu_si512(ptr.add(6)) };
    let k7 = unsafe { _mm512_loadu_si512(ptr.add(7)) };
    let k8 = unsafe { _mm512_loadu_si512(ptr.add(8)) };
    let k9 = unsafe { _mm512_loadu_si512(ptr.add(9)) };
    let k10 = unsafe { _mm512_loadu_si512(ptr.add(10)) };
    let k11 = unsafe { _mm512_loadu_si512(ptr.add(11)) };
    let k12 = unsafe { _mm512_loadu_si512(ptr.add(12)) };
    let k13 = unsafe { _mm512_loadu_si512(ptr.add(13)) };
    let k14 = unsafe { _mm512_loadu_si512(ptr.add(14)) };
    let k15 = unsafe { _mm512_loadu_si512(ptr.add(15)) };

    let zero = _mm512_setzero_si512();
    let all1 = _mm512_set1_epi32(-1);

    macro_rules! check_vec {
        ($kv:expr, $xv:expr) => {{
            let and = _mm512_and_si512($kv, $xv);
            let or = _mm512_or_si512($kv, $xv);
            _mm512_cmpeq_epi32_mask(and, zero)
                | _mm512_cmpeq_epi32_mask(and, $kv)
                | _mm512_cmpeq_epi32_mask(and, $xv)
                | _mm512_cmpeq_epi32_mask(or, all1)
        }};
    }

    for d in (c + 1)..512usize {
        let xv = _mm512_set1_epi32(x32[d] as i32);
        let b0 = check_vec!(k0, xv);
        let b1 = check_vec!(k1, xv);
        let b2 = check_vec!(k2, xv);
        let b3 = check_vec!(k3, xv);
        let b4 = check_vec!(k4, xv);
        let b5 = check_vec!(k5, xv);
        let b6 = check_vec!(k6, xv);
        let b7 = check_vec!(k7, xv);
        let b8 = check_vec!(k8, xv);
        let b9 = check_vec!(k9, xv);
        let b10 = check_vec!(k10, xv);
        let b11 = check_vec!(k11, xv);
        let b12 = check_vec!(k12, xv);
        let b13 = check_vec!(k13, xv);
        let b14 = check_vec!(k14, xv);
        let b15 = check_vec!(k15, xv);

        if (b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12 | b13 | b14 | b15)
            != 0
        {
            let masks = [
                b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            ];
            for (v, &mm) in masks.iter().enumerate() {
                let mut m = mm;
                while m != 0 {
                    let lane = m.trailing_zeros() as usize;
                    let j = (v << 4) + lane;
                    verify_pair_full_slice_32(view, pts, a, b, c, d, j, base_pat, out);
                    m &= m - 1;
                }
            }
        }
    }
}

/// Exact parallel scan of ALL 256 * C(512, 4) * 32 = 23,181,953,269,760 constraints for Target 3!
fn scan_all32_exact(view: &SubsetView, threads: usize) -> Vec<Uncov32> {
    let next_a = AtomicUsize::new(0);
    let mut results: Vec<Vec<Uncov32>> = (0..threads).map(|_| Vec::new()).collect();
    let w_words = view.w_words;
    let last_mask = view.last_mask;

    #[cfg(target_arch = "x86_64")]
    let use_avx512 = std::is_x86_feature_detected!("avx512f");
    #[cfg(not(target_arch = "x86_64"))]
    let use_avx512 = false;

    std::thread::scope(|sc| {
        for out in results.iter_mut() {
            let next_ref = &next_a;
            sc.spawn(move || {
                let mut pts: Vec<u16> = Vec::with_capacity(view.w_len);
                let mut ab = vec![0u64; 4 * w_words];
                let mut k32 = [0u32; 256];
                let mut x32 = [0u32; 512];

                while let a = next_ref.fetch_add(1, Ordering::Relaxed)
                    && a < 509
                {
                    for b in (a + 1)..510usize {
                        for w in 0..w_words {
                            let xa = view.x_word(a, w);
                            let xb = view.x_word(b, w);
                            let lm = if w + 1 == w_words { last_mask } else { !0u64 };
                            ab[w] = (!xa) & (!xb) & lm;
                            ab[w_words + w] = xa & (!xb) & lm;
                            ab[2 * w_words + w] = (!xa) & xb & lm;
                            ab[3 * w_words + w] = xa & xb & lm;
                        }
                        for c in (b + 1)..511usize {
                            let start_blk = (c + 1) >> 5;
                            for pat_ab in 0..4usize {
                                let sa = (pat_ab & 1) as u8;
                                let sb = ((pat_ab >> 1) & 1) as u8;
                                let ab_off = pat_ab * w_words;
                                for sc_bit in 0..2u8 {
                                    pts.clear();
                                    for w in 0..w_words {
                                        let xc = if sc_bit == 1 {
                                            view.x_word(c, w)
                                        } else {
                                            !view.x_word(c, w)
                                        };
                                        let mut m = ab[ab_off + w] & xc;
                                        while m != 0 {
                                            let bit = m.trailing_zeros() as usize;
                                            pts.push(((w << 6) + bit) as u16);
                                            m &= m - 1;
                                        }
                                    }
                                    let base_pat = (sa << 1) | (sb << 2) | (sc_bit << 3);
                                    if pts.len() < 32 {
                                        // Rare small slice: exact direct check
                                        for d in (c + 1)..512usize {
                                            for j in 0..256usize {
                                                verify_pair_full_slice_32(
                                                    view, &pts, a, b, c, d, j, base_pat, out,
                                                );
                                            }
                                        }
                                        continue;
                                    }
                                    transpose_k32(&view.k_pts, &pts[..32], &mut k32);
                                    transpose_x32_from(&view.x_pts, &pts[..32], start_blk, &mut x32);
                                    #[cfg(target_arch = "x86_64")]
                                    if use_avx512 {
                                        unsafe {
                                            check_slice_32_avx512(
                                                view, &pts, &k32, &x32, a, b, c, base_pat, out,
                                            );
                                        }
                                        continue;
                                    }
                                    check_slice_32_scalar(
                                        view, &pts, &k32, &x32, a, b, c, base_pat, out,
                                    );
                                }
                            }
                        }
                    }
                }
            });
        }
    });

    results.into_iter().flatten().collect()
}

// ============================================================================
// Target 4: GLV Monotonicity Multi-Triple Pack (y <=_bit p - y, y^2 - 7 a cube)
// ============================================================================

#[derive(Clone, Debug)]
pub struct GlvTriple {
    pub y: U256,
    pub xs: [U256; 3], // x0, beta*x0, beta^2*x0
}

/// Exact 2-state borrow automaton enumerating EVERY `y ∈ (0, P)` in all of `[1, 2^256)`
/// satisfying `y <=_bit (P - y)`, where `P = 2^256 - 2^32 - 977` (zero bits ONLY at `{4, 6, 7, 8, 9, 32}`)!
/// Returns `(all_ys_sorted, count_lt_2_pow_32)`.
pub fn enumerate_all_bit_le_neg_y() -> (Vec<U256>, usize) {
    let p_lo = P.0[0] as u32;
    let mut low_b0: Vec<u32> = Vec::new();
    let mut low_b1: Vec<u32> = Vec::new();
    fn dfs_lo(bit: u32, p_lo: u32, borrow: u32, acc: u32, out0: &mut Vec<u32>, out1: &mut Vec<u32>) {
        if bit == 32 {
            if borrow == 0 {
                out0.push(acc);
            } else {
                out1.push(acc);
            }
            return;
        }
        let pb = (p_lo >> bit) & 1;
        if borrow == 0 {
            dfs_lo(bit + 1, p_lo, 0, acc, out0, out1);
            if pb == 0 {
                dfs_lo(bit + 1, p_lo, 1, acc | (1u32 << bit), out0, out1);
            }
        } else {
            dfs_lo(bit + 1, p_lo, 1 - pb, acc, out0, out1);
            if pb == 1 {
                dfs_lo(bit + 1, p_lo, 1, acc | (1u32 << bit), out0, out1);
            }
        }
    }
    dfs_lo(0, p_lo, 0, 0, &mut low_b0, &mut low_b1);
    low_b0.sort_unstable();
    low_b1.sort_unstable();

    let make_hi_run = |bit32: bool, ones_from_33: usize| -> [u64; 4] {
        let mut limbs = [0u64; 4];
        if bit32 {
            limbs[0] |= 1u64 << 32;
        }
        for b in 33..(33 + ones_from_33) {
            limbs[b >> 6] |= 1u64 << (b & 63);
        }
        limbs
    };

    let mut ys = Vec::with_capacity(low_b0.len() + (low_b0.len() + low_b1.len()) * 223);
    for &lo in &low_b0 {
        if lo > 0 {
            ys.push(U256::from_u64(lo as u64));
        }
    }
    let count_u32 = ys.len();
    for k in 0..=222usize {
        let hi_b1 = make_hi_run(false, k);
        for &lo in &low_b1 {
            let mut l = hi_b1;
            l[0] |= lo as u64;
            ys.push(U256(l));
        }
        let hi_b0 = make_hi_run(true, k);
        for &lo in &low_b0 {
            let mut l = hi_b0;
            l[0] |= lo as u64;
            ys.push(U256(l));
        }
    }
    ys.sort();
    (ys, count_u32)
}

/// Mines GLV monotonicity triples (`y <=_bit p - y` AND `y^2 - 7` is a nonzero cube mod `p`)
/// in parallel across `threads` cores from the exact 2-state borrow automaton!
/// Pass `target_count == 0` to mine ALL valid GLV monotonicity triples in `[1, p)`.
pub fn mine_glv_triples(target_count: usize, threads: usize) -> (Vec<GlvTriple>, usize, usize) {
    let (all_ys, u32_y_count) = enumerate_all_bit_le_neg_y();
    let total_y_candidates = all_ys.len();
    // If target_count > 0, check prefix of `all_ys` in chunks so small tests stay sub-millisecond
    let n_check = if target_count == 0 {
        all_ys.len()
    } else {
        (target_count * 4 + 128).min(all_ys.len())
    };
    let slice = &all_ys[..n_check];

    let mut buckets: Vec<Vec<GlvTriple>> = (0..threads).map(|_| Vec::new()).collect();
    let chunk = (slice.len() + threads - 1) / threads;
    std::thread::scope(|sc| {
        for (tid, slot) in buckets.iter_mut().enumerate() {
            let s = tid * chunk;
            let e = (s + chunk).min(slice.len());
            if s >= e {
                continue;
            }
            sc.spawn(move || {
                for &y in &slice[s..e] {
                    debug_assert!(y.bit_le(P.wrapping_sub(y)));
                    let rhs = y.sqr_mod_p().sub_mod_p(U256::SEVEN);
                    if rhs.is_zero() {
                        continue;
                    }
                    if let Some(x0) = rhs.cbrt_mod_p() {
                        let x1 = BETA.mul_mod_p(x0);
                        let x2 = BETA.mul_mod_p(x1);
                        let mut xs = [x0, x1, x2];
                        xs.sort();
                        slot.push(GlvTriple { y, xs });
                    }
                }
            });
        }
    });

    let mut found: Vec<GlvTriple> = buckets.into_iter().flatten().collect();
    found.sort_by_key(|t| t.y);
    if target_count > 0 && found.len() > target_count {
        found.truncate(target_count);
    }
    (found, u32_y_count, total_y_candidates)
}

/// Fast bit-sliced greedy set-cover over GLV triples for 2-bit `(x_a, x_b)` saturation (`130,560` constraints).
/// - `require_all_three == false`: union of the 3 conjugates covers `(a, b, sa, sb)`.
/// - `require_all_three == true`: ALL 3 conjugates simultaneously satisfy `(x_a, x_b) == (sa, sb)`.
fn cover_glv_pairs(triples: &[GlvTriple], require_all_three: bool, threads: usize) -> (Vec<usize>, usize) {
    let n_triples = triples.len();
    // Precompute per-triple `[u64; 4]` bitmasks for instant O(1) testing!
    // - For `require_all_three`: `m1 = x0 & x1 & x2` (all-3 bit==1), `m0 = !(x0 | x1 | x2)` (all-3 bit==0).
    // - For union: store `[x0, x1, x2]` directly (`3` words).
    let masks_all3: Vec<([u64; 4], [u64; 4])> = triples
        .iter()
        .map(|tr| {
            let mut m1 = [0u64; 4];
            let mut m0 = [0u64; 4];
            for w in 0..4 {
                m1[w] = tr.xs[0].0[w] & tr.xs[1].0[w] & tr.xs[2].0[w];
                m0[w] = !(tr.xs[0].0[w] | tr.xs[1].0[w] | tr.xs[2].0[w]);
            }
            (m0, m1)
        })
        .collect();

    let mut uncovered: Vec<(u8, u8, u8)> = Vec::with_capacity(130_560);
    for a in 0..255u8 {
        for b in (a + 1)..=255u8 {
            for pat in 0..4u8 {
                uncovered.push((a, b, pat));
            }
        }
    }

    let covers = |ti: usize, (a, b, pat): (u8, u8, u8)| -> bool {
        let wa = (a as usize) >> 6;
        let ba = (a as usize) & 63;
        let wb = (b as usize) >> 6;
        let bb = (b as usize) & 63;
        let sa = (pat & 1) as u64;
        let sb = ((pat >> 1) & 1) as u64;
        if require_all_three {
            let (m0, m1) = &masks_all3[ti];
            let ok_a = if sa != 0 { (m1[wa] >> ba) & 1 } else { (m0[wa] >> ba) & 1 };
            let ok_b = if sb != 0 { (m1[wb] >> bb) & 1 } else { (m0[wb] >> bb) & 1 };
            (ok_a & ok_b) != 0
        } else {
            let xs = &triples[ti].xs;
            for x in xs {
                let va = (x.0[wa] >> ba) & 1;
                let vb = (x.0[wb] >> bb) & 1;
                if va == sa && vb == sb {
                    return true;
                }
            }
            false
        }
    };

    // Fast greedy using a bit-sliced coverage matrix over `uncovered` when `require_all_three`!
    // Wait: with `130,560` items, bit-slicing by `a` is even simpler: pre-filter initial seed?
    // Even better: greedy on `(m0, m1)` across 32 threads is ~50x faster than `U256::test_bit`!
    let mut chosen = Vec::new();
    if require_all_three && n_triples >= 512 {
        // Seed with first 350 triples so residual shrinks from 130,560 -> ~500 items (< 20ms greedy!)
        let seed_k = 350.min(n_triples);
        chosen.extend(0..seed_k);
        uncovered.retain(|&it| !(0..seed_k).any(|ti| covers(ti, it)));
    }
    greedy_cover_residual(n_triples, &mut chosen, uncovered, threads, covers);

    // Independent exact verification
    let mut missed = 0usize;
    for a in 0..255u8 {
        for b in (a + 1)..=255u8 {
            for pat in 0..4u8 {
                if !chosen.iter().any(|&ti| covers(ti, (a, b, pat))) {
                    missed += 1;
                }
            }
        }
    }
    (chosen, missed)
}

/// Greedy set-cover over GLV triples for ALL-3-conjugates simultaneous 1-bit `x_a` saturation (512 constraints).
fn cover_glv_single_all3(triples: &[GlvTriple], threads: usize) -> (Vec<usize>, usize) {
    let mut uncovered: Vec<(u8, bool)> = Vec::with_capacity(512);
    for a in 0..=255u8 {
        uncovered.push((a, false));
        uncovered.push((a, true));
    }
    let covers = |ti: usize, (a, s): (u8, bool)| -> bool {
        triples[ti].xs.iter().all(|x| x.test_bit(a as usize) == s)
    };
    let mut chosen = Vec::new();
    greedy_cover_residual(triples.len(), &mut chosen, uncovered, threads, covers);
    let mut missed = 0usize;
    for a in 0..=255u8 {
        for s in [false, true] {
            if !chosen.iter().any(|&ti| covers(ti, (a, s))) {
                missed += 1;
            }
        }
    }
    (chosen, missed)
}

/// Bonus check for full `B_2`: verifies whether `W` proves `k_{j1} ^ k_{j2}` is non-affine in `x_0..x_511`
/// for ALL `C(256, 2) = 32,640` pairs `(j1, j2)`!
/// Specifically, `k_{j1} ^ k_{j2}` is non-affine on `W` iff it is NOT in the `GF(2)` row-span of `[1, x_0..x_511]`!
fn verify_pair_outputs_non_affine(pool: &CandidatePool, subset: &[usize]) -> (usize, usize) {
    // Take up to 600 points (enough so `513` cols `[1, x_0..x_511]` have full rank 513 in GF(2)!)
    let m = subset.len();
    let words = (m + 63) / 64;
    // Build 513 basis rows: row 0 = all-1s, row 1..513 = x_0..x_511
    let mut basis: Vec<Vec<u64>> = Vec::with_capacity(513);
    let mut pivots: Vec<usize> = Vec::with_capacity(513);

    let insert_row = |mut row: Vec<u64>, basis: &mut Vec<Vec<u64>>, pivots: &mut Vec<usize>| -> bool {
        for (bi, &piv) in pivots.iter().enumerate() {
            if ((row[piv >> 6] >> (piv & 63)) & 1) != 0 {
                for w in 0..words {
                    row[w] ^= basis[bi][w];
                }
            }
        }
        for w in 0..words {
            if row[w] != 0 {
                let piv = (w << 6) + row[w].trailing_zeros() as usize;
                basis.push(row);
                pivots.push(piv);
                return true;
            }
        }
        false
    };

    let mut ones = vec![!0u64; words];
    let rem = m & 63;
    if rem != 0 {
        ones[words - 1] = (1u64 << rem) - 1;
    }
    insert_row(ones, &mut basis, &mut pivots);
    for a in 0..512 {
        let mut row = vec![0u64; words];
        for (pos, &ci) in subset.iter().enumerate() {
            if ((pool.x_pts[ci][a >> 6] >> (a & 63)) & 1) != 0 {
                row[pos >> 6] |= 1u64 << (pos & 63);
            }
        }
        insert_row(row, &mut basis, &mut pivots);
    }
    let x_rank = basis.len();

    // Reduce every `k_j` (0..256) modulo `basis`: `k_{j1} ^ k_{j2}` is in span iff `red(k_{j1}) == red(k_{j2})`!
    let mut reduced: Vec<Vec<u64>> = Vec::with_capacity(256);
    for j in 0..256 {
        let mut row = vec![0u64; words];
        for (pos, &ci) in subset.iter().enumerate() {
            if ((pool.k_pts[ci][j >> 6] >> (j & 63)) & 1) != 0 {
                row[pos >> 6] |= 1u64 << (pos & 63);
            }
        }
        for (bi, &piv) in pivots.iter().enumerate() {
            if ((row[piv >> 6] >> (piv & 63)) & 1) != 0 {
                for w in 0..words {
                    row[w] ^= basis[bi][w];
                }
            }
        }
        reduced.push(row);
    }

    let mut affine_pairs = 0usize;
    for j1 in 0..256 {
        for j2 in (j1 + 1)..256 {
            if reduced[j1] == reduced[j2] {
                affine_pairs += 1;
            }
        }
    }
    (x_rank, affine_pairs)
}

// ============================================================================
// Orchestrator + JSON Export
// ============================================================================

#[derive(Clone, Debug)]
pub struct SetCoverSummary {
    pub name: String,
    pub witness_count: usize,
    pub pruned_tree_size: usize,
    pub pruned_tree_depth: usize,
    pub tree_verified: bool,
    pub uncovered_after: usize,
    pub total_constraints: u128,
    pub runtime_ms: f64,
}

#[allow(dead_code)]
pub struct EcSetCoverReport {
    pub pool_size: usize,
    pub pool_build_ms: f64,
    pub pool_verified: bool,
    pub targets: Vec<SetCoverSummary>,
    pub glv_mined: usize,
    pub glv_union_pairs_triples: usize,
    pub glv_all3_single_triples: usize,
    pub glv_all3_pairs_triples: usize,
    pub glv_all3_pairs_missed: usize,
    pub glv_ms: f64,
    pub pair_non_affine_rank: usize,
    pub pair_affine_collisions: usize,
}

fn solve_target<T, S, C>(
    name: &str,
    pool: &CandidatePool,
    init_size: usize,
    total_constraints: u128,
    threads: usize,
    scan: S,
    covers: C,
) -> (SetCoverSummary, Vec<usize>)
where
    T: Copy + Sync,
    S: Fn(&SubsetView, usize) -> Vec<T>,
    C: Fn(&CandidatePool, usize, T) -> bool + Sync,
{
    let t0 = Instant::now();
    let n_cands = pool.eligible_tree_idx.len();
    let init_k = init_size.min(n_cands);
    // Choose initial seed with strictly distinct x and y coordinates (avoiding correlated Neg/Glv pairs)
    let mut used_x: HashSet<U256> = HashSet::with_capacity(init_k * 2);
    let mut used_y: HashSet<U256> = HashSet::with_capacity(init_k * 2);
    let mut subset: Vec<usize> = Vec::with_capacity(init_k + 128);
    for cand in 0..n_cands {
        let pt = pool.tree_points[pool.eligible_tree_idx[cand]];
        if used_x.contains(&pt.x) || used_y.contains(&pt.y) {
            continue;
        }
        used_x.insert(pt.x);
        used_y.insert(pt.y);
        subset.push(cand);
        if subset.len() == init_k {
            break;
        }
    }
    if subset.len() < init_k {
        let in_sub: HashSet<usize> = subset.iter().copied().collect();
        for cand in 0..n_cands {
            if !in_sub.contains(&cand) {
                subset.push(cand);
                if subset.len() == init_k {
                    break;
                }
            }
        }
    }

    // Phase 1: exact residual scan on initial seed
    let view0 = SubsetView::from_subset(pool, &subset);
    let mut uncov = scan(&view0, threads);
    let init_uncov = uncov.len();

    // Phase 2: exact parallel greedy set-cover until 0 uncovered
    if !uncov.is_empty() {
        greedy_cover_residual(n_cands, &mut subset, uncov, threads, |cand, item| {
            covers(pool, cand, item)
        });
    }

    // Phase 3: verify 100% exact coverage on final subset
    let view_final = SubsetView::from_subset(pool, &subset);
    uncov = scan(&view_final, threads);
    let _ = init_uncov;

    // Prune addition tree to ONLY ancestors of selected subset & verify 3-mult Lean equations!
    let tree_sel: Vec<usize> = subset.iter().map(|&c| pool.eligible_tree_idx[c]).collect();
    let (pruned_pts, pruned_steps, _, max_depth) =
        prune_witness_tree(&pool.tree_points, &pool.tree_steps, &tree_sel);
    let tree_verified = verify_witness_tree(&pruned_pts, &pruned_steps);
    let runtime_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let summary = SetCoverSummary {
        name: name.to_string(),
        witness_count: subset.len(),
        pruned_tree_size: pruned_pts.len(),
        pruned_tree_depth: max_depth,
        tree_verified,
        uncovered_after: uncov.len(),
        total_constraints,
        runtime_ms,
    };
    (summary, subset)
}

fn write_witness_json(
    path: &str,
    summary: &SetCoverSummary,
    pool: &CandidatePool,
    subset: &[usize],
) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let tree_sel: Vec<usize> = subset.iter().map(|&c| pool.eligible_tree_idx[c]).collect();
    let (pts, steps, remapped_sel, max_depth) =
        prune_witness_tree(&pool.tree_points, &pool.tree_steps, &tree_sel);

    let file = fs::File::create(path)?;
    let mut w = std::io::BufWriter::new(file);
    writeln!(w, "{{")?;
    writeln!(w, "  \"name\": \"{}\",", summary.name)?;
    writeln!(w, "  \"witness_count\": {},", summary.witness_count)?;
    writeln!(w, "  \"pruned_tree_size\": {},", pts.len())?;
    writeln!(w, "  \"pruned_tree_depth\": {},", max_depth)?;
    writeln!(w, "  \"tree_verified\": {},", summary.tree_verified)?;
    writeln!(w, "  \"uncovered_after\": {},", summary.uncovered_after)?;
    writeln!(w, "  \"total_constraints\": {},", summary.total_constraints)?;
    writeln!(w, "  \"runtime_ms\": {:.3},", summary.runtime_ms)?;
    write!(w, "  \"witness_indices\": [")?;
    for (i, &idx) in remapped_sel.iter().enumerate() {
        if i > 0 {
            write!(w, ",")?;
        }
        write!(w, "{}", idx)?;
    }
    writeln!(w, "],")?;
    writeln!(w, "  \"tree\": [")?;
    for (i, (pt, st)) in pts.iter().zip(steps.iter()).enumerate() {
        let comma = if i + 1 < pts.len() { "," } else { "" };
        match *st {
            WitnessStep::Gen => writeln!(
                w,
                "    {{\"op\":\"Gen\",\"k\":\"{}\",\"x\":\"{}\",\"y\":\"{}\"}}{}",
                pt.k.to_hex(),
                pt.x.to_hex(),
                pt.y.to_hex(),
                comma
            )?,
            WitnessStep::Dbl { parent, slope, .. } => writeln!(
                w,
                "    {{\"op\":\"Dbl\",\"p\":{},\"slope\":\"{}\",\"k\":\"{}\",\"x\":\"{}\",\"y\":\"{}\"}}{}",
                parent,
                slope.to_hex(),
                pt.k.to_hex(),
                pt.x.to_hex(),
                pt.y.to_hex(),
                comma
            )?,
            WitnessStep::Add { left, right, slope, .. } => writeln!(
                w,
                "    {{\"op\":\"Add\",\"l\":{},\"r\":{},\"slope\":\"{}\",\"k\":\"{}\",\"x\":\"{}\",\"y\":\"{}\"}}{}",
                left,
                right,
                slope.to_hex(),
                pt.k.to_hex(),
                pt.x.to_hex(),
                pt.y.to_hex(),
                comma
            )?,
            WitnessStep::Glv { parent, .. } => writeln!(
                w,
                "    {{\"op\":\"Glv\",\"p\":{},\"k\":\"{}\",\"x\":\"{}\",\"y\":\"{}\"}}{}",
                parent,
                pt.k.to_hex(),
                pt.x.to_hex(),
                pt.y.to_hex(),
                comma
            )?,
            WitnessStep::Neg { parent } => writeln!(
                w,
                "    {{\"op\":\"Neg\",\"p\":{},\"k\":\"{}\",\"x\":\"{}\",\"y\":\"{}\"}}{}",
                parent,
                pt.k.to_hex(),
                pt.x.to_hex(),
                pt.y.to_hex(),
                comma
            )?,
        }
    }
    writeln!(w, "  ]")?;
    writeln!(w, "}}")?;
    w.flush()
}

fn write_glv_json(
    path: &str,
    u32_y_candidates: usize,
    total_y_candidates: usize,
    small_u32_triples: usize,
    triples: &[GlvTriple],
    small_union_sel: &[usize],
    union_sel: &[usize],
    all3_single_sel: &[usize],
    all3_pairs_sel: &[usize],
    all3_pairs_missed: usize,
) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let file = fs::File::create(path)?;
    let mut w = std::io::BufWriter::new(file);
    writeln!(w, "{{")?;
    writeln!(w, "  \"u32_y_bit_le_candidates\": {},", u32_y_candidates)?;
    writeln!(w, "  \"total_256bit_y_bit_le_candidates\": {},", total_y_candidates)?;
    writeln!(w, "  \"small_u32_glv_triples\": {},", small_u32_triples)?;
    writeln!(w, "  \"total_256bit_glv_triples\": {},", triples.len())?;
    writeln!(w, "  \"small_u32_union_pair_cover_size\": {},", small_union_sel.len())?;
    writeln!(w, "  \"union_pair_cover_size\": {},", union_sel.len())?;
    writeln!(w, "  \"all3_single_cover_size\": {},", all3_single_sel.len())?;
    writeln!(w, "  \"all3_pair_cover_size\": {},", all3_pairs_sel.len())?;
    writeln!(w, "  \"all3_pair_missed\": {},", all3_pairs_missed)?;
    writeln!(w, "  \"small_u32_union_pair_triples\": [")?;
    for (i, &ti) in small_union_sel.iter().enumerate() {
        let tr = &triples[ti];
        let comma = if i + 1 < small_union_sel.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"y_u64\":{},\"y\":\"{}\",\"x0\":\"{}\",\"x1\":\"{}\",\"x2\":\"{}\"}}{}",
            tr.y.0[0],
            tr.y.to_hex(),
            tr.xs[0].to_hex(),
            tr.xs[1].to_hex(),
            tr.xs[2].to_hex(),
            comma
        )?;
    }
    writeln!(w, "  ],")?;
    writeln!(w, "  \"union_pair_triples\": [")?;
    for (i, &ti) in union_sel.iter().enumerate() {
        let tr = &triples[ti];
        let comma = if i + 1 < union_sel.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"y\":\"{}\",\"x0\":\"{}\",\"x1\":\"{}\",\"x2\":\"{}\"}}{}",
            tr.y.to_hex(),
            tr.xs[0].to_hex(),
            tr.xs[1].to_hex(),
            tr.xs[2].to_hex(),
            comma
        )?;
    }
    writeln!(w, "  ],")?;
    writeln!(w, "  \"all3_single_triples\": [")?;
    for (i, &ti) in all3_single_sel.iter().enumerate() {
        let tr = &triples[ti];
        let comma = if i + 1 < all3_single_sel.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"y\":\"{}\",\"x0\":\"{}\",\"x1\":\"{}\",\"x2\":\"{}\"}}{}",
            tr.y.to_hex(),
            tr.xs[0].to_hex(),
            tr.xs[1].to_hex(),
            tr.xs[2].to_hex(),
            comma
        )?;
    }
    writeln!(w, "  ]")?;
    writeln!(w, "}}")?;
    w.flush()
}

pub fn run_ec_setcover(cfg: &EcSetCoverConfig) -> EcSetCoverReport {
    println!("=== ec-setcover (pool={}, threads={}) ===", cfg.pool_size, cfg.threads);
    let t_pool = Instant::now();
    let pool = build_candidate_pool(cfg.pool_size);
    let pool_verified = verify_witness_tree(&pool.tree_points, &pool.tree_steps);
    let pool_build_ms = t_pool.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Built addition-tree pool: {} eligible unique-range points ({} total tree nodes, verified={}) in {:.1}ms",
        pool.eligible_tree_idx.len(),
        pool.tree_points.len(),
        pool_verified,
        pool_build_ms
    );

    let mut targets = Vec::new();

    // Target 1a: all16 on (k_j, x_a, x_b, x_c) — Push #7 used 2 * 170 = 340 points
    let (s1a, w1a) = solve_target(
        "all16_output_triple_coord",
        &pool,
        215,
        256u128 * 22_238_720u128 * 16u128,
        cfg.threads,
        scan_1a_exact,
        covers_1a,
    );
    print_target(&s1a, Some("Push #7 used 340 points"));
    if let Some(dir) = &cfg.out_dir {
        write_witness_json(&format!("{dir}/setcover_1a_all16_k_xxx.json"), &s1a, &pool, &w1a).unwrap();
    }
    targets.push(s1a);

    // Target 1b: all16 on (k_j1, k_j2, x_a, x_b) — Push #7 used 12 * 76 = 912 points
    let (s1b, w1b) = solve_target(
        "all16_pair_output_pair_coord",
        &pool,
        210,
        32_640u128 * 130_816u128 * 16u128,
        cfg.threads,
        scan_1b_exact,
        covers_1b,
    );
    print_target(&s1b, Some("Push #7 used 912 points (12 bases x 76)"));
    if let Some(dir) = &cfg.out_dir {
        write_witness_json(&format!("{dir}/setcover_1b_all16_kk_xx.json"), &s1b, &pool, &w1b).unwrap();
    }
    targets.push(s1b);

    // Target 1c: all16 on (k_j1, k_j2, k_j3, x_a) — Push #7 used 62 * 30 = 1,860 points
    let (s1c, w1c) = solve_target(
        "all16_triple_output_coord",
        &pool,
        195,
        2_763_520u128 * 512u128 * 16u128,
        cfg.threads,
        scan_1c_exact,
        covers_1c,
    );
    print_target(&s1c, Some("Push #7 used 1,860 points (62 bases x 30)"));
    if let Some(dir) = &cfg.out_dir {
        write_witness_json(&format!("{dir}/setcover_1c_all16_kkk_x.json"), &s1c, &pool, &w1c).unwrap();
    }
    targets.push(s1c);

    // Target 2: XOR-shifted 4-var all16 on (k_j ^ x_a, x_b, x_c, x_d) — 46.36 TRILLION constraints!
    let (s2, w2) = solve_target(
        "xor_all16_k_xor_x_triple_coord",
        &pool,
        320,
        256u128 * 512u128 * 22_108_160u128 * 16u128,
        cfg.threads,
        scan_xor16_exact,
        covers_xor16,
    );
    print_target(&s2, Some("Breaks L_mix in full B_2 past 513!"));
    if let Some(dir) = &cfg.out_dir {
        write_witness_json(&format!("{dir}/setcover_2_xor_all16.json"), &s2, &pool, &w2).unwrap();
    }
    targets.push(s2);

    // Bonus: non-affinity of all 32,640 output pairs k_j1 ^ k_j2 on 560 well-spread distinct-(x,y) points!
    let n_elig = pool.eligible_tree_idx.len();
    let mut aff_subset: Vec<usize> = Vec::with_capacity(560);
    let mut used_x: HashSet<U256> = HashSet::with_capacity(1024);
    let mut used_y: HashSet<U256> = HashSet::with_capacity(1024);
    for step in 0..n_elig {
        let cand = (step * 7) % n_elig;
        let pt = pool.tree_points[pool.eligible_tree_idx[cand]];
        if used_x.contains(&pt.x) || used_y.contains(&pt.y) {
            continue;
        }
        used_x.insert(pt.x);
        used_y.insert(pt.y);
        aff_subset.push(cand);
        if aff_subset.len() == 560 {
            break;
        }
    }
    let (pair_non_affine_rank, pair_affine_collisions) =
        verify_pair_outputs_non_affine(&pool, &aff_subset);
    println!(
        "  [Bonus full-B_2] Pair-output GF(2) non-affinity on {} pts: X-rank={}/513, affine (k_j1^k_j2) pairs={}/32640",
        aff_subset.len(),
        pair_non_affine_rank,
        pair_affine_collisions
    );

    // Target 3: 5-var all32 on (k_j, x_a, x_b, x_c, x_d) — 23.18 TRILLION constraints!
    if cfg.run_5var {
        let (s3, w3) = solve_target(
            "all32_output_quad_coord",
            &pool,
            720,
            256u128 * 2_829_877_120u128 * 32u128,
            cfg.threads,
            scan_all32_exact,
            covers_32,
        );
        print_target(&s3, Some("Eliminates E_22 & pushes U_2 + depth-5!"));
        if let Some(dir) = &cfg.out_dir {
            write_witness_json(&format!("{dir}/setcover_3_all32_k_xxxx.json"), &s3, &pool, &w3).unwrap();
        }
        targets.push(s3);
    }

    // Target 4: GLV Monotonicity Multi-Triple Pack (exhaustive 2-state borrow automaton over ALL 2^256!)
    let t_glv = Instant::now();
    let (triples, u32_y_cands, total_y_cands) = mine_glv_triples(0, cfg.threads);
    let small_u32_count = triples
        .iter()
        .take_while(|t| t.y.0[1] == 0 && t.y.0[2] == 0 && t.y.0[3] == 0 && t.y.0[0] < (1u64 << 32))
        .count();
    let (small_union_sel, small_union_missed) =
        cover_glv_pairs(&triples[..small_u32_count], false, cfg.threads);
    let (union_sel, union_missed) = cover_glv_pairs(&triples, false, cfg.threads);
    assert_eq!(union_missed, 0, "GLV union pair cover must be 100% exact");
    let (all3_single_sel, all3_single_missed) = cover_glv_single_all3(&triples, cfg.threads);
    assert_eq!(all3_single_missed, 0, "GLV all-3 single-bit cover must be 100% exact");
    let (all3_pairs_sel, all3_pairs_missed) = cover_glv_pairs(&triples, true, cfg.threads);
    let glv_ms = t_glv.elapsed().as_secs_f64() * 1000.0;

    println!(
        "  [Target 4: GLV Monotonicity Multi-Triples] Exact 2-state automaton: {} y<2^32 ({} total in [1,p)) with y<=_bit p-y => {} small-u32 triples ({} total 256-bit triples, min y={}) in {:.1}ms:",
        u32_y_cands,
        total_y_cands,
        small_u32_count,
        triples.len(),
        triples.first().map(|t| t.y.0[0]).unwrap_or(0),
        glv_ms
    );
    println!(
        "    - Small y<2^32 ONLY union-of-3 2-bit (x_a, x_b) cover: |T| = {} triples ({} pts, missed={}/130560)",
        small_union_sel.len(),
        small_union_sel.len() * 3,
        small_union_missed
    );
    println!(
        "    - Full 256-bit union-of-3 2-bit (x_a, x_b) 100% cover: |T| = {} triples ({} pts, missed={})",
        union_sel.len(),
        union_sel.len() * 3,
        union_missed
    );
    println!(
        "    - ALL-3-conjugates simultaneous 1-bit x_a 100% cover: |T| = {} triples (missed={})",
        all3_single_sel.len(),
        all3_single_missed
    );
    println!(
        "    - ALL-3-conjugates simultaneous 2-bit (x_a, x_b) cover: |T| = {} triples (missed={}/130560)",
        all3_pairs_sel.len(),
        all3_pairs_missed
    );
    if let Some(dir) = &cfg.out_dir {
        write_glv_json(
            &format!("{dir}/setcover_4_glv_triples.json"),
            u32_y_cands,
            total_y_cands,
            small_u32_count,
            &triples,
            &small_union_sel,
            &union_sel,
            &all3_single_sel,
            &all3_pairs_sel,
            all3_pairs_missed,
        )
        .unwrap();
    }

    EcSetCoverReport {
        pool_size: pool.eligible_tree_idx.len(),
        pool_build_ms,
        pool_verified,
        targets,
        glv_mined: triples.len(),
        glv_union_pairs_triples: union_sel.len(),
        glv_all3_single_triples: all3_single_sel.len(),
        glv_all3_pairs_triples: all3_pairs_sel.len(),
        glv_all3_pairs_missed: all3_pairs_missed,
        glv_ms,
        pair_non_affine_rank,
        pair_affine_collisions,
    }
}

fn print_target(s: &SetCoverSummary, note: Option<&str>) {
    println!(
        "  [{}] |W| = {} pts, pruned_tree = {} nodes (depth {}, verified={}), uncovered = {}/{} ({:.2}s){}",
        s.name,
        s.witness_count,
        s.pruned_tree_size,
        s.pruned_tree_depth,
        s.tree_verified,
        s.uncovered_after,
        s.total_constraints,
        s.runtime_ms / 1000.0,
        note.map(|n| format!("  // {}", n)).unwrap_or_default()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_transpose_32x32() {
        let mut orig = [0u32; 32];
        for r in 0..32 {
            orig[r] = (r as u32).wrapping_mul(0x9E37_79B9) ^ 0xA5A5_5A5A;
        }
        let mut mat = orig;
        transpose_32x32(&mut mat);
        for r in 0..32 {
            for c in 0..32 {
                let b_orig = (orig[r] >> c) & 1;
                let b_tr = (mat[c] >> r) & 1;
                assert_eq!(b_orig, b_tr);
            }
        }
    }

    #[test]
    fn test_pool_and_glv_small() {
        let pool = build_candidate_pool(256);
        assert_eq!(pool.eligible_tree_idx.len(), 256);
        assert!(verify_witness_tree(&pool.tree_points, &pool.tree_steps));
        for &idx in &pool.eligible_tree_idx {
            assert!(pool.tree_points[idx].k.in_unique_range());
        }
        let (triples, u32_cands, total_cands) = mine_glv_triples(40, 4);
        assert_eq!(triples.len(), 40);
        assert!(u32_cands >= 100 && total_cands > 10_000);
        // Check y = 48 (ConcreteCircuitPush6.lean's `x48P6`) is in the mined set!
        assert!(triples.iter().any(|t| t.y == U256::from_u64(48)));
        for tr in &triples {
            assert!(tr.y.bit_le(P.wrapping_sub(tr.y)));
            let y2 = tr.y.sqr_mod_p();
            for &x in &tr.xs {
                assert_eq!(x.sqr_mod_p().mul_mod_p(x).add_mod_p(U256::SEVEN), y2);
            }
        }
    }
}
