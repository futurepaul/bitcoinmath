module

public import RhoFloor.Secp256k1
public import RhoFloor.AIGenericFloor

/-!
# Generic & Preprocessing Upper Bounds (Ceilings) on Bitcoin's `secp256k1`

This module closes the **generic & auxiliary-input generic group vise from ABOVE**, proving
matching constructive upper bounds (algorithms inside the exact same `AIGenericAdversary` model
used in `RhoFloor.AIGenericFloor`):

1. **Zero-Advice Baby-Step Giant-Step Ceiling (`bsgsAdversary`, `bsgs_exact_wins`,
   `secp256k1_bsgs_ceiling`):**
   * For any `N ≥ 1` and `m ≥ 1` with `N ≤ m * m`, there exists an explicit `AIGenericAdversary`
     with **`S = 0` advice bits** and **`T = m + m` online queries** that solves **100%** of all
     `(σ, x)` pairs (`aiTotalWinCount = Fintype.card (ZMod N ≃ L) * N`).
   * On Bitcoin's `secp256k1`: `m = 2 ^ 128`, `S = 0`, `T = 2 ^ 129`, 100% win rate — pinning
     `GenericFloor`'s `> 2 ^ 127` lower floor from above within a factor of 4.

2. **Bernstein–Lange / Hellman Chain-Merge Preprocessing Ceiling (`chainMergeAdversary`,
   `bernstein_lange_chain_merge_ceiling`, `secp256k1_bernstein_lange_ceiling`):**
   * For any `N ≥ 1`, any `K, T ≥ 1` with `40 * K * T ^ 2 ≤ N`, and any advice budget `S`
     capable of storing `K` endpoint pairs `(σ(e_i), e_i)` (`N ^ (2 * K) ≤ 2 ^ S`), there exists
     an explicit `AIGenericAdversary N L S (2 * T)` achieving
     $$2 \cdot \mathrm{aiTotalWinCount} \ge K \cdot T ^ 2 \cdot |(\mathrm{ZMod}\ N \simeq L)|,$$
     i.e., success probability **$\Pr_{\sigma, x}[\mathrm{win}] \ge \frac{K T^2}{2 N}$**!
   * Instantiated directly on Bitcoin's `secp256k1` with **balanced** `S = T_online = 2 ^ 87`
     (`K = 2 ^ 78` stored endpoints, `T = 2 ^ 86`, `2 * T = 2 ^ 87` online steps), achieving
     unconditional constant success probability **`≥ 1 / 129`** (`129 * aiTotalWinCount ≥ n! * n`),
     pinning `AIGenericFloor`'s matched-probability `> 2 ^ 81` (`Pr ≥ 1/129`, and `> 2 ^ 83` at
     `Pr ≥ 1/2`) preprocessing floor from above and sealing the `n^(1/3)` AI-GGM exponent from both
     sides! (Note: this is an AI-GGM / RAM preprocessing ceiling, NOT a single-instance
     combinational DAG `BoolCircuit` size ceiling.)
-/

@[expose] public section

namespace RhoFloor.CircuitCeilings

open RhoFloor.Secp256k1
open RhoFloor.AIGenericFloor

/-! ## 1. Baby-Step Giant-Step (BSGS) Zero-Advice Ceiling (`S = 0`, `100%` win) -/

section BSGS

variable (N : ℕ) [NeZero N] (L : Type) [DecidableEq L]

/-- Giant-step search phase of BSGS: performs `rem` queries of `x - (q + r) * m`, checking each
returned label against the pre-built baby-step `table : List (L × ℕ)`. -/
def bsgsGiantSteps (m : ℕ) (table : List (L × ℕ)) (q : ℕ) (best : ZMod N) :
    ∀ {k : ℕ}, 1 < k → (rem : ℕ) → GenericTree N L (ZMod N) k rem
  | _, _, 0 => .done best
  | k, hk, rem + 1 =>
      .step (-((q * m : ℕ) : ZMod N)) (Pi.single ⟨1, hk⟩ 1) fun ℓ =>
        let best' :=
          match table.find? fun p => decide (p.1 = ℓ) with
          | some (_, i) => ((q * m + i : ℕ) : ZMod N)
          | none => best
        bsgsGiantSteps m table (q + 1) best' (k := k + 1) (by omega) rem

/-- Baby-step table-building phase of BSGS (`rem_baby` queries for `0, 1, ..., rem_baby - 1`),
followed directly by `m` giant steps (total `m + rem_baby` queries, zero `cast`s). -/
def bsgsBabySteps (m : ℕ) (i : ℕ) (table : List (L × ℕ)) :
    ∀ {k : ℕ}, 1 < k → (rem_baby : ℕ) → GenericTree N L (ZMod N) k (m + rem_baby)
  | _, hk, 0 => bsgsGiantSteps N L m table 0 0 hk m
  | k, hk, rem_baby + 1 =>
      .step ((i : ℕ) : ZMod N) 0 fun ℓ =>
        bsgsBabySteps m (i + 1) ((ℓ, i) :: table) (k := k + 1) (by omega) rem_baby

/-- Explicit zero-advice (`S = 0`), `m + m`-query BSGS generic adversary over `ZMod N`. -/
def bsgsAdversary (m : ℕ) : AIGenericAdversary N L 0 (m + m) where
  preprocess _ := ⟨0, by decide⟩
  online _ _ _ := bsgsBabySteps N L m 0 [] (by decide) m

omit [NeZero N] in
private theorem eval_single_one {k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N) :
    ∑ j : Fin k, (Pi.single ⟨1, hk⟩ (1 : ZMod N) : Fin k → ZMod N) j * vals j = vals ⟨1, hk⟩ := by
  have hterm : ∀ j : Fin k,
      (Pi.single ⟨1, hk⟩ (1 : ZMod N) : Fin k → ZMod N) j * vals j =
        if j = ⟨1, hk⟩ then vals ⟨1, hk⟩ else 0 := by
    intro j
    by_cases hj : j = ⟨1, hk⟩
    · subst hj; simp [Pi.single_eq_same]
    · simp [hj]
  simp_rw [hterm]
  simp

omit [NeZero N] in
private theorem bsgsGiantSteps_preserve_x {m : ℕ} (σ : ZMod N ≃ L) (x : ZMod N)
    (table : List (L × ℕ)) (hsound : ∀ p ∈ table, p.1 = σ (p.2 : ZMod N)) :
    ∀ {rem q k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N),
      vals ⟨1, hk⟩ = x →
      (bsgsGiantSteps N L m table q x hk rem).run σ vals = x
  | 0, _, _, _, _, _ => rfl
  | rem + 1, q, k, hk, vals, hvals => by
      simp only [bsgsGiantSteps, GenericTree.run, eval_single_one N hk vals, hvals]
      have hbest' :
          (match table.find? fun p => decide (p.1 = σ (-((q * m : ℕ) : ZMod N) + x)) with
          | some (_, i) => ((q * m + i : ℕ) : ZMod N)
          | none => x) = x := by
        cases hfind : table.find? fun p => decide (p.1 = σ (-((q * m : ℕ) : ZMod N) + x)) with
        | none => rfl
        | some p =>
          rcases p with ⟨ℓ, i⟩
          have hmem : (ℓ, i) ∈ table := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          have hℓeq : ℓ = σ (-((q * m : ℕ) : ZMod N) + x) := of_decide_eq_true hpred
          have hσeq : σ (i : ZMod N) = σ (-((q * m : ℕ) : ZMod N) + x) :=
            (hsound (ℓ, i) hmem).symm.trans hℓeq
          have heq := σ.injective hσeq
          push_cast at heq ⊢
          linear_combination heq
      rw [hbest']
      apply bsgsGiantSteps_preserve_x σ x table hsound (by omega)
      have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
      rw [h1, Fin.snoc_castSucc, hvals]

omit [NeZero N] in
private theorem bsgsGiantSteps_finds_x {m : ℕ} (σ : ZMod N ≃ L) (x : ZMod N)
    (table : List (L × ℕ)) (hsound : ∀ p ∈ table, p.1 = σ (p.2 : ZMod N)) :
    ∀ {rem q k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N) (best : ZMod N),
      vals ⟨1, hk⟩ = x →
      (∃ (q' i : ℕ), q ≤ q' ∧ q' < q + rem ∧ (σ (i : ZMod N), i) ∈ table ∧
        x = ((q' * m + i : ℕ) : ZMod N)) →
      (bsgsGiantSteps N L m table q best hk rem).run σ vals = x
  | 0, q, _, _, _, _, _, ⟨q', _, hle, hlt, _, _⟩ => by omega
  | rem + 1, q, k, hk, vals, best, hvals, ⟨q', i, hle, hlt, hmem, hx⟩ => by
      simp only [bsgsGiantSteps, GenericTree.run, eval_single_one N hk vals, hvals]
      have hsnoc : (Fin.snoc vals (-((q * m : ℕ) : ZMod N) + x) : Fin (k + 1) → ZMod N) ⟨1, by omega⟩ = x := by
        have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
        rw [h1, Fin.snoc_castSucc, hvals]
      by_cases hqq' : q' = q
      · subst hqq'
        have hsub : -((q' * m : ℕ) : ZMod N) + x = (i : ZMod N) := by
          rw [hx]; push_cast; ring
        have hex : ∃ p ∈ table, decide (p.1 = σ (-((q' * m : ℕ) : ZMod N) + x)) = true :=
          ⟨(σ (i : ZMod N), i), hmem, by rw [hsub]; simp⟩
        obtain ⟨⟨ℓ, j⟩, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        rw [hfind]
        have hmem' : (ℓ, j) ∈ table := List.mem_of_find?_eq_some hfind
        have hpred0 := List.find?_some hfind
        dsimp only at hpred0
        have hℓeq : ℓ = σ (-((q' * m : ℕ) : ZMod N) + x) := of_decide_eq_true hpred0
        have heq := σ.injective ((hsound (ℓ, j) hmem').symm.trans hℓeq)
        have hval : ((q' * m + j : ℕ) : ZMod N) = x := by
          push_cast at heq ⊢; linear_combination heq
        dsimp only
        rw [hval]
        exact bsgsGiantSteps_preserve_x N L σ x table hsound (by omega) _ hsnoc
      · apply bsgsGiantSteps_finds_x σ x table hsound (by omega) _ _ hsnoc
        exact ⟨q', i, by omega, by omega, hmem, hx⟩

omit [NeZero N] in
private theorem bsgsBabySteps_finds_x {m : ℕ} (σ : ZMod N ≃ L) (x : ZMod N) :
    ∀ {rem_baby i k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N) (table : List (L × ℕ)),
      vals ⟨1, hk⟩ = x →
      (∀ p ∈ table, p.1 = σ (p.2 : ZMod N)) →
      (∀ j < i, (σ (j : ZMod N), j) ∈ table) →
      (∃ q' r', q' < m ∧ r' < i + rem_baby ∧ x = ((q' * m + r' : ℕ) : ZMod N)) →
      (bsgsBabySteps N L m i table hk rem_baby).run σ vals = x
  | 0, i, k, hk, vals, table, hvals, hsound, hcomp, ⟨q', r', hq', hr', hx⟩ => by
      dsimp only [bsgsBabySteps]
      apply bsgsGiantSteps_finds_x N L σ x table hsound hk vals 0 hvals
      exact ⟨q', r', Nat.zero_le _, by omega, hcomp r' (by omega), hx⟩
  | rem_baby + 1, i, k, hk, vals, table, hvals, hsound, hcomp, ⟨q', r', hq', hr', hx⟩ => by
      simp only [bsgsBabySteps, GenericTree.run, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      have hsnoc : (Fin.snoc vals (i : ZMod N) : Fin (k + 1) → ZMod N) ⟨1, by omega⟩ = x := by
        have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
        rw [h1, Fin.snoc_castSucc, hvals]
      apply bsgsBabySteps_finds_x σ x (by omega) _ ((σ (i : ZMod N), i) :: table) hsnoc
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hsound p hp'
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcomp j (by omega))
      · exact ⟨q', r', hq', by omega, hx⟩

/-- **Exact BSGS Correctness:** whenever `1 ≤ m` and `N ≤ m * m`, `bsgsAdversary N L m` recovers
**every** secret key `x : ZMod N` under **every** group encoding `σ : ZMod N ≃ L`. -/
theorem bsgs_runOnline_eq {m : ℕ} (hm : 1 ≤ m) (hN : N ≤ m * m)
    (σ : ZMod N ≃ L) (x : ZMod N) :
    runOnline (bsgsAdversary N L m) ⟨0, by decide⟩ σ x = x := by
  unfold runOnline bsgsAdversary
  dsimp only
  apply bsgsBabySteps_finds_x N L σ x (by decide) ![1, x] [] rfl
  · intro p hp; simp at hp
  · intro j hj; omega
  · refine ⟨x.val / m, x.val % m, ?_, ?_, ?_⟩
    · have hlt : x.val < m * m := lt_of_lt_of_le (ZMod.val_lt x) hN
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt
    · simp only [Nat.zero_add]
      exact Nat.mod_lt x.val (by omega)
    · rw [mul_comm (x.val / m) m, Nat.div_add_mod x.val m, ZMod.natCast_zmod_val]

/-- **BSGS 100% Exact Win Count:** `bsgsAdversary N L m` achieves `aiTotalWinCount = |S_N| * N`
with `S = 0` advice bits and `T = m + m` online queries. -/
theorem bsgs_exact_wins [Fintype L] {m : ℕ} (hm : 1 ≤ m) (hN : N ≤ m * m) :
    aiTotalWinCount (bsgsAdversary N L m) = Fintype.card (ZMod N ≃ L) * N := by
  unfold aiTotalWinCount onlineWinCount
  have heach : ∀ σ : ZMod N ≃ L,
      (open Classical in
        (Finset.univ.filter fun x : ZMod N =>
          runOnline (bsgsAdversary N L m) ((bsgsAdversary N L m).preprocess σ) σ x = x).card) = N := by
    intro σ
    have hpre : (bsgsAdversary N L m).preprocess σ = ⟨0, by decide⟩ := rfl
    have hfilt : (open Classical in
        Finset.univ.filter fun x : ZMod N =>
          runOnline (bsgsAdversary N L m) ((bsgsAdversary N L m).preprocess σ) σ x = x) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hpre]
      exact bsgs_runOnline_eq N L hm hN σ x
    rw [hfilt, Finset.card_univ, ZMod.card]
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end BSGS

/-- **Bitcoin `secp256k1` Zero-Advice BSGS Ceiling:**
There exists an explicit zero-advice (`S = 0`) generic algorithm making `2 ^ 129` group queries
that breaks **100%** of all `(σ, x)` instances on Bitcoin's `secp256k1` — sealing `GenericFloor`'s
`> 2 ^ 127` lower floor from above within a factor of 4. -/
theorem secp256k1_bsgs_ceiling (L : Type) [Fintype L] [DecidableEq L] :
    ∃ A : AIGenericAdversary Secp256k1.n L 0 (2 ^ 129),
      aiTotalWinCount A = Fintype.card (ZMod Secp256k1.n ≃ L) * Secp256k1.n := by
  have heq : 2 ^ 128 + 2 ^ 128 = 2 ^ 129 := by decide
  refine ⟨heq ▸ bsgsAdversary Secp256k1.n L (2 ^ 128), ?_⟩
  cases heq
  exact bsgs_exact_wins Secp256k1.n L (by decide) (by decide)

/-! ## 2. Bernstein–Lange / Hellman Chain-Merge Preprocessing Ceiling (`Ω(K * T² / N)`) -/

section ChainMerge

variable (N : ℕ) [NeZero N]

/-- Deterministic pseudorandom walk `f_π(z) = z + π(z)` driven by a permutation `π` of `ZMod N`. -/
def walkStep (π : Equiv.Perm (ZMod N)) (z : ZMod N) : ZMod N :=
  z + π z

/-- `t`-step iterate of `walkStep π` starting at `z`. -/
def walkIter (π : Equiv.Perm (ZMod N)) (z : ZMod N) : ℕ → ZMod N
  | 0 => z
  | t + 1 => walkStep N π (walkIter π z t)

omit [NeZero N] in
private theorem walkIter_add (π : Equiv.Perm (ZMod N)) (z : ZMod N) (a b : ℕ) :
    walkIter N π z (a + b) = walkIter N π (walkIter N π z a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ, walkIter, ih, walkIter]

omit [NeZero N] in
/-- If a deterministic walk repeats a point (`walkIter u = walkIter v` with `u < v`), then every
later step `m ≥ u` stays inside the finite cycle `{walkIter j | u ≤ j < v}`. -/
private theorem walkIter_mem_cycle_of_eq (π : Equiv.Perm (ZMod N)) (z : ZMod N)
    {u v : ℕ} (huv : u < v) (heq : walkIter N π z u = walkIter N π z v) :
    ∀ m : ℕ, u ≤ m → ∃ j, u ≤ j ∧ j < v ∧ walkIter N π z m = walkIter N π z j := by
  intro m hm
  have hper : ∀ d : ℕ, walkIter N π z (u + d) = walkIter N π z (v + d) := by
    intro d
    induction d with
    | zero => simpa using heq
    | succ d ih =>
        rw [Nat.add_succ, Nat.add_succ, walkIter, walkIter, ih]
  have hmod : ∀ d : ℕ, ∃ j, u ≤ j ∧ j < v ∧ walkIter N π z (u + d) = walkIter N π z j := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hlt : d < v - u
      · exact ⟨u + d, by omega, by omega, rfl⟩
      · have hstep : walkIter N π z (u + d) = walkIter N π z (u + (d - (v - u))) := by
          have h1 : u + d = v + (d - (v - u)) := by omega
          rw [h1, ← hper (d - (v - u))]
        obtain ⟨j, hj1, hj2, hj3⟩ := ih (d - (v - u)) (by omega)
        exact ⟨j, hj1, hj2, hstep.trans hj3⟩
  have hm' : m = u + (m - u) := by omega
  rw [hm']
  exact hmod (m - u)

/-- Online walk decision tree of length `rem`: starting from `(curLabel, delta)` with `σ(x + delta) = curLabel`,
checks the precomputed endpoint table `table : Fin K → L × ZMod N` at every step `0, ..., rem`, and
steps via `delta' = delta + h curLabel`. -/
def chainMergeWalk {L : Type} [DecidableEq L] {K : ℕ} (h : L ≃ ZMod N)
    (table : Fin K → L × ZMod N) (curLabel : L) (delta best : ZMod N) :
    ∀ {k : ℕ}, 1 < k → (rem : ℕ) → GenericTree N L (ZMod N) k rem
  | _, _, 0 =>
      let best' :=
        match (List.finRange K).find? fun i : Fin K => decide ((table i).1 = curLabel) with
        | some i => (table i).2 - delta
        | none => best
      .done best'
  | k, hk, rem + 1 =>
      let best' :=
        match (List.finRange K).find? fun i : Fin K => decide ((table i).1 = curLabel) with
        | some i => (table i).2 - delta
        | none => best
      let delta' := delta + h curLabel
      .step delta' (Pi.single ⟨1, hk⟩ 1) fun nextLabel =>
        chainMergeWalk h table nextLabel delta' best' (k := k + 1) (by omega) rem

omit [NeZero N] in
private theorem chainMergeWalk_preserve_x {L : Type} [DecidableEq L] {K : ℕ}
    (h : L ≃ ZMod N) (σ : ZMod N ≃ L) (x : ZMod N) (table : Fin K → L × ZMod N)
    (hsound : ∀ i : Fin K, (table i).1 = σ (table i).2) :
    ∀ {rem k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N) (delta : ZMod N),
      vals ⟨1, hk⟩ = x →
      (chainMergeWalk N h table (σ (x + delta)) delta x hk rem).run σ vals = x := by
  intro rem
  induction rem with
  | zero =>
      intro k hk vals delta _
      simp only [chainMergeWalk, GenericTree.run]
      cases hfind : (List.finRange K).find? fun i : Fin K => decide ((table i).1 = σ (x + delta)) with
      | none => rfl
      | some i =>
        have hpred0 := List.find?_some hfind
        have hpred : (table i).1 = σ (x + delta) := of_decide_eq_true hpred0
        have heq := σ.injective ((hsound i).symm.trans hpred)
        dsimp only; rw [heq]; ring
  | succ rem ih =>
      intro k hk vals delta hvals
      simp only [chainMergeWalk, GenericTree.run, eval_single_one N hk vals, hvals]
      have hbest' :
          (match (List.finRange K).find? fun i : Fin K => decide ((table i).1 = σ (x + delta)) with
          | some i => (table i).2 - delta
          | none => x) = x := by
        cases hfind : (List.finRange K).find? fun i : Fin K => decide ((table i).1 = σ (x + delta)) with
        | none => rfl
        | some i =>
          have hpred0 := List.find?_some hfind
          have hpred : (table i).1 = σ (x + delta) := of_decide_eq_true hpred0
          have heq := σ.injective ((hsound i).symm.trans hpred)
          dsimp only; rw [heq]; ring
      rw [hbest']
      have harg : delta + h (σ (x + delta)) + x = x + (delta + h (σ (x + delta))) := by ring
      rw [harg]
      apply ih (by omega)
      have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
      rw [h1, Fin.snoc_castSucc, hvals]

omit [NeZero N] in
private theorem chainMergeWalk_finds_x {L : Type} [DecidableEq L] {K : ℕ}
    (h : L ≃ ZMod N) (σ : ZMod N ≃ L) (x : ZMod N) (table : Fin K → L × ZMod N)
    (hsound : ∀ i : Fin K, (table i).1 = σ (table i).2) :
    ∀ {rem k : ℕ} (hk : 1 < k) (vals : Fin k → ZMod N) (delta best : ZMod N),
      vals ⟨1, hk⟩ = x →
      (∃ r' ≤ rem, ∃ i : Fin K, walkIter N (σ.trans h) (x + delta) r' = (table i).2) →
      (chainMergeWalk N h table (σ (x + delta)) delta best hk rem).run σ vals = x := by
  intro rem
  induction rem with
  | zero =>
      intro k hk vals delta best _ ⟨r', hr', i, hit⟩
      have hr0 : r' = 0 := by omega
      subst hr0
      simp only [walkIter] at hit
      simp only [chainMergeWalk, GenericTree.run]
      have hex : ∃ j ∈ List.finRange K, decide ((table j).1 = σ (x + delta)) = true :=
        ⟨i, List.mem_finRange i, by rw [hsound i, hit]; simp⟩
      obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      rw [hfind]
      have hpred0 := List.find?_some hfind
      have hpred : (table j).1 = σ (x + delta) := of_decide_eq_true hpred0
      have heq := σ.injective ((hsound j).symm.trans hpred)
      dsimp only; rw [heq]; ring
  | succ rem ih =>
      intro k hk vals delta best hvals ⟨r', hr', i, hit⟩
      simp only [chainMergeWalk, GenericTree.run, eval_single_one N hk vals, hvals]
      have harg : delta + h (σ (x + delta)) + x = x + (delta + h (σ (x + delta))) := by ring
      rw [harg]
      have hsnoc : (Fin.snoc vals (x + (delta + h (σ (x + delta)))) : Fin (k + 1) → ZMod N)
          ⟨1, by omega⟩ = x := by
        have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
        rw [h1, Fin.snoc_castSucc, hvals]
      cases r' with
      | zero =>
          simp only [walkIter] at hit
          have hex : ∃ j ∈ List.finRange K, decide ((table j).1 = σ (x + delta)) = true :=
            ⟨i, List.mem_finRange i, by rw [hsound i, hit]; simp⟩
          obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
          rw [hfind]
          have hpred0 := List.find?_some hfind
          have hpred : (table j).1 = σ (x + delta) := of_decide_eq_true hpred0
          have heq := σ.injective ((hsound j).symm.trans hpred)
          have hval : (table j).2 - delta = x := by rw [heq]; ring
          dsimp only; rw [hval]
          exact chainMergeWalk_preserve_x N h σ x table hsound (by omega) _ _ hsnoc
      | succ s =>
          apply ih (by omega) _ _ _ hsnoc
          refine ⟨s, by omega, i, ?_⟩
          have hstep : walkIter N (σ.trans h) (x + delta) (1 + s) =
              walkIter N (σ.trans h) (x + (delta + h (σ (x + delta)))) s := by
            rw [walkIter_add]
            congr 1
            simp only [walkIter, walkStep, Equiv.trans_apply]
            ring
          rw [Nat.add_comm 1 s] at hstep
          exact hstep.symm.trans hit

/-- Explicit **Bernstein–Lange / Hellman Chain-Merge AI-GGM Adversary** storing `K` endpoint
pairs `(σ(e_i), e_i)` (`e_i = f_σ^[T](i)`) in `S` advice bits (`N ^ (2 * K) ≤ 2 ^ S`) and making
`2 * T` online group queries. -/
noncomputable def chainMergeAdversary {L : Type} [Fintype L] [DecidableEq L]
    (hL : Fintype.card L = N) (K T S : ℕ) (hS : N ^ (2 * K) ≤ 2 ^ S) :
    AIGenericAdversary N L S (2 * T) :=
  let h : L ≃ ZMod N :=
    (Fintype.equivFinOfCardEq hL).trans (ZMod.finEquiv N).toEquiv
  let eTbl : (Fin K → L × ZMod N) ≃ Fin (Fintype.card (Fin K → L × ZMod N)) :=
    Fintype.equivFin (Fin K → L × ZMod N)
  have hcard : Fintype.card (Fin K → L × ZMod N) = N ^ (2 * K) := by
    rw [Fintype.card_fun, Fintype.card_prod, hL, ZMod.card, Fintype.card_fin,
      ← pow_two, ← pow_mul]
  let enc : (Fin K → L × ZMod N) → Fin (2 ^ S) := fun tbl =>
    ⟨(eTbl tbl).val, lt_of_lt_of_le (by rw [← hcard]; exact (eTbl tbl).isLt) hS⟩
  let dec : Fin (2 ^ S) → (Fin K → L × ZMod N) := fun a =>
    if ha : a.val < Fintype.card (Fin K → L × ZMod N) then
      eTbl.symm ⟨a.val, ha⟩
    else
      fun _ => (h.symm 0, 0)
  { preprocess := fun σ =>
      enc fun i : Fin K =>
        let e := walkIter N (σ.trans h) (i.val : ZMod N) T
        (σ e, e)
    online := fun a _ ℓx =>
      chainMergeWalk N h (dec a) ℓx 0 0 (by decide) (2 * T) }

/-- Sufficient hitting condition for `chainMergeAdversary` to solve `x` under `σ`:
whenever `walkIter (σ.trans h) x j = walkIter (σ.trans h) i t` for some `i < K`, `t < T`, `j < T`,
the online adversary recovers `x` with 100% certainty. -/
private theorem chainMergeAdversary_wins_of_hit {L : Type} [Fintype L] [DecidableEq L]
    (hL : Fintype.card L = N) (K T S : ℕ) (hS : N ^ (2 * K) ≤ 2 ^ S)
    (σ : ZMod N ≃ L) (x : ZMod N) :
    let h : L ≃ ZMod N := (Fintype.equivFinOfCardEq hL).trans (ZMod.finEquiv N).toEquiv
    (∃ (i : Fin K) (t j : ℕ), t < T ∧ j < T ∧
      walkIter N (σ.trans h) x j = walkIter N (σ.trans h) (i.val : ZMod N) t) →
    runOnline (chainMergeAdversary N hL K T S hS)
      ((chainMergeAdversary N hL K T S hS).preprocess σ) σ x = x := by
  intro h ⟨i, t, j, ht, hj, hhit⟩
  unfold runOnline chainMergeAdversary
  dsimp only
  set eTbl := Fintype.equivFin (Fin K → L × ZMod N)
  set tbl : Fin K → L × ZMod N := fun i' =>
    let e := walkIter N (σ.trans h) (i'.val : ZMod N) T
    (σ e, e)
  have hdec : (if ha : (eTbl tbl).val < Fintype.card (Fin K → L × ZMod N) then
      eTbl.symm ⟨(eTbl tbl).val, ha⟩ else fun _ => (h.symm 0, 0)) = tbl := by
    simp only [(eTbl tbl).isLt, ↓reduceDIte]
    exact eTbl.symm_apply_apply tbl
  rw [hdec]
  have harg : σ x = σ (x + 0) := by simp
  rw [harg]
  apply chainMergeWalk_finds_x N h σ x tbl (fun _ => rfl) (by decide) ![1, x] 0 0 rfl
  refine ⟨j + (T - t), by omega, i, ?_⟩
  rw [add_zero, walkIter_add, hhit, ← walkIter_add, Nat.add_sub_of_le (le_of_lt ht)]

/-! ### Exact Finite-Counting Engine on `Equiv.Perm (ZMod N)` -/

/-- Exact number of permutations `π : Equiv.Perm (ZMod N)` extending a partial injection
`τ : ZMod N → ZMod N` on a domain `Q : Finset (ZMod N)` is `(N - Q.card)!`. -/
private theorem card_perm_extending (Q : Finset (ZMod N)) (τ : ZMod N → ZMod N)
    (hinj : Set.InjOn τ Q) :
    (Finset.univ.filter fun π : Equiv.Perm (ZMod N) => ∀ q ∈ Q, π q = τ q).card =
      (N - Q.card).factorial := by
  classical
  let R : Finset (ZMod N) := Q.image τ
  have hRcard : R.card = Q.card := Finset.card_image_of_injOn hinj
  let Qc : Finset (ZMod N) := Qᶜ
  let Rc : Finset (ZMod N) := Rᶜ
  have hQc_card : Fintype.card {x : ZMod N // x ∈ Qc} = N - Q.card := by
    rw [Fintype.card_coe, Finset.card_compl, ZMod.card]
  have hRc_card : Fintype.card {x : ZMod N // x ∈ Rc} = N - Q.card := by
    rw [Fintype.card_coe, Finset.card_compl, ZMod.card, hRcard]
  -- Explicit bijection between `{π | ∀ q ∈ Q, π q = τ q}` and `({x // x ∈ Qc} ≃ {x // x ∈ Rc})`.
  let hτ_equiv : {x : ZMod N // x ∈ Q} ≃ {y : ZMod N // y ∈ R} :=
    Equiv.ofBijective (fun x => ⟨τ x.1, Finset.mem_image_of_mem τ x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val h)),
       fun y => by
         rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let toRest : {π : Equiv.Perm (ZMod N) // ∀ q ∈ Q, π q = τ q} →
      ({x : ZMod N // x ∈ Qc} ≃ {y : ZMod N // y ∈ Rc}) := fun ⟨π, hπ⟩ =>
    { toFun := fun x => ⟨π x.1, by
        simp only [Rc, Finset.mem_compl, R, Finset.mem_image]
        rintro ⟨q, hq, hqeq⟩
        have hxQ : π x.1 = π q := by rw [hπ q hq]; exact hqeq.symm
        have := π.injective hxQ
        have hnotQ : x.1 ∉ Q := Finset.mem_compl.mp x.2
        exact hnotQ (this ▸ hq)⟩
      invFun := fun y => ⟨π.symm y.1, by
        simp only [Qc, Finset.mem_compl]
        intro hq
        have hyR : y.1 ∈ R := by
          rw [← π.apply_symm_apply y.1, hπ (π.symm y.1) hq]
          exact Finset.mem_image_of_mem τ hq
        exact (Finset.mem_compl.mp y.2) hyR⟩
      left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
  let fromRest : ({x : ZMod N // x ∈ Qc} ≃ {y : ZMod N // y ∈ Rc}) →
      {π : Equiv.Perm (ZMod N) // ∀ q ∈ Q, π q = τ q} := fun e =>
    let π : Equiv.Perm (ZMod N) :=
      { toFun := fun z =>
          if hz : z ∈ Q then τ z else (e ⟨z, Finset.mem_compl.mpr hz⟩).1
        invFun := fun w =>
          if hw : w ∈ R then (hτ_equiv.symm ⟨w, hw⟩).1 else (e.symm ⟨w, Finset.mem_compl.mpr hw⟩).1
        left_inv := fun z => by
          by_cases hz : z ∈ Q
          · simp only [hz, ↓reduceDIte]
            have hw : τ z ∈ R := Finset.mem_image_of_mem τ hz
            simp only [hw, ↓reduceDIte]
            change (hτ_equiv.symm (hτ_equiv ⟨z, hz⟩)).1 = z
            rw [Equiv.symm_apply_apply]
          · simp only [hz, ↓reduceDIte]
            have hw : (e ⟨z, Finset.mem_compl.mpr hz⟩).1 ∉ R :=
              Finset.mem_compl.mp (e ⟨z, Finset.mem_compl.mpr hz⟩).2
            simp only [hw, ↓reduceDIte]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨z, Finset.mem_compl.mpr hz⟩)
        right_inv := fun w => by
          by_cases hw : w ∈ R
          · simp only [hw, ↓reduceDIte]
            have hz : (hτ_equiv.symm ⟨w, hw⟩).1 ∈ Q := (hτ_equiv.symm ⟨w, hw⟩).2
            simp only [hz, ↓reduceDIte]
            change (hτ_equiv (hτ_equiv.symm ⟨w, hw⟩)).1 = w
            rw [Equiv.apply_symm_apply]
          · simp only [hw, ↓reduceDIte]
            have hz : (e.symm ⟨w, Finset.mem_compl.mpr hw⟩).1 ∉ Q :=
              Finset.mem_compl.mp (e.symm ⟨w, Finset.mem_compl.mpr hw⟩).2
            simp only [hz, ↓reduceDIte]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨w, Finset.mem_compl.mpr hw⟩) }
    ⟨π, fun q hq => by simp [π, hq]⟩
  have hbij : {π : Equiv.Perm (ZMod N) // ∀ q ∈ Q, π q = τ q} ≃
      ({x : ZMod N // x ∈ Qc} ≃ {y : ZMod N // y ∈ Rc}) :=
    { toFun := toRest
      invFun := fromRest
      left_inv := fun ⟨π, hπ⟩ => by
        ext z
        by_cases hz : z ∈ Q
        · simp [fromRest, toRest, hz, hπ z hz]
        · simp [fromRest, toRest, hz]
      right_inv := fun e => by
        ext x
        have hx : x.1 ∉ Q := Finset.mem_compl.mp x.2
        simp [toRest, fromRest, hx] }
  have hcard1 : (Finset.univ.filter fun π : Equiv.Perm (ZMod N) => ∀ q ∈ Q, π q = τ q).card =
      Fintype.card {π : Equiv.Perm (ZMod N) // ∀ q ∈ Q, π q = τ q} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr hbij]
  have heq : {x : ZMod N // x ∈ Qc} ≃ {y : ZMod N // y ∈ Rc} :=
    Fintype.equivOfCardEq (hQc_card.trans hRc_card.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hQc_card]

/-- Deterministic path positions `yOf s₀ w m` generated by step-outputs `w : Fin a → ZMod N`. -/
private def pathPos {a : ℕ} (s₀ : ZMod N) (w : Fin a → ZMod N) : (m : ℕ) → m ≤ a → ZMod N
  | 0, _ => s₀
  | m + 1, hm => pathPos s₀ w m (by omega) + w ⟨m, by omega⟩

omit [NeZero N] in
private theorem walkIter_eq_pathPos {a : ℕ} (π : Equiv.Perm (ZMod N)) (s₀ : ZMod N)
    (w : Fin a → ZMod N) (hw : ∀ m : Fin a, π (walkIter N π s₀ m.val) = w m) :
    ∀ (m : ℕ) (hm : m ≤ a), walkIter N π s₀ m = pathPos N s₀ w m hm
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [walkIter, walkStep, pathPos]
      rw [← walkIter_eq_pathPos π s₀ w hw m (by omega), hw ⟨m, by omega⟩]

/-- **Universal First-Hit Counting Lemma (`walk_firstHit_card_le`):**
Conditioned on any fixed partial bijection `τ` on `Q` (size `r`), for any starting point `s₀`,
any target set `B`, and any step index `a` with `r + a < N`, the set of extensions `π` of `τ`
whose walk from `s₀` stays pairwise distinct and outside `Q` through step `a` and then lands in `B`
at step `a + 1` satisfies:
$$(N - Q.\mathrm{card} - a) \cdot |\mathrm{FirstHit}| \le B.\mathrm{card} \cdot (N - Q.\mathrm{card})!$$ -/
private theorem walk_firstHit_card_le (Q : Finset (ZMod N)) (τ : ZMod N → ZMod N)
    (hinj : Set.InjOn τ Q) (s₀ : ZMod N) (B : Finset (ZMod N)) (a : ℕ)
    (hra : Q.card + a < N) :
    open Classical in
    let Ext := Finset.univ.filter fun π : Equiv.Perm (ZMod N) => ∀ q ∈ Q, π q = τ q
    let FH := Ext.filter fun π =>
      (∀ m ≤ a, walkIter N π s₀ m ∉ Q) ∧
      (∀ m₁ m₂, m₁ < m₂ → m₂ ≤ a → walkIter N π s₀ m₁ ≠ walkIter N π s₀ m₂) ∧
      walkIter N π s₀ (a + 1) ∈ B
    (N - Q.card - a) * FH.card ≤ B.card * (N - Q.card).factorial := by
  classical
  intro Ext FH
  let pref : Equiv.Perm (ZMod N) → (Fin a → ZMod N) := fun π m => π (walkIter N π s₀ m.val)
  let W : Finset (Fin a → ZMod N) := FH.image pref
  let Fiber : (Fin a → ZMod N) → Finset (Equiv.Perm (ZMod N)) := fun w =>
    Ext.filter fun π => pref π = w
  -- Step 1: `FH` is partitioned by `Fiber w ∩ FH` over `w ∈ W`.
  have hFH_part : FH.card = ∑ w ∈ W, (FH.filter fun π => pref π = w).card := by
    have hbi : FH = W.biUnion fun w => FH.filter fun π => pref π = w := by
      ext π
      simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h => ⟨pref π, ⟨π, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  -- Step 2: For every `w ∈ W`, `(N - Q.card - a) * (FH ∩ Fiber w).card ≤ B.card * (Fiber w).card`.
  have hfiber_bound : ∀ w ∈ W,
      (N - Q.card - a) * (FH.filter fun π => pref π = w).card ≤ B.card * (Fiber w).card := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨π₀, hπ₀_mem, rfl⟩
    simp only [FH, Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₀_mem
    rcases hπ₀_mem with ⟨hπ₀_ext, hπ₀_out, hπ₀_dist, _⟩
    set w₀ : Fin a → ZMod N := pref π₀
    -- The `a` prefix vertices `Y_w = {y_0, ..., y_{a-1}}` and final vertex `y_a` are completely
    -- determined by `w₀`!
    let Y : Finset (ZMod N) := Finset.univ.image fun m : Fin a => pathPos N s₀ w₀ m.val (by omega)
    have hpos_eq : ∀ (m : ℕ) (hm : m ≤ a), walkIter N π₀ s₀ m = pathPos N s₀ w₀ m hm :=
      walkIter_eq_pathPos N π₀ s₀ w₀ (fun _ => rfl)
    have hY_inj : Function.Injective (fun m : Fin a => pathPos N s₀ w₀ m.val (by omega)) := by
      intro m₁ m₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hπ₀_dist m₁.val m₂.val hlt (by omega) (by rw [hpos_eq, hpos_eq]; exact heq)
      · exact hπ₀_dist m₂.val m₁.val hgt (by omega) (by rw [hpos_eq, hpos_eq]; exact heq.symm)
    have hY_card : Y.card = a := by
      rw [Finset.card_image_of_injective _ hY_inj, Finset.card_univ, Fintype.card_fin]
    have hQY_disj : Disjoint Q Y := by
      rw [Finset.disjoint_right]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      rw [← hpos_eq m.val (by omega)]
      exact hπ₀_out m.val (by omega)
    let Qa : Finset (ZMod N) := Q ∪ Y
    have hQa_card : Qa.card = Q.card + a := by
      rw [Finset.card_union_of_disjoint hQY_disj, hY_card]
    have hQa_inj : Set.InjOn π₀ Qa := fun x _ y _ h => π₀.injective h
    -- Exact characterization: `π ∈ Fiber w₀ ↔ ∀ z ∈ Qa, π z = π₀ z`!
    have hFiber_eq : Fiber w₀ = Finset.univ.filter fun π : Equiv.Perm (ZMod N) =>
        ∀ z ∈ Qa, π z = π₀ z := by
      ext π
      simp only [Fiber, Ext, Qa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hπ_ext, hπ_pref⟩ z (hzQ | hzY)
        · rw [hπ_ext z hzQ, hπ₀_ext z hzQ]
        · rcases Finset.mem_image.mp hzY with ⟨m, _, rfl⟩
          have hwalk_eq := walkIter_eq_pathPos N π s₀ w₀ (fun k => congrFun hπ_pref k) m.val (by omega)
          calc π (pathPos N s₀ w₀ m.val (by omega))
              = π (walkIter N π s₀ m.val) := by rw [← hwalk_eq]
            _ = w₀ m := congrFun hπ_pref m
            _ = π₀ (walkIter N π₀ s₀ m.val) := rfl
            _ = π₀ (pathPos N s₀ w₀ m.val (by omega)) := by rw [hpos_eq m.val (by omega)]
      · intro hagree
        refine ⟨fun q hq => by rw [hagree q (Or.inl hq), hπ₀_ext q hq], ?_⟩
        funext m
        have hstep : ∀ (k : ℕ) (hk : k ≤ a), walkIter N π s₀ k = walkIter N π₀ s₀ k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
              intro hk
              simp only [walkIter, walkStep]
              rw [ihk (by omega)]
              have hmemY : walkIter N π₀ s₀ k ∈ Y := by
                rw [hpos_eq k (by omega)]
                exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
              rw [hagree _ (Or.inr hmemY)]
        change π (walkIter N π s₀ m.val) = π₀ (walkIter N π₀ s₀ m.val)
        rw [hstep m.val (by omega)]
        have hmemY : walkIter N π₀ s₀ m.val ∈ Y := by
          rw [hpos_eq m.val (by omega)]
          exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩
        exact hagree _ (Or.inr hmemY)
    have hFiber_card : (Fiber w₀).card = (N - Q.card - a).factorial := by
      rw [hFiber_eq, card_perm_extending N Qa π₀ hQa_inj, hQa_card, Nat.sub_sub]
    -- Now let `ya := walkIter π₀ s₀ a`. Notice `ya ∉ Qa`!
    set ya : ZMod N := walkIter N π₀ s₀ a
    have hya_not_Qa : ya ∉ Qa := by
      simp only [Qa, Finset.mem_union]
      rintro (hQ | hY)
      · exact hπ₀_out a (le_refl a) hQ
      · rcases Finset.mem_image.mp hY with ⟨m, _, hm⟩
        rw [← hpos_eq m.val (by omega)] at hm
        exact hπ₀_dist m.val a m.isLt (le_refl a) hm
    -- Every `π ∈ FH.filter (pref · = w₀)` lies in `Fiber w₀` AND satisfies `π ya ∈ B_shifted`,
    -- where `B_shifted := (B.image (· - ya)).filter (· ∉ Qa.image π₀)`!
    let Bsh : Finset (ZMod N) := (B.image fun b => b - ya).filter fun v => v ∉ Qa.image π₀
    have hBsh_le : Bsh.card ≤ B.card :=
      le_trans (Finset.card_filter_le _ _) Finset.card_image_le
    have hsub : (FH.filter fun π => pref π = w₀) ⊆
        Bsh.biUnion fun v => (Fiber w₀).filter fun π => π ya = v := by
      intro π hπ
      simp only [FH, Finset.mem_filter] at hπ
      rcases hπ with ⟨⟨hπ_ext, _, _, hπ_hit⟩, hπ_pref⟩
      have hπ_fib : π ∈ Fiber w₀ := Finset.mem_filter.mpr ⟨hπ_ext, hπ_pref⟩
      have hagree : ∀ z ∈ Qa, π z = π₀ z := by
        rw [hFiber_eq] at hπ_fib
        exact (Finset.mem_filter.mp hπ_fib).2
      have hya_eq : walkIter N π s₀ a = ya := by
        rw [walkIter_eq_pathPos N π s₀ w₀ (fun k => congrFun hπ_pref k) a (le_refl a),
          ← hpos_eq a (le_refl a)]
      rw [Finset.mem_biUnion]
      refine ⟨π ya, ?_, Finset.mem_filter.mpr ⟨hπ_fib, rfl⟩⟩
      simp only [Bsh, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨walkIter N π s₀ (a + 1), hπ_hit, ?_⟩, ?_⟩
      · simp only [walkIter, walkStep, hya_eq]; ring
      · rintro ⟨z, hz, hz_eq⟩
        have hπz : π z = π ya := (hagree z hz).trans hz_eq
        exact hya_not_Qa (π.injective hπz ▸ hz)
    -- For each `v ∈ Bsh`, extending `π₀` on `Qa` by `ya ↦ v` gives `(N - (Qa.card + 1))!` perms!
    have hslice_card : ∀ v ∈ Bsh,
        ((Fiber w₀).filter fun π => π ya = v).card = (N - Q.card - a - 1).factorial := by
      intro v hv
      have hv_not : v ∉ Qa.image π₀ := (Finset.mem_filter.mp hv).2
      let Qa1 : Finset (ZMod N) := insert ya Qa
      let τ1 : ZMod N → ZMod N := fun z => if z = ya then v else π₀ z
      have hτ1_inj : Set.InjOn τ1 Qa1 := by
        intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        simp only [Qa1, Finset.mem_insert] at hx hy
        simp only [τ1] at hxy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · have hne : y ≠ ya := fun h => hya_not_Qa (h ▸ hy)
          simp only [↓reduceIte, hne] at hxy
          exact absurd (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩) hv_not
        · have hne : x ≠ ya := fun h => hya_not_Qa (h ▸ hx)
          simp only [↓reduceIte, hne] at hxy
          exact absurd (Finset.mem_image.mpr ⟨x, hx, hxy⟩) hv_not
        · have hnex : x ≠ ya := fun h => hya_not_Qa (h ▸ hx)
          have hney : y ≠ ya := fun h => hya_not_Qa (h ▸ hy)
          simp only [hnex, hney, ↓reduceIte] at hxy
          exact π₀.injective hxy
      have heq_set : (Fiber w₀).filter (fun π => π ya = v) =
          Finset.univ.filter fun π : Equiv.Perm (ZMod N) => ∀ z ∈ Qa1, π z = τ1 z := by
        ext π
        rw [hFiber_eq]
        simp only [Qa1, τ1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩ z (rfl | hz)
          · simp [h2]
          · have hne : z ≠ ya := fun h => hya_not_Qa (h ▸ hz)
            simp [hne, h1 z hz]
        · intro h1
          refine ⟨fun z hz => ?_, by simpa using h1 ya (Or.inl rfl)⟩
          have hne : z ≠ ya := fun h => hya_not_Qa (h ▸ hz)
          simpa [hne] using h1 z (Or.inr hz)
      rw [heq_set, card_perm_extending N Qa1 τ1 hτ1_inj, Finset.card_insert_of_notMem hya_not_Qa,
        hQa_card]
      congr 1; omega
    have hcard_le : (FH.filter fun π => pref π = w₀).card ≤
        B.card * (N - Q.card - a - 1).factorial := by
      calc (FH.filter fun π => pref π = w₀).card
          ≤ (Bsh.biUnion fun v => (Fiber w₀).filter fun π => π ya = v).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v ∈ Bsh, ((Fiber w₀).filter fun π => π ya = v).card := Finset.card_biUnion_le
        _ = ∑ _v ∈ Bsh, (N - Q.card - a - 1).factorial := Finset.sum_congr rfl hslice_card
        _ = Bsh.card * (N - Q.card - a - 1).factorial := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B.card * (N - Q.card - a - 1).factorial := Nat.mul_le_mul_right _ hBsh_le
    have hfac : (N - Q.card - a) * (N - Q.card - a - 1).factorial = (N - Q.card - a).factorial := by
      have hpos : 1 ≤ N - Q.card - a := by omega
      have hsucc : N - Q.card - a - 1 + 1 = N - Q.card - a := by omega
      conv_rhs => rw [← hsucc, Nat.factorial_succ, hsucc]
    calc (N - Q.card - a) * (FH.filter fun π => pref π = w₀).card
        ≤ (N - Q.card - a) * (B.card * (N - Q.card - a - 1).factorial) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = B.card * ((N - Q.card - a) * (N - Q.card - a - 1).factorial) := by ring
      _ = B.card * (Fiber w₀).card := by rw [hfac, hFiber_card]
  -- Step 3: Sum over all `w ∈ W`; `Fiber w` are pairwise disjoint subsets of `Ext`!
  have hdisj : (W : Set (Fin a → ZMod N)).PairwiseDisjoint Fiber := by
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Fiber, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsum_le : ∑ w ∈ W, (Fiber w).card ≤ (N - Q.card).factorial := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : W.biUnion Fiber ⊆ Ext := by
      intro π hπ
      rcases Finset.mem_biUnion.mp hπ with ⟨_, _, h⟩
      exact (Finset.mem_filter.mp h).1
    exact le_trans (Finset.card_le_card hsub) (card_perm_extending N Q τ hinj).le
  calc (N - Q.card - a) * FH.card
      = ∑ w ∈ W, (N - Q.card - a) * (FH.filter fun π => pref π = w).card := by
          rw [hFH_part, Finset.mul_sum]
    _ ≤ ∑ w ∈ W, B.card * (Fiber w).card := Finset.sum_le_sum hfiber_bound
    _ = B.card * ∑ w ∈ W, (Fiber w).card := (Finset.mul_sum _ _ _).symm
    _ ≤ B.card * (N - Q.card).factorial := Nat.mul_le_mul_left _ hsum_le

/-- Forward path positions `fwdPos s₀ v m` (`0 ≤ m ≤ t`). -/
private def fwdPos {t : ℕ} (s₀ : ZMod N) (v : Fin t → ZMod N) : (m : ℕ) → m ≤ t → ZMod N
  | 0, _ => s₀
  | m + 1, hm => fwdPos s₀ v m (by omega) + v ⟨m, by omega⟩

omit [NeZero N] in
private theorem fwdPos_congr {t : ℕ} (s₀ : ZMod N) (v : Fin t → ZMod N)
    {m₁ m₂ : ℕ} (h₁ : m₁ ≤ t) (h₂ : m₂ ≤ t) (heq : m₁ = m₂) :
    fwdPos N s₀ v m₁ h₁ = fwdPos N s₀ v m₂ h₂ := by
  subst heq; rfl

/-- Backward path positions `bwdPos c_t d m` (`0 ≤ m ≤ j`, stepping backwards by subtracting `d`). -/
private def bwdPos {j : ℕ} (c : ZMod N) (d : Fin j → ZMod N) : (m : ℕ) → m ≤ j → ZMod N
  | 0, _ => c
  | m + 1, hm => bwdPos c d m (by omega) - d ⟨m, by omega⟩

omit [NeZero N] in
private theorem bwdPos_congr {j : ℕ} (c : ZMod N) (d : Fin j → ZMod N)
    {m₁ m₂ : ℕ} (h₁ : m₁ ≤ j) (h₂ : m₂ ≤ j) (heq : m₁ = m₂) :
    bwdPos N c d m₁ h₁ = bwdPos N c d m₂ h₂ := by
  subst heq; rfl

/-- Set of valid forward output tuples `v : Fin t → ZMod N` from `s₀ ∈ Starts` staying pairwise
distinct and avoiding `Starts` at all steps `1, ..., t`. -/
private noncomputable def GoodForward (s₀ : ZMod N) (Starts : Finset (ZMod N)) (t : ℕ) :
    Finset (Fin t → ZMod N) := by
  classical
  exact Finset.univ.filter fun v =>
    Function.Injective v ∧
    (∀ m₁ m₂ (h₁ : m₁ ≤ t) (h₂ : m₂ ≤ t), m₁ < m₂ →
      fwdPos N s₀ v m₁ h₁ ≠ fwdPos N s₀ v m₂ h₂) ∧
    (∀ m (hm : m ≤ t), 1 ≤ m → fwdPos N s₀ v m hm ∉ Starts)

private theorem card_goodForward_ge (s₀ : ZMod N) (Starts : Finset (ZMod N)) (hs₀ : s₀ ∈ Starts) :
    ∀ t : ℕ, ∏ m ∈ Finset.range t, (N - Starts.card - 2 * m) ≤
      (GoodForward N s₀ Starts t).card
  | 0 => by
      classical
      simp only [Finset.prod_range_zero]
      have hne : (GoodForward N s₀ Starts 0).Nonempty := by
        refine ⟨Fin.elim0, ?_⟩
        simp only [GoodForward, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun a => Fin.elim0 a, fun _ _ _ _ h => by omega, fun _ _ h => by omega⟩
      exact Finset.one_le_card.mpr hne
  | t + 1 => by
      classical
      have ih := card_goodForward_ge s₀ Starts hs₀ t
      rw [Finset.prod_range_succ]
      -- For each `v ∈ GoodForward t`, count valid extensions `a : ZMod N` via `Fin.snoc v a`.
      let extSet : (Fin t → ZMod N) → Finset (ZMod N) := fun v =>
        let usedV : Finset (ZMod N) := Finset.univ.image v
        let endPt : ZMod N := fwdPos N s₀ v t (le_refl t)
        let usedP : Finset (ZMod N) :=
          Starts ∪ (Finset.univ.image fun m : Fin t => fwdPos N s₀ v (m.val + 1) (by omega))
        Finset.univ.filter fun a => a ∉ usedV ∧ (endPt + a) ∉ usedP
      have hext_card : ∀ v ∈ GoodForward N s₀ Starts t,
          N - Starts.card - 2 * t ≤ (extSet v).card := by
        intro v _
        let usedV : Finset (ZMod N) := Finset.univ.image v
        let endPt : ZMod N := fwdPos N s₀ v t (le_refl t)
        let usedP : Finset (ZMod N) :=
          Starts ∪ (Finset.univ.image fun m : Fin t => fwdPos N s₀ v (m.val + 1) (by omega))
        let bad : Finset (ZMod N) := usedV ∪ usedP.image fun p => p - endPt
        have hbad_le : bad.card ≤ Starts.card + 2 * t := by
          have h1 : usedV.card ≤ t := by
            calc usedV.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
              _ = t := by simp
          have h2 : usedP.card ≤ Starts.card + t := by
            calc usedP.card ≤ Starts.card +
                  (Finset.univ.image fun m : Fin t => fwdPos N s₀ v (m.val + 1) (by omega)).card :=
                    Finset.card_union_le _ _
              _ ≤ Starts.card + (Finset.univ : Finset (Fin t)).card :=
                    Nat.add_le_add_left Finset.card_image_le _
              _ = Starts.card + t := by simp
          have h3 : (usedP.image fun p => p - endPt).card ≤ usedP.card := Finset.card_image_le
          have h4 : bad.card ≤ usedV.card + (usedP.image fun p => p - endPt).card :=
            Finset.card_union_le usedV (usedP.image fun p => p - endPt)
          omega
        have hcomp : badᶜ ⊆ extSet v := by
          intro a ha
          simp only [Finset.mem_compl, bad, Finset.mem_union, Finset.mem_image, not_or] at ha
          simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ha.1, fun hp => ha.2 ⟨endPt + a, hp, by ring⟩⟩
        have hc : N - bad.card ≤ (extSet v).card := by
          have h1 := Finset.card_le_card hcomp
          rw [Finset.card_compl, ZMod.card] at h1
          exact h1
        omega
      have hsnoc_pos : ∀ (v : Fin t → ZMod N) (a : ZMod N) (m : ℕ) (hm : m ≤ t),
          fwdPos N s₀ (Fin.snoc v a) m (by omega) = fwdPos N s₀ v m hm := by
        intro v a m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
            intro hm
            simp only [fwdPos]
            rw [ihm (by omega)]
            have hidx : (⟨m, by omega⟩ : Fin (t + 1)) = Fin.castSucc ⟨m, by omega⟩ := rfl
            rw [hidx, Fin.snoc_castSucc]
      let imgSet : (Fin t → ZMod N) → Finset (Fin (t + 1) → ZMod N) := fun v =>
        (extSet v).image fun a => (Fin.snoc v a : Fin (t + 1) → ZMod N)
      have hsub : (GoodForward N s₀ Starts t).biUnion imgSet ⊆
          GoodForward N s₀ Starts (t + 1) := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨v, hv, ha⟩
        rcases Finset.mem_image.mp ha with ⟨a, ha_ext, rfl⟩
        simp only [GoodForward, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_union, not_or] at ha_ext
        have hlast : fwdPos N s₀ (Fin.snoc v a) (t + 1) (le_refl _) =
            fwdPos N s₀ v t (le_refl t) + a := by
          simp only [fwdPos]
          rw [hsnoc_pos v a t (le_refl t)]
          have hlt : (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t := rfl
          rw [hlt, Fin.snoc_last]
        refine ⟨?_, ?_, ?_⟩
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · refine Fin.lastCases (fun _ => rfl) (fun j₂ h' => ?_) i₂
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
            exact absurd ⟨j₂, h'.symm⟩ ha_ext.1
          · refine Fin.lastCases (fun h' => ?_) (fun j₂ h' => ?_) i₂
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
              exact absurd ⟨j₁, h'⟩ ha_ext.1
            · simp only [Fin.snoc_castSucc] at h'
              exact congrArg Fin.castSucc (hv.1 h')
        · intro m₁ m₂ h₁ h₂ hlt
          by_cases hm₂ : m₂ ≤ t
          · rw [hsnoc_pos v a m₁ (by omega), hsnoc_pos v a m₂ hm₂]
            exact hv.2.1 m₁ m₂ (by omega) hm₂ hlt
          · have hm₂eq : m₂ = t + 1 := by omega
            subst hm₂eq
            rw [hsnoc_pos v a m₁ (by omega), hlast]
            by_cases hm₁ : m₁ = 0
            · subst hm₁
              intro heq
              exact ha_ext.2.1 (heq ▸ hs₀)
            · intro heq
              exact ha_ext.2.2 ⟨⟨m₁ - 1, by omega⟩,
                (fwdPos_congr N s₀ v (by omega) (by omega) (by change (m₁ - 1) + 1 = m₁; omega)).trans heq⟩
        · intro m hm h1
          by_cases hmt : m ≤ t
          · rw [hsnoc_pos v a m hmt]; exact hv.2.2 m hmt h1
          · have hmeq : m = t + 1 := by omega
            subst hmeq
            rw [hlast]; exact ha_ext.2.1
      have hdisj : ((GoodForward N s₀ Starts t) : Set (Fin t → ZMod N)).PairwiseDisjoint imgSet := by
        intro v₁ _ v₂ _ hne
        simp only [Function.onFun, imgSet]
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨a₂, _, heq⟩
        apply hne; funext i
        have := congrFun heq (Fin.castSucc i)
        simpa [Fin.snoc_castSucc] using this.symm
      calc (∏ m ∈ Finset.range t, (N - Starts.card - 2 * m)) * (N - Starts.card - 2 * t)
          ≤ (GoodForward N s₀ Starts t).card * (N - Starts.card - 2 * t) :=
            Nat.mul_le_mul_right _ ih
        _ = ∑ _v ∈ GoodForward N s₀ Starts t, (N - Starts.card - 2 * t) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ GoodForward N s₀ Starts t, (extSet v).card := Finset.sum_le_sum hext_card
        _ = ∑ v ∈ GoodForward N s₀ Starts t, (imgSet v).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_image_of_injective]
            intro a₁ a₂ h
            have := congrFun h (Fin.last t)
            simpa [Fin.snoc_last] using this
        _ = ((GoodForward N s₀ Starts t).biUnion imgSet).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (GoodForward N s₀ Starts (t + 1)).card := Finset.card_le_card hsub

/-- Set of valid backward output tuples `d : Fin j → ZMod N` from `c` avoiding `AvoidV` (outputs)
and `AvoidP` (positions `bwdPos c d 1, ..., bwdPos c d j`). -/
private noncomputable def GoodBackward (c : ZMod N) (AvoidV AvoidP : Finset (ZMod N)) (j : ℕ) :
    Finset (Fin j → ZMod N) := by
  classical
  exact Finset.univ.filter fun d =>
    Function.Injective d ∧
    (∀ m : Fin j, d m ∉ AvoidV) ∧
    (∀ m₁ m₂ (h₁ : m₁ ≤ j) (h₂ : m₂ ≤ j), m₁ < m₂ →
      bwdPos N c d m₁ h₁ ≠ bwdPos N c d m₂ h₂) ∧
    (∀ m (hm : m ≤ j), 1 ≤ m → bwdPos N c d m hm ∉ AvoidP)

private theorem card_goodBackward_ge (c : ZMod N) (AvoidV AvoidP : Finset (ZMod N)) (hc : c ∈ AvoidP) :
    ∀ j : ℕ, ∏ r ∈ Finset.range j, (N - AvoidV.card - AvoidP.card - 2 * r) ≤
      (GoodBackward N c AvoidV AvoidP j).card
  | 0 => by
      classical
      simp only [Finset.prod_range_zero]
      have hne : (GoodBackward N c AvoidV AvoidP 0).Nonempty := by
        refine ⟨Fin.elim0, ?_⟩
        simp only [GoodBackward, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a,
          fun _ _ _ _ h => by omega, fun _ _ h => by omega⟩
      exact Finset.one_le_card.mpr hne
  | j + 1 => by
      classical
      have ih := card_goodBackward_ge c AvoidV AvoidP hc j
      rw [Finset.prod_range_succ]
      let extSet : (Fin j → ZMod N) → Finset (ZMod N) := fun d =>
        let usedV : Finset (ZMod N) := AvoidV ∪ Finset.univ.image d
        let endPt : ZMod N := bwdPos N c d j (le_refl j)
        let usedP : Finset (ZMod N) :=
          AvoidP ∪ (Finset.univ.image fun m : Fin j => bwdPos N c d (m.val + 1) (by omega))
        Finset.univ.filter fun a => a ∉ usedV ∧ (endPt - a) ∉ usedP
      have hext_card : ∀ d ∈ GoodBackward N c AvoidV AvoidP j,
          N - AvoidV.card - AvoidP.card - 2 * j ≤ (extSet d).card := by
        intro d _
        let usedV : Finset (ZMod N) := AvoidV ∪ Finset.univ.image d
        let endPt : ZMod N := bwdPos N c d j (le_refl j)
        let usedP : Finset (ZMod N) :=
          AvoidP ∪ (Finset.univ.image fun m : Fin j => bwdPos N c d (m.val + 1) (by omega))
        let bad : Finset (ZMod N) := usedV ∪ usedP.image fun p => endPt - p
        have hbad_le : bad.card ≤ AvoidV.card + AvoidP.card + 2 * j := by
          have h1 : usedV.card ≤ AvoidV.card + j := by
            calc usedV.card ≤ AvoidV.card + (Finset.univ.image d).card := Finset.card_union_le _ _
              _ ≤ AvoidV.card + (Finset.univ : Finset (Fin j)).card :=
                    Nat.add_le_add_left Finset.card_image_le _
              _ = AvoidV.card + j := by simp
          have h2 : usedP.card ≤ AvoidP.card + j := by
            calc usedP.card ≤ AvoidP.card +
                  (Finset.univ.image fun m : Fin j => bwdPos N c d (m.val + 1) (by omega)).card :=
                    Finset.card_union_le _ _
              _ ≤ AvoidP.card + (Finset.univ : Finset (Fin j)).card :=
                    Nat.add_le_add_left Finset.card_image_le _
              _ = AvoidP.card + j := by simp
          have h3 : (usedP.image fun p => endPt - p).card ≤ usedP.card := Finset.card_image_le
          have h4 : bad.card ≤ usedV.card + (usedP.image fun p => endPt - p).card :=
            Finset.card_union_le usedV (usedP.image fun p => endPt - p)
          omega
        have hcomp : badᶜ ⊆ extSet d := by
          intro a ha
          simp only [Finset.mem_compl, bad, Finset.mem_union, Finset.mem_image, not_or] at ha
          simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ha.1, fun hp => ha.2 ⟨endPt - a, hp, by ring⟩⟩
        have hcard1 : N - bad.card ≤ (extSet d).card := by
          have h1 := Finset.card_le_card hcomp
          rw [Finset.card_compl, ZMod.card] at h1
          exact h1
        omega
      have hsnoc_pos : ∀ (d : Fin j → ZMod N) (a : ZMod N) (m : ℕ) (hm : m ≤ j),
          bwdPos N c (Fin.snoc d a) m (by omega) = bwdPos N c d m hm := by
        intro d a m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
            intro hm
            simp only [bwdPos]
            rw [ihm (by omega)]
            have hidx : (⟨m, by omega⟩ : Fin (j + 1)) = Fin.castSucc ⟨m, by omega⟩ := rfl
            rw [hidx, Fin.snoc_castSucc]
      let imgSet : (Fin j → ZMod N) → Finset (Fin (j + 1) → ZMod N) := fun d =>
        (extSet d).image fun a => (Fin.snoc d a : Fin (j + 1) → ZMod N)
      have hsub : (GoodBackward N c AvoidV AvoidP j).biUnion imgSet ⊆
          GoodBackward N c AvoidV AvoidP (j + 1) := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨d, hd, ha⟩
        rcases Finset.mem_image.mp ha with ⟨a, ha_ext, rfl⟩
        simp only [GoodBackward, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_union, not_or] at ha_ext
        have hlast : bwdPos N c (Fin.snoc d a) (j + 1) (le_refl _) =
            bwdPos N c d j (le_refl j) - a := by
          simp only [bwdPos]
          rw [hsnoc_pos d a j (le_refl j)]
          have hlt : (⟨j, by omega⟩ : Fin (j + 1)) = Fin.last j := rfl
          rw [hlt, Fin.snoc_last]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun k₁ => ?_) i₁
          · refine Fin.lastCases (fun _ => rfl) (fun k₂ h' => ?_) i₂
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
            exact absurd ⟨k₂, h'.symm⟩ ha_ext.1.2
          · refine Fin.lastCases (fun h' => ?_) (fun k₂ h' => ?_) i₂
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
              exact absurd ⟨k₁, h'⟩ ha_ext.1.2
            · simp only [Fin.snoc_castSucc] at h'
              exact congrArg Fin.castSucc (hd.1 h')
        · intro m
          refine Fin.lastCases ?_ (fun k => ?_) m
          · simp only [Fin.snoc_last]; exact ha_ext.1.1
          · simp only [Fin.snoc_castSucc]; exact hd.2.1 k
        · intro m₁ m₂ h₁ h₂ hlt
          by_cases hm₂ : m₂ ≤ j
          · rw [hsnoc_pos d a m₁ (by omega), hsnoc_pos d a m₂ hm₂]
            exact hd.2.2.1 m₁ m₂ (by omega) hm₂ hlt
          · have hm₂eq : m₂ = j + 1 := by omega
            subst hm₂eq
            rw [hsnoc_pos d a m₁ (by omega), hlast]
            by_cases hm₁ : m₁ = 0
            · subst hm₁
              intro heq
              exact ha_ext.2.1 (heq ▸ hc)
            · intro heq
              exact ha_ext.2.2 ⟨⟨m₁ - 1, by omega⟩,
                (bwdPos_congr N c d (by omega) (by omega) (by change (m₁ - 1) + 1 = m₁; omega)).trans heq⟩
        · intro m hm h1
          by_cases hmj : m ≤ j
          · rw [hsnoc_pos d a m hmj]; exact hd.2.2.2 m hmj h1
          · have hmeq : m = j + 1 := by omega
            subst hmeq
            rw [hlast]; exact ha_ext.2.1
      have hdisj : ((GoodBackward N c AvoidV AvoidP j) : Set (Fin j → ZMod N)).PairwiseDisjoint imgSet := by
        intro d₁ _ d₂ _ hne
        simp only [Function.onFun, imgSet]
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨a₂, _, heq⟩
        apply hne; funext i
        have := congrFun heq (Fin.castSucc i)
        simpa [Fin.snoc_castSucc] using this.symm
      calc (∏ r ∈ Finset.range j, (N - AvoidV.card - AvoidP.card - 2 * r)) *
              (N - AvoidV.card - AvoidP.card - 2 * j)
          ≤ (GoodBackward N c AvoidV AvoidP j).card *
              (N - AvoidV.card - AvoidP.card - 2 * j) := Nat.mul_le_mul_right _ ih
        _ = ∑ _d ∈ GoodBackward N c AvoidV AvoidP j,
              (N - AvoidV.card - AvoidP.card - 2 * j) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ GoodBackward N c AvoidV AvoidP j, (extSet d).card := Finset.sum_le_sum hext_card
        _ = ∑ d ∈ GoodBackward N c AvoidV AvoidP j, (imgSet d).card := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.card_image_of_injective]
            intro a₁ a₂ h
            have := congrFun h (Fin.last j)
            simpa [Fin.snoc_last] using this
        _ = ((GoodBackward N c AvoidV AvoidP j).biUnion imgSet).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (GoodBackward N c AvoidV AvoidP (j + 1)).card := Finset.card_le_card hsub

/-- Pure-`ℕ` Bernoulli inequality: `a ^ r ≤ b ^ r + r * (a - b) * a ^ (r - 1)` in rearranged form
`(a - r * d) * a ^ (r - 1)` — actually the cleanest exact form is:
`a ^ r ≤ (a - d) ^ r + r * d * a ^ (r - 1)` when `d ≤ a`! -/
private theorem nat_bernoulli_sub {a d : ℕ} (hda : d ≤ a) :
    ∀ r : ℕ, (a - r * d) * a ^ r ≤ (a - d) ^ r * a := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      by_cases h0 : a ≤ (r + 1) * d
      · have : a - (r + 1) * d = 0 := Nat.sub_eq_zero_of_le h0
        rw [this, zero_mul]; exact Nat.zero_le _
      · have hr_lt : r * d ≤ a := by nlinarith
        have hstep : (a - (r + 1) * d) * a ≤ (a - r * d) * (a - d) := by
          zify [hda, hr_lt, le_of_lt (lt_of_not_ge h0)]
          have hnn : (0 : ℤ) ≤ (r : ℤ) * (d : ℤ) ^ 2 := by positivity
          nlinarith
        calc (a - (r + 1) * d) * a ^ (r + 1)
            = ((a - (r + 1) * d) * a) * a ^ r := by rw [pow_succ']; ring
          _ ≤ ((a - r * d) * (a - d)) * a ^ r := Nat.mul_le_mul_right _ hstep
          _ = (a - d) * ((a - r * d) * a ^ r) := by ring
          _ ≤ (a - d) * ((a - d) ^ r * a) := Nat.mul_le_mul_left _ ih
          _ = (a - d) ^ (r + 1) * a := by rw [pow_succ']; ring

/-- Falling-factorial product comparison in pure `ℕ`:
`(N - r - r * (K + r)) * N! ≤ (N - r) * (∏ m < r, (N - K - 2 * m)) * (N - r)!`. -/
private theorem prod_falling_lower_bound {N K r : ℕ} (hKr : K + 2 * r ≤ N) :
    (N - r - r * (K + r)) * N.factorial ≤
      (N - r) * ((∏ m ∈ Finset.range r, (N - K - 2 * m)) * (N - r).factorial) := by
  have hfac_split : N.factorial = (∏ m ∈ Finset.range r, (N - m)) * (N - r).factorial := by
    have hgo : ∀ k : ℕ, k ≤ N →
        (∏ m ∈ Finset.range k, (N - m)) * (N - k).factorial = N.factorial := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [Finset.prod_range_succ, mul_assoc]
          have hsub : N - (k + 1) + 1 = N - k := by omega
          have hf : (N - k) * (N - (k + 1)).factorial = (N - k).factorial := by
            conv_rhs => rw [← hsub, Nat.factorial_succ, hsub]
          rw [hf]
          exact ih (by omega)
    exact (hgo r (by omega)).symm
  -- Step 1: Factorwise `(N - K - 2r) * (N - m) ≤ (N - r) * (N - K - 2m)` for every `m < r`!
  have hprod_cmp : (N - K - 2 * r) ^ r * (∏ m ∈ Finset.range r, (N - m)) ≤
      (N - r) ^ r * (∏ m ∈ Finset.range r, (N - K - 2 * m)) := by
    have hterm : ∀ m ∈ Finset.range r,
        (N - K - 2 * r) * (N - m) ≤ (N - r) * (N - K - 2 * m) := by
      intro m hm
      rw [Finset.mem_range] at hm
      zify [show K ≤ N by omega, show 2 * r ≤ N - K by omega, show 2 * m ≤ N - K by omega,
        show m ≤ N by omega, show r ≤ N by omega]
      nlinarith
    have hprod := Finset.prod_le_prod hterm
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range] at hprod
    exact hprod
  -- Step 2: Bernoulli on `a = N - r`, `d = K + r` (note `a - d = N - K - 2 * r`)!
  have hbern : (N - r - r * (K + r)) * (N - r) ^ r ≤ (N - K - 2 * r) ^ r * (N - r) := by
    have h := nat_bernoulli_sub (a := N - r) (d := K + r) (by omega) r
    have heq : N - r - (K + r) = N - K - 2 * r := by omega
    rwa [heq] at h
  by_cases hNr : N - r = 0
  · have : N - r - r * (K + r) = 0 := by omega
    rw [this, zero_mul]; exact Nat.zero_le _
  · have hpos : 0 < (N - r) ^ r := pow_pos (by omega) r
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (N - r) ^ r * ((N - r - r * (K + r)) * N.factorial)
        = ((N - r - r * (K + r)) * (N - r) ^ r) *
            ((∏ m ∈ Finset.range r, (N - m)) * (N - r).factorial) := by
            rw [hfac_split]; ring
      _ ≤ ((N - K - 2 * r) ^ r * (N - r)) *
            ((∏ m ∈ Finset.range r, (N - m)) * (N - r).factorial) :=
            Nat.mul_le_mul_right _ hbern
      _ = (N - r) * (((N - K - 2 * r) ^ r * (∏ m ∈ Finset.range r, (N - m))) *
            (N - r).factorial) := by ring
      _ ≤ (N - r) * (((N - r) ^ r * (∏ m ∈ Finset.range r, (N - K - 2 * m))) *
            (N - r).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod_cmp)
      _ = (N - r) ^ r * ((N - r) *
            ((∏ m ∈ Finset.range r, (N - K - 2 * m)) * (N - r).factorial)) := by ring

/-- The clean pairwise-disjoint winning event `GoodHit N K T i t j` of pairs `(π, x)` where:
1. `c(i, 0), ..., c(i, t)` and `x_0, ..., x_{j-1}` are `t + j + 1` pairwise distinct elements,
   avoiding `{s_0, ..., s_{K-1}} \ {s_i}`, with `walkIter π x j = c(i, t)`;
2. No other chain `i' ≠ i` (of length `T`) hits `P = {c(i, 0), ..., c(i, t), x_0, ..., x_{j-1}}`;
3. The tail `c(i, t + 1), ..., c(i, T - 1)` of chain `i` does not hit `X = {x_0, ..., x_{j-1}}`. -/
private noncomputable def GoodHit (K T : ℕ) (i : Fin K) (t j : ℕ) :
    Finset (Equiv.Perm (ZMod N) × ZMod N) := by
  classical
  exact Finset.univ.filter fun p =>
    let π := p.1
    let x := p.2
    let c := fun (i' : Fin K) (m : ℕ) => walkIter N π (i'.val : ZMod N) m
    let xm := fun (m : ℕ) => walkIter N π x m
    -- (a) `c(i, 0..t)` and `xm(0..j-1)` are pairwise distinct, `xm j = c(i, t)`, and avoid other starts
    (∀ m₁ m₂, m₁ < m₂ → m₂ ≤ t → c i m₁ ≠ c i m₂) ∧
    (∀ m₁ m₂, m₁ < m₂ → m₂ < j → xm m₁ ≠ xm m₂) ∧
    (∀ m₁ ≤ t, ∀ m₂ < j, c i m₁ ≠ xm m₂) ∧
    (xm j = c i t) ∧
    -- (b) No other chain `i' ≠ i` hits `{c(i, 0..t)} ∪ {xm(0..j-1)}`
    (∀ i' : Fin K, i' ≠ i → ∀ m < T,
      (∀ a ≤ t, c i' m ≠ c i a) ∧ (∀ b < j, c i' m ≠ xm b)) ∧
    -- (c) Tail `c(i, t+1..T-1)` does not hit `{xm(0..j-1)}`
    (∀ m, t < m → m < T → ∀ b < j, c i m ≠ xm b)

/-- **Pairwise Disjointness of `GoodHit`:** across all `K * T^2` triples `(i, t, j)`
(`i < K`, `t < T`, `j < T`), the sets `GoodHit N K T i t j` are 100% pairwise disjoint! -/
private theorem goodHit_pairwiseDisjoint (K T : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin T × Fin T)) : Set (Fin K × Fin T × Fin T)).PairwiseDisjoint
      fun q => GoodHit N K T q.1 q.2.1.val q.2.2.val := by
  classical
  rintro ⟨i₁, t₁, j₁⟩ _ ⟨i₂, t₂, j₂⟩ _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro ⟨π, x⟩ h1 h2
  simp only [GoodHit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨hc1, _, hdisj1, hhit1, hother1, htail1⟩
  rcases h2 with ⟨hc2, _, hdisj2, hhit2, hother2, htail2⟩
  -- Step 1: `j₁.val = j₂.val`.
  have hj_eq : j₁.val = j₂.val := by
    by_contra hjne
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · -- `j₁ < j₂`, so `walkIter π x j₁ = c i₁ t₁` lies in `{xm(0..j₂-1)}`!
      by_cases hi : i₁ = i₂
      · subst hi
        by_cases ht : t₁.val ≤ t₂.val
        · exact hdisj2 t₁.val ht j₁.val hlt hhit1.symm
        · exact htail2 t₁.val (by omega) t₁.isLt j₁.val hlt hhit1.symm
      · exact (hother2 i₁ hi t₁.val t₁.isLt).2 j₁.val hlt hhit1.symm
    · by_cases hi : i₂ = i₁
      · subst hi
        by_cases ht : t₂.val ≤ t₁.val
        · exact hdisj1 t₂.val ht j₂.val hgt hhit2.symm
        · exact htail1 t₂.val (by omega) t₂.isLt j₂.val hgt hhit2.symm
      · exact (hother1 i₂ hi t₂.val t₂.isLt).2 j₂.val hgt hhit2.symm
  -- Step 2: `i₁ = i₂`.
  have hceq : walkIter N π (i₁.val : ZMod N) t₁.val = walkIter N π (i₂.val : ZMod N) t₂.val := by
    rw [← hhit1, ← hhit2, hj_eq]
  have hi_eq : i₁ = i₂ := by
    by_contra hine
    exact (hother2 i₁ hine t₁.val t₁.isLt).1 t₂.val (le_refl _) hceq
  subst hi_eq
  -- Step 3: `t₁.val = t₂.val`.
  have ht_eq : t₁.val = t₂.val := by
    by_contra htne
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · exact hc2 t₁.val t₂.val hlt (le_refl _) hceq
    · exact hc1 t₂.val t₁.val hgt (le_refl _) hceq.symm
  exact hne (Prod.ext rfl (Prod.ext (Fin.ext ht_eq) (Fin.ext hj_eq)))

/-- **Per-Triple Exact Counting Bound:** for `1 ≤ K`, `1 ≤ T`, `40 * K * T^2 ≤ N`, and ANY
`i : Fin K`, `t < T`, `j < T`:
$$N! \le 2 \cdot |\mathrm{GoodHit}\ N\ K\ T\ i\ t\ j|.$$ -/
private theorem card_goodHit_ge {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hKT : 40 * K * T ^ 2 ≤ N) (i : Fin K) {t j : ℕ} (ht : t < T) (hj : j < T) :
    N.factorial ≤ 2 * (GoodHit N K T i t j).card := by
  classical
  have hKT' : 40 * (K * T ^ 2) ≤ N := by rw [← mul_assoc]; exact hKT
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hKT_le : K * T ≤ K * T ^ 2 := Nat.mul_le_mul_left K hT2
  have hK_le : K ≤ K * T ^ 2 := le_trans (Nat.le_mul_of_pos_right K (by omega)) hKT_le
  have hT_le : T ≤ K * T ^ 2 := le_trans hT2 (Nat.le_mul_of_pos_left _ (by omega))
  have hT2_le : T ^ 2 ≤ K * T ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  let Starts : Finset (ZMod N) := Finset.univ.image fun i' : Fin K => (i'.val : ZMod N)
  have hStarts_inj : Function.Injective fun i' : Fin K => (i'.val : ZMod N) := by
    intro a b hab
    have ha : a.val < N := lt_of_lt_of_le a.isLt (by omega)
    have hb : b.val < N := lt_of_lt_of_le b.isLt (by omega)
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact Fin.ext hv
  have hStarts_card : Starts.card = K := by
    rw [Finset.card_image_of_injective _ hStarts_inj, Finset.card_univ, Fintype.card_fin]
  have hsi_mem : (i.val : ZMod N) ∈ Starts := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- Build core set `Cores` of pairs `(v, d)` with `v ∈ GoodForward`, `d ∈ GoodBackward`.
  let AvoidV : (Fin t → ZMod N) → Finset (ZMod N) := fun v => Finset.univ.image v
  let AvoidP : (Fin t → ZMod N) → Finset (ZMod N) := fun v =>
    Starts ∪ Finset.univ.image fun m : Fin t => fwdPos N (i.val : ZMod N) v (m.val + 1) (by omega)
  let Core : Finset ((Fin t → ZMod N) × (Fin j → ZMod N)) :=
    (GoodForward N (i.val : ZMod N) Starts t).biUnion fun v =>
      (GoodBackward N (fwdPos N (i.val : ZMod N) v t (le_refl t)) (AvoidV v) (AvoidP v) j).image
        fun d => (v, d)
  -- Step 1: Lower bound `Core.card ≥ ∏ m < t + j, (N - K - 2 * m)`!
  have hCore_card : ∏ m ∈ Finset.range (t + j), (N - K - 2 * m) ≤ Core.card := by
    have hdisj_core : ((GoodForward N (i.val : ZMod N) Starts t) : Set _).PairwiseDisjoint
        (fun v => (GoodBackward N (fwdPos N (i.val : ZMod N) v t (le_refl t))
          (AvoidV v) (AvoidP v) j).image fun d => (v, d)) := by
      intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2⟩
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    rw [Finset.card_biUnion hdisj_core]
    have hbd_each : ∀ v ∈ GoodForward N (i.val : ZMod N) Starts t,
        ∏ r ∈ Finset.range j, (N - K - 2 * (t + r)) ≤
          ((GoodBackward N (fwdPos N (i.val : ZMod N) v t (le_refl t))
            (AvoidV v) (AvoidP v) j).image fun d => (v, d)).card := by
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hct_mem : fwdPos N (i.val : ZMod N) v t (le_refl t) ∈ AvoidP v := by
        by_cases ht0 : t = 0
        · subst ht0; exact Finset.mem_union_left _ hsi_mem
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨t - 1, by omega⟩,
            Finset.mem_univ _, ?_⟩)
          have h1 : t - 1 + 1 = t := by omega
          congr 1
      have hAV : (AvoidV v).card ≤ t := by
        calc (AvoidV v).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
          _ = t := by simp
      have hAP : (AvoidP v).card ≤ K + t := by
        calc (AvoidP v).card ≤ Starts.card +
              (Finset.univ.image fun m : Fin t =>
                fwdPos N (i.val : ZMod N) v (m.val + 1) (by omega)).card :=
                Finset.card_union_le _ _
          _ ≤ K + (Finset.univ : Finset (Fin t)).card := by
                rw [hStarts_card]; exact Nat.add_le_add_left Finset.card_image_le _
          _ = K + t := by simp
      have hgb := card_goodBackward_ge N (fwdPos N (i.val : ZMod N) v t (le_refl t))
        (AvoidV v) (AvoidP v) hct_mem j
      refine le_trans ?_ hgb
      refine Finset.prod_le_prod fun r _ => ?_
      omega
    have hgf := card_goodForward_ge N (i.val : ZMod N) Starts hsi_mem t
    rw [hStarts_card] at hgf
    calc ∏ m ∈ Finset.range (t + j), (N - K - 2 * m)
        = (∏ m ∈ Finset.range t, (N - K - 2 * m)) *
            (∏ r ∈ Finset.range j, (N - K - 2 * (t + r))) := Finset.prod_range_add _ t j
      _ ≤ (GoodForward N (i.val : ZMod N) Starts t).card *
            (∏ r ∈ Finset.range j, (N - K - 2 * (t + r))) := Nat.mul_le_mul_right _ hgf
      _ = ∑ _v ∈ GoodForward N (i.val : ZMod N) Starts t,
            ∏ r ∈ Finset.range j, (N - K - 2 * (t + r)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ GoodForward N (i.val : ZMod N) Starts t,
            ((GoodBackward N (fwdPos N (i.val : ZMod N) v t (le_refl t))
              (AvoidV v) (AvoidP v) j).image fun d => (v, d)).card :=
            Finset.sum_le_sum hbd_each
  -- Step 2: For each `(v, d) ∈ Core`, build the exact partial bijection on `t + j` inputs
  -- `Q(v, d) = {c_0..c_{t-1}} ∪ {x_0..x_{j-1}}` and count its good extensions into `GoodHit`!
  let xStart : (Fin t → ZMod N) × (Fin j → ZMod N) → ZMod N := fun vd =>
    bwdPos N (fwdPos N (i.val : ZMod N) vd.1 t (le_refl t)) vd.2 j (le_refl j)
  let Qof : (Fin t → ZMod N) × (Fin j → ZMod N) → Finset (ZMod N) := fun vd =>
    (Finset.univ.image fun m : Fin t => fwdPos N (i.val : ZMod N) vd.1 m.val (by omega)) ∪
    (Finset.univ.image fun m : Fin j =>
      bwdPos N (fwdPos N (i.val : ZMod N) vd.1 t (le_refl t)) vd.2 (m.val + 1) (by omega))
  -- Exact slice of `GoodHit` matching core `(v, d)`:
  let GoodExt : (Fin t → ZMod N) × (Fin j → ZMod N) → Finset (Equiv.Perm (ZMod N) × ZMod N) :=
    fun vd =>
      (GoodHit N K T i t j).filter fun p =>
        p.2 = xStart vd ∧
        (∀ m : Fin t, p.1 (fwdPos N (i.val : ZMod N) vd.1 m.val (by omega)) = vd.1 m) ∧
        (∀ m : Fin j,
          p.1 (bwdPos N (fwdPos N (i.val : ZMod N) vd.1 t (le_refl t)) vd.2 (m.val + 1) (by omega)) =
            vd.2 m)
  -- Check pairwise disjointness of `GoodExt vd` across `vd ∈ Core`!
  have hGE_disj : (Core : Set _).PairwiseDisjoint GoodExt := by
    rintro ⟨v₁, d₁⟩ _ ⟨v₂, d₂⟩ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨π, x⟩ h1 h2
    simp only [GoodExt, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hx1, hv1, hd1⟩
    rcases h2 with ⟨_, hx2, hv2, hd2⟩
    -- Recover `v₁ = v₂` by induction on `m < t`!
    have hv_eq : v₁ = v₂ := by
      have hstep : ∀ (m : ℕ) (hm : m ≤ t),
          fwdPos N (i.val : ZMod N) v₁ m hm = fwdPos N (i.val : ZMod N) v₂ m hm := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
            intro hm
            simp only [fwdPos]
            have hp := ihm (by omega)
            have hvm : v₁ ⟨m, by omega⟩ = v₂ ⟨m, by omega⟩ := by
              rw [← hv1 ⟨m, by omega⟩, ← hv2 ⟨m, by omega⟩, hp]
            rw [hp, hvm]
      funext m
      rw [← hv1 m, ← hv2 m, hstep m.val (by omega)]
    subst hv_eq
    -- Recover `d₁ = d₂` by forward walk from `x = bwdPos c d j`!
    set ct := fwdPos N (i.val : ZMod N) v₁ t (le_refl t)
    have hwalk_bwd : ∀ (d : Fin j → ZMod N),
        (∀ m : Fin j, π (bwdPos N ct d (m.val + 1) (by omega)) = d m) →
        ∀ (k : ℕ) (hk : k ≤ j),
          walkIter N π (bwdPos N ct d j (le_refl j)) k = bwdPos N ct d (j - k) (by omega) := by
      intro d hd k
      induction k with
      | zero => intro _; simp [walkIter]
      | succ k ihk =>
          intro hk
          simp only [walkIter, walkStep]
          rw [ihk (by omega)]
          have hidx : j - k = (j - (k + 1)) + 1 := by omega
          have hpos : bwdPos N ct d (j - k) (by omega) =
              bwdPos N ct d (j - (k + 1)) (by omega) - d ⟨j - (k + 1), by omega⟩ :=
            bwdPos_congr N ct d (by omega) (by omega) hidx
          have hπval : π (bwdPos N ct d (j - k) (by omega)) = d ⟨j - (k + 1), by omega⟩ := by
            rw [bwdPos_congr N ct d (by omega) (by omega) hidx]
            exact hd ⟨j - (k + 1), by omega⟩
          rw [hπval, hpos]; ring
    have hd_eq : d₁ = d₂ := by
      funext m
      have hm1 : walkIter N π x (j - 1 - m.val) = bwdPos N ct d₁ (m.val + 1) (by omega) := by
        rw [hx1, hwalk_bwd d₁ hd1 (j - 1 - m.val) (by omega)]
        exact bwdPos_congr N ct d₁ (by omega) (by omega) (by omega)
      have hm2 : walkIter N π x (j - 1 - m.val) = bwdPos N ct d₂ (m.val + 1) (by omega) := by
        rw [hx2, hwalk_bwd d₂ hd2 (j - 1 - m.val) (by omega)]
        exact bwdPos_congr N ct d₂ (by omega) (by omega) (by omega)
      rw [← hd1 m, ← hd2 m, ← hm1, ← hm2]
    exact hne (Prod.ext rfl hd_eq)
  -- Step 3: For EVERY `vd ∈ Core`, prove `4 * (GoodExt vd).card ≥ 3 * (N - (t + j))!`!
  have hGE_card : ∀ vd ∈ Core, 3 * (N - (t + j)).factorial ≤ 4 * (GoodExt vd).card := by
    rintro ⟨v, d⟩ hvd
    rcases Finset.mem_biUnion.mp hvd with ⟨v', hv', hd_img⟩
    rcases Finset.mem_image.mp hd_img with ⟨d', hd', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
    simp only [GoodForward, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    simp only [GoodBackward, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    rcases hv' with ⟨hv_inj, hv_dist, hv_out⟩
    rcases hd' with ⟨hd_inj, hd_outV, hd_dist, hd_outP⟩
    set ct := fwdPos N (i.val : ZMod N) v t (le_refl t)
    set Q := Qof (v, d)
    -- Show `Q.card = t + j` and define the forced partial injection `τ` on `Q`!
    let Qf : Finset (ZMod N) :=
      Finset.univ.image fun m : Fin t => fwdPos N (i.val : ZMod N) v m.val (by omega)
    let Qb : Finset (ZMod N) :=
      Finset.univ.image fun m : Fin j => bwdPos N ct d (m.val + 1) (by omega)
    have hQf_inj : Function.Injective fun m : Fin t => fwdPos N (i.val : ZMod N) v m.val (by omega) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hv_dist a.val b.val (by omega) (by omega) hlt hab
      · exact hv_dist b.val a.val (by omega) (by omega) hgt hab.symm
    have hQb_inj : Function.Injective fun m : Fin j => bwdPos N ct d (m.val + 1) (by omega) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hd_dist (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) hab
      · exact hd_dist (b.val + 1) (a.val + 1) (by omega) (by omega) (by omega) hab.symm
    have hQfQb_disj : Disjoint Qf Qb := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨m₂, _, heq⟩
      have hmem : fwdPos N (i.val : ZMod N) v m₁.val (by omega) ∈ AvoidP v := by
        by_cases hm0 : m₁.val = 0
        · simp only [hm0, fwdPos]; exact Finset.mem_union_left _ hsi_mem
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨m₁.val - 1, by omega⟩,
            Finset.mem_univ _, ?_⟩)
          have : m₁.val - 1 + 1 = m₁.val := by omega
          congr 1
      exact hd_outP (m₂.val + 1) (by omega) (by omega) (heq ▸ hmem)
    have hQ_card : Q.card = t + j := by
      change (Qf ∪ Qb).card = t + j
      rw [Finset.card_union_of_disjoint hQfQb_disj,
        Finset.card_image_of_injective _ hQf_inj, Finset.card_image_of_injective _ hQb_inj,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    -- Define `τ : ZMod N → ZMod N` mapping `fwdPos m ↦ v m` and `bwdPos (m+1) ↦ d m`.
    let τ : ZMod N → ZMod N := fun z =>
      if hz : ∃ m : Fin t, fwdPos N (i.val : ZMod N) v m.val (by omega) = z then
        v (Classical.choose hz)
      else if hz' : ∃ m : Fin j, bwdPos N ct d (m.val + 1) (by omega) = z then
        d (Classical.choose hz')
      else 0
    have hτ_fwd : ∀ m : Fin t, τ (fwdPos N (i.val : ZMod N) v m.val (by omega)) = v m := by
      intro m
      have hex : ∃ m' : Fin t, fwdPos N (i.val : ZMod N) v m'.val (by omega) =
          fwdPos N (i.val : ZMod N) v m.val (by omega) := ⟨m, rfl⟩
      simp only [τ, hex, ↓reduceDIte]
      exact congrArg v (hQf_inj (Classical.choose_spec hex))
    have hτ_bwd : ∀ m : Fin j, τ (bwdPos N ct d (m.val + 1) (by omega)) = d m := by
      intro m
      have hnot : ¬ ∃ m' : Fin t, fwdPos N (i.val : ZMod N) v m'.val (by omega) =
          bwdPos N ct d (m.val + 1) (by omega) := by
        rintro ⟨m', hm'⟩
        exact Finset.disjoint_left.mp hQfQb_disj
          (Finset.mem_image.mpr ⟨m', Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm'.symm⟩)
      have hex : ∃ m' : Fin j, bwdPos N ct d (m'.val + 1) (by omega) =
          bwdPos N ct d (m.val + 1) (by omega) := ⟨m, rfl⟩
      simp only [τ, hnot, hex, ↓reduceDIte]
      exact congrArg d (hQb_inj (Classical.choose_spec hex))
    have hτ_inj : Set.InjOn τ Q := by
      intro x hx y hy hxy
      change x ∈ Qf ∪ Qb at hx
      change y ∈ Qf ∪ Qb at hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
        rw [hτ_fwd, hτ_fwd] at hxy
        rw [hv_inj hxy]
      · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
        rw [hτ_fwd, hτ_bwd] at hxy
        exact absurd (Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, hxy⟩) (hd_outV m₂)
      · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
        rw [hτ_bwd, hτ_fwd] at hxy
        exact absurd (Finset.mem_image.mpr ⟨m₂, Finset.mem_univ _, hxy.symm⟩) (hd_outV m₁)
      · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
        rw [hτ_bwd, hτ_bwd] at hxy
        rw [hd_inj hxy]
    -- Let `Ext := {π | ∀ q ∈ Q, π q = τ q}` (exact size `(N - (t + j))!`).
    let Ext := Finset.univ.filter fun π : Equiv.Perm (ZMod N) => ∀ q ∈ Q, π q = τ q
    have hExt_card : Ext.card = (N - (t + j)).factorial := by
      rw [card_perm_extending N Q τ hτ_inj, hQ_card]
    -- For ANY `π ∈ Ext`, the forward walk `c(i, m)` (`m ≤ t`) and online walk `xm(k)` (`k ≤ j`)
    -- are completely fixed to `fwdPos` and `bwdPos`!
    have hExt_fwd : ∀ π ∈ Ext, ∀ (m : ℕ) (hm : m ≤ t),
        walkIter N π (i.val : ZMod N) m = fwdPos N (i.val : ZMod N) v m hm := by
      intro π hπ m
      have hπ' := (Finset.mem_filter.mp hπ).2
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
          intro hm
          simp only [walkIter, walkStep, fwdPos]
          rw [ihm (by omega)]
          have hmem : fwdPos N (i.val : ZMod N) v m (by omega) ∈ Q :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, rfl⟩)
          rw [hπ' _ hmem, hτ_fwd ⟨m, by omega⟩]
    have hExt_bwd : ∀ π ∈ Ext, ∀ (k : ℕ) (hk : k ≤ j),
        walkIter N π (xStart (v, d)) k = bwdPos N ct d (j - k) (by omega) := by
      intro π hπ k
      have hπ' := (Finset.mem_filter.mp hπ).2
      induction k with
      | zero => intro _; simp [walkIter, xStart, ct]
      | succ k ihk =>
          intro hk
          simp only [walkIter, walkStep]
          rw [ihk (by omega)]
          have hidx : j - k = (j - (k + 1)) + 1 := by omega
          have hpos : bwdPos N ct d (j - k) (by omega) =
              bwdPos N ct d (j - (k + 1)) (by omega) - d ⟨j - (k + 1), by omega⟩ :=
            bwdPos_congr N ct d (by omega) (by omega) hidx
          have hmem : bwdPos N ct d (j - k) (by omega) ∈ Q := by
            rw [bwdPos_congr N ct d (by omega) (by omega) hidx]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j - (k + 1), by omega⟩,
              Finset.mem_univ _, rfl⟩)
          have hval : π (bwdPos N ct d (j - k) (by omega)) = d ⟨j - (k + 1), by omega⟩ := by
            rw [hπ' _ hmem, bwdPos_congr N ct d (by omega) (by omega) hidx]
            exact hτ_bwd ⟨j - (k + 1), by omega⟩
          rw [hval, hpos]; ring
    -- Let `P := insert ct Q` (size `≤ t + j + 1 ≤ 2 * T`) and `X := Qb` (size `j ≤ T`).
    let Pset : Finset (ZMod N) := insert ct Q
    have hPset_le : Pset.card ≤ 2 * T := by
      have h1 : Pset.card ≤ Q.card + 1 := Finset.card_insert_le ct Q
      rw [hQ_card] at h1; omega
    have hQb_card : Qb.card = j := by
      rw [Finset.card_image_of_injective _ hQb_inj, Finset.card_univ, Fintype.card_fin]
    -- Define the bad subsets of `Ext` for (b) and (c) using `walk_firstHit_card_le`!
    let BadB : Fin K → ℕ → Finset (Equiv.Perm (ZMod N)) := fun i' a =>
      Ext.filter fun π =>
        (∀ m ≤ a, walkIter N π (i'.val : ZMod N) m ∉ Q) ∧
        (∀ m₁ m₂, m₁ < m₂ → m₂ ≤ a →
          walkIter N π (i'.val : ZMod N) m₁ ≠ walkIter N π (i'.val : ZMod N) m₂) ∧
        walkIter N π (i'.val : ZMod N) (a + 1) ∈ Pset
    let BadC : ℕ → Finset (Equiv.Perm (ZMod N)) := fun a =>
      Ext.filter fun π =>
        (∀ m ≤ a, walkIter N π ct m ∉ Q) ∧
        (∀ m₁ m₂, m₁ < m₂ → m₂ ≤ a → walkIter N π ct m₁ ≠ walkIter N π ct m₂) ∧
        walkIter N π ct (a + 1) ∈ Qb
    let AllBad : Finset (Equiv.Perm (ZMod N)) :=
      (((Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1)).biUnion
        fun p => BadB p.1 p.2) ∪
      ((Finset.range (T - 1 - t)).biUnion fun a => BadC a)
    -- Show EVERY `π ∈ Ext \ AllBad` lands in `GoodExt (v, d)` (via `(π, xStart (v, d))`)!
    have hgood_mem : ∀ π ∈ Ext \ AllBad, (π, xStart (v, d)) ∈ GoodExt (v, d) := by
      intro π hπ
      rw [Finset.mem_sdiff] at hπ
      rcases hπ with ⟨hπ_ext, hπ_notbad⟩
      have hπ_agree := (Finset.mem_filter.mp hπ_ext).2
      have hπ_fwd := hExt_fwd π hπ_ext
      have hπ_bwd := hExt_bwd π hπ_ext
      simp only [GoodExt, Finset.mem_filter]
      refine ⟨?_, trivial, ?_, ?_⟩
      · simp only [GoodHit, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro m₁ m₂ hlt hm₂
          rw [hπ_fwd m₁ (by omega), hπ_fwd m₂ hm₂]
          exact hv_dist m₁ m₂ (by omega) hm₂ hlt
        · intro m₁ m₂ hlt hm₂
          rw [hπ_bwd m₁ (by omega), hπ_bwd m₂ (by omega)]
          exact (hd_dist (j - m₂) (j - m₁) (by omega) (by omega) (by omega)).symm
        · intro m₁ hm₁ m₂ hm₂
          rw [hπ_fwd m₁ hm₁, hπ_bwd m₂ (by omega)]
          intro heq
          have hmemP : fwdPos N (i.val : ZMod N) v m₁ hm₁ ∈ AvoidP v := by
            by_cases hm0 : m₁ = 0
            · subst hm0; exact Finset.mem_union_left _ hsi_mem
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨m₁ - 1, by omega⟩,
                Finset.mem_univ _, ?_⟩)
              have : m₁ - 1 + 1 = m₁ := by omega
              congr 1
          exact hd_outP (j - m₂) (by omega) (by omega) (heq ▸ hmemP)
        · rw [hπ_bwd j (le_refl j), hπ_fwd t (le_refl t)]
          exact bwdPos_congr N ct d (by omega) (Nat.zero_le j) (Nat.sub_self j)
        · -- (b): No other chain `i' ≠ i` hits `Pset`!
          intro i' hi' m hm
          have hnotP : walkIter N π (i'.val : ZMod N) m ∉ Pset := by
            intro hhitP
            -- Find the MINIMUM `m₀ ≤ m` with `walkIter π (i'.val) m₀ ∈ Pset`.
            have hex : ∃ m₀, m₀ ≤ m ∧ walkIter N π (i'.val : ZMod N) m₀ ∈ Pset := ⟨m, le_refl m, hhitP⟩
            set m₀ := Nat.find hex
            have hm₀_spec : m₀ ≤ m ∧ walkIter N π (i'.val : ZMod N) m₀ ∈ Pset := Nat.find_spec hex
            have hm₀_min : ∀ k < m₀, walkIter N π (i'.val : ZMod N) k ∉ Pset := fun k hk =>
              fun hmem => Nat.find_min hex hk ⟨le_trans (le_of_lt hk) hm₀_spec.1, hmem⟩
            -- Notice `m₀ ≠ 0`, because `(i'.val : ZMod N) ∉ Pset`!
            have hm₀_pos : 0 < m₀ := by
              by_contra h0
              have hm0 : m₀ = 0 := by omega
              have hsi'_in : (i'.val : ZMod N) ∈ Pset := by
                have htmp := hm₀_spec.2
                rw [hm0] at htmp
                exact htmp
              have hsi'_Starts : (i'.val : ZMod N) ∈ Starts :=
                Finset.mem_image_of_mem _ (Finset.mem_univ i')
              simp only [Pset, Q, Qof, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hsi'_in
              rcases hsi'_in with hct | ⟨m₁, _, hm₁⟩ | ⟨m₂, _, hm₂⟩
              · by_cases ht0 : t = 0
                · subst ht0
                  simp only [ct, fwdPos] at hct
                  exact hi' (hStarts_inj hct)
                · have hct_in : ct ∈ Starts := by
                    rw [← hct]; exact hsi'_Starts
                  exact hv_out t (le_refl t) (by omega) hct_in
              · by_cases hm10 : m₁.val = 0
                · simp only [hm10, fwdPos] at hm₁
                  exact hi' (hStarts_inj hm₁.symm)
                · exact hv_out m₁.val (by omega) (by omega) (hm₁ ▸ hsi'_Starts)
              · exact hd_outP (m₂.val + 1) (by omega) (by omega)
                  (hm₂ ▸ Finset.mem_union_left _ hsi'_Starts)
            -- Let `a := m₀ - 1 < T - 1`. Then `π ∈ BadB i' a`, contradicting `π ∉ AllBad`!
            have ha_lt : m₀ - 1 < T - 1 := by omega
            have hbad : π ∈ BadB i' (m₀ - 1) := by
              simp only [BadB, Finset.mem_filter]
              refine ⟨hπ_ext, ?_, ?_, ?_⟩
              · intro k hk hQ
                exact hm₀_min k (by omega) (Finset.mem_insert_of_mem hQ)
              · intro m₁ m₂ hlt hm₂ heq
                obtain ⟨j₀, hj1, hj2, hj3⟩ :=
                  walkIter_mem_cycle_of_eq N π (i'.val : ZMod N) hlt heq m₀ (by omega)
                exact hm₀_min j₀ (by omega) (hj3 ▸ hm₀_spec.2)
              · have h1 : m₀ - 1 + 1 = m₀ := by omega
                rw [h1]; exact hm₀_spec.2
            apply hπ_notbad
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i', m₀ - 1), ?_, hbad⟩)
            simp [hi', ha_lt]
          constructor
          · intro a ha heq
            apply hnotP
            rw [heq, hπ_fwd a (by omega)]
            by_cases hat : a = t
            · subst hat; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨a, by omega⟩, Finset.mem_univ _, rfl⟩))
          · intro b hb heq
            apply hnotP
            rw [heq, hπ_bwd b (by omega)]
            refine Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨j - b - 1, by omega⟩, Finset.mem_univ _, ?_⟩))
            exact bwdPos_congr N ct d (by omega) (by omega) (by change (j - b - 1) + 1 = j - b; omega)
        · -- (c): Tail `c(i, t + 1 .. T - 1)` does not hit `Qb`!
          intro m htm hmT b hb heq
          have hhit_tail : walkIter N π ct (m - t) ∈ Qb := by
            have hwalk_t : walkIter N π ct (m - t) = walkIter N π (i.val : ZMod N) m := by
              have hct_w : ct = walkIter N π (i.val : ZMod N) t := (hπ_fwd t (le_refl t)).symm
              rw [hct_w, ← walkIter_add, Nat.add_sub_of_le (le_of_lt htm)]
            rw [hwalk_t, heq, hπ_bwd b (by omega)]
            refine Finset.mem_image.mpr ⟨⟨j - b - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            exact bwdPos_congr N ct d (by omega) (by omega) (by change (j - b - 1) + 1 = j - b; omega)
          have hex : ∃ d₀, d₀ ≤ m - t ∧ walkIter N π ct d₀ ∈ Qb := ⟨m - t, le_refl _, hhit_tail⟩
          set d₀ := Nat.find hex
          have hd₀_spec : d₀ ≤ m - t ∧ walkIter N π ct d₀ ∈ Qb := Nat.find_spec hex
          have hd₀_min : ∀ k < d₀, walkIter N π ct k ∉ Qb := fun k hk hmem =>
            Nat.find_min hex hk ⟨le_trans (le_of_lt hk) hd₀_spec.1, hmem⟩
          -- `d₀ > 0` because `ct ∉ Qb`!
          have hd₀_pos : 0 < d₀ := by
            by_contra h0
            have h0' : d₀ = 0 := by omega
            have hct_in : ct ∈ Qb := by
              have htmp := hd₀_spec.2
              rw [h0'] at htmp
              exact htmp
            rcases Finset.mem_image.mp hct_in with ⟨m₂, _, hm₂⟩
            exact hd_dist 0 (m₂.val + 1) (Nat.zero_le _) (by omega) (by omega) hm₂.symm
          have ha_lt : d₀ - 1 < T - 1 - t := by omega
          have hbad : π ∈ BadC (d₀ - 1) := by
            simp only [BadC, Finset.mem_filter]
            refine ⟨hπ_ext, ?_, ?_, ?_⟩
            · intro k hk hQ
              rcases Finset.mem_union.mp hQ with hQf | hQb
              · -- If `walkIter π ct k ∈ Qf`, i.e., `c(i, t + k) = c(i, u)` for `u < t`, then the
                -- walk cycles on `{c(i, u), ..., c(i, t + k - 1)}` which is disjoint from `Qb`!
                rcases Finset.mem_image.mp hQf with ⟨u, _, hu⟩
                have hcycle_eq : walkIter N π (i.val : ZMod N) u.val =
                    walkIter N π (i.val : ZMod N) (t + k) := by
                  rw [hπ_fwd u.val (by omega), hu, walkIter_add, hπ_fwd t (le_refl t)]
                obtain ⟨j₀, hj1, hj2, hj3⟩ := walkIter_mem_cycle_of_eq N π (i.val : ZMod N)
                  (by omega : u.val < t + k) hcycle_eq (t + d₀) (by omega)
                have hhit_j₀ : walkIter N π (i.val : ZMod N) j₀ ∈ Qb := by
                  rw [← hj3, walkIter_add, hπ_fwd t (le_refl t)]; exact hd₀_spec.2
                by_cases hj0t : j₀ < t
                · exact Finset.disjoint_left.mp hQfQb_disj
                    (Finset.mem_image.mpr ⟨⟨j₀, hj0t⟩, Finset.mem_univ _,
                      (hπ_fwd j₀ (by omega)).symm⟩) hhit_j₀
                · have hsub : walkIter N π ct (j₀ - t) ∈ Qb := by
                    have hct_w : ct = walkIter N π (i.val : ZMod N) t := (hπ_fwd t (le_refl t)).symm
                    rwa [hct_w, ← walkIter_add, Nat.add_sub_of_le (by omega)]
                  exact hd₀_min (j₀ - t) (by omega) hsub
              · exact hd₀_min k (by omega) hQb
            · intro m₁ m₂ hlt hm₂ heq
              obtain ⟨j₀, hj1, hj2, hj3⟩ :=
                walkIter_mem_cycle_of_eq N π ct hlt heq d₀ (by omega)
              exact hd₀_min j₀ (by omega) (hj3 ▸ hd₀_spec.2)
            · have h1 : d₀ - 1 + 1 = d₀ := by omega
              rw [h1]; exact hd₀_spec.2
          exact hπ_notbad (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨d₀ - 1, Finset.mem_range.mpr ha_lt, hbad⟩))
      · intro m
        have hmem : fwdPos N (i.val : ZMod N) v m.val (by omega) ∈ Q :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
        rw [hπ_agree _ hmem, hτ_fwd m]
      · intro m
        have hmem : bwdPos N ct d (m.val + 1) (by omega) ∈ Q :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
        rw [hπ_agree _ hmem, hτ_bwd m]
    -- Bound `(AllBad).card` using `walk_firstHit_card_le`!
    have hBadB_le : ∀ (i' : Fin K) (a : ℕ), a < T - 1 →
        (N - 3 * T) * (BadB i' a).card ≤ 2 * T * (N - (t + j)).factorial := by
      intro i' a ha
      have h1 := walk_firstHit_card_le N Q τ hτ_inj (i'.val : ZMod N) Pset a (by omega)
      rw [hQ_card] at h1
      calc (N - 3 * T) * (BadB i' a).card
          ≤ (N - (t + j) - a) * (BadB i' a).card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ Pset.card * (N - (t + j)).factorial := h1
        _ ≤ 2 * T * (N - (t + j)).factorial := Nat.mul_le_mul_right _ hPset_le
    have hBadC_le : ∀ (a : ℕ), a < T - 1 - t →
        (N - 3 * T) * (BadC a).card ≤ T * (N - (t + j)).factorial := by
      intro a ha
      have h1 := walk_firstHit_card_le N Q τ hτ_inj ct Qb a (by omega)
      rw [hQ_card, hQb_card] at h1
      calc (N - 3 * T) * (BadC a).card
          ≤ (N - (t + j) - a) * (BadC a).card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ j * (N - (t + j)).factorial := h1
        _ ≤ T * (N - (t + j)).factorial := Nat.mul_le_mul_right _ (by omega)
    have hAllBad_le : (N - 3 * T) * AllBad.card ≤ 3 * K * T ^ 2 * (N - (t + j)).factorial := by
      have h1 : AllBad.card ≤
          (∑ p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
            (BadB p.1 p.2).card) +
          (∑ a ∈ Finset.range (T - 1 - t), (BadC a).card) :=
        le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
      have hsumB : (N - 3 * T) *
          ∑ p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
            (BadB p.1 p.2).card ≤ 2 * K * T ^ 2 * (N - (t + j)).factorial := by
        rw [Finset.mul_sum]
        calc ∑ p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
                (N - 3 * T) * (BadB p.1 p.2).card
            ≤ ∑ _p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
                2 * T * (N - (t + j)).factorial := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_product, Finset.mem_range] at hp
              exact hBadB_le p.1 p.2 hp.2
          _ = ((Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1)).card *
                (2 * T * (N - (t + j)).factorial) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (K * T) * (2 * T * (N - (t + j)).factorial) := by
              refine Nat.mul_le_mul_right _ ?_
              rw [Finset.card_product, Finset.card_range]
              refine Nat.mul_le_mul ?_ (by omega)
              calc (Finset.univ.filter fun i' : Fin K => i' ≠ i).card
                  ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
                _ = K := by simp
          _ = 2 * K * T ^ 2 * (N - (t + j)).factorial := by ring
      have hsumC : (N - 3 * T) * ∑ a ∈ Finset.range (T - 1 - t), (BadC a).card ≤
          K * T ^ 2 * (N - (t + j)).factorial := by
        rw [Finset.mul_sum]
        calc ∑ a ∈ Finset.range (T - 1 - t), (N - 3 * T) * (BadC a).card
            ≤ ∑ _a ∈ Finset.range (T - 1 - t), T * (N - (t + j)).factorial := by
              refine Finset.sum_le_sum fun a ha => hBadC_le a (Finset.mem_range.mp ha)
          _ = (T - 1 - t) * (T * (N - (t + j)).factorial) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ T * (T * (N - (t + j)).factorial) := Nat.mul_le_mul_right _ (by omega)
          _ = T ^ 2 * (N - (t + j)).factorial := by ring
          _ ≤ K * T ^ 2 * (N - (t + j)).factorial := Nat.mul_le_mul_right _ hT2_le
      calc (N - 3 * T) * AllBad.card
          ≤ (N - 3 * T) * ((∑ p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
              (BadB p.1 p.2).card) + ∑ a ∈ Finset.range (T - 1 - t), (BadC a).card) :=
            Nat.mul_le_mul_left _ h1
        _ = (N - 3 * T) * (∑ p ∈ (Finset.univ.filter fun i' : Fin K => i' ≠ i) ×ˢ Finset.range (T - 1),
              (BadB p.1 p.2).card) +
            (N - 3 * T) * ∑ a ∈ Finset.range (T - 1 - t), (BadC a).card := by ring
        _ ≤ 2 * K * T ^ 2 * (N - (t + j)).factorial + K * T ^ 2 * (N - (t + j)).factorial :=
            Nat.add_le_add hsumB hsumC
        _ = 3 * K * T ^ 2 * (N - (t + j)).factorial := by ring
    have hGE_ge_sdiff : (Ext \ AllBad).card ≤ (GoodExt (v, d)).card := by
      have hinj_img : Function.Injective fun π : Equiv.Perm (ZMod N) => (π, xStart (v, d)) :=
        fun _ _ h => (Prod.mk.inj h).1
      rw [← Finset.card_image_of_injective (Ext \ AllBad) hinj_img]
      refine Finset.card_le_card fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨π, hπ, rfl⟩
      exact hgood_mem π hπ
    have hsdiff : Ext.card - AllBad.card ≤ (Ext \ AllBad).card := Finset.le_card_sdiff AllBad Ext
    have hN3T_pos : 0 < N - 3 * T := by omega
    apply Nat.le_of_mul_le_mul_left _ hN3T_pos
    have hcoef : 3 * (N - 3 * T) + 4 * (3 * (K * T ^ 2)) ≤ 4 * (N - 3 * T) := by omega
    have hmul_sdiff : (N - 3 * T) * Ext.card ≤
        (N - 3 * T) * (Ext \ AllBad).card + (N - 3 * T) * AllBad.card := by
      have hadd : Ext.card ≤ (Ext \ AllBad).card + AllBad.card := by omega
      calc (N - 3 * T) * Ext.card
          ≤ (N - 3 * T) * ((Ext \ AllBad).card + AllBad.card) := Nat.mul_le_mul_left _ hadd
        _ = (N - 3 * T) * (Ext \ AllBad).card + (N - 3 * T) * AllBad.card := by ring
    have hAllBad_le' : (N - 3 * T) * AllBad.card ≤ 3 * (K * T ^ 2) * (N - (t + j)).factorial := by
      simpa [mul_assoc] using hAllBad_le
    calc (N - 3 * T) * (3 * (N - (t + j)).factorial)
        = (3 * (N - 3 * T)) * (N - (t + j)).factorial := by ring
      _ ≤ (4 * (N - 3 * T) - 4 * (3 * (K * T ^ 2))) * (N - (t + j)).factorial :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 * ((N - 3 * T) * (GoodExt (v, d)).card) := by
          have h4ext : 4 * ((N - 3 * T) * (N - (t + j)).factorial) ≤
              4 * ((N - 3 * T) * (Ext \ AllBad).card) +
                4 * (3 * (K * T ^ 2) * (N - (t + j)).factorial) := by
            conv_lhs => rw [← hExt_card]
            calc 4 * ((N - 3 * T) * Ext.card)
                ≤ 4 * ((N - 3 * T) * (Ext \ AllBad).card + (N - 3 * T) * AllBad.card) :=
                  Nat.mul_le_mul_left 4 hmul_sdiff
              _ = 4 * ((N - 3 * T) * (Ext \ AllBad).card) + 4 * ((N - 3 * T) * AllBad.card) := by
                  ring
              _ ≤ 4 * ((N - 3 * T) * (Ext \ AllBad).card) +
                    4 * (3 * (K * T ^ 2) * (N - (t + j)).factorial) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left 4 hAllBad_le') _
          have hsub_le : (4 * (N - 3 * T) - 4 * (3 * (K * T ^ 2))) * (N - (t + j)).factorial =
              4 * ((N - 3 * T) * (N - (t + j)).factorial) -
                4 * (3 * (K * T ^ 2) * (N - (t + j)).factorial) := by
            rw [Nat.sub_mul]
            congr 1 <;> ring
          rw [hsub_le]
          have h4ge := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (N - 3 * T) hGE_ge_sdiff)
          omega
      _ = (N - 3 * T) * (4 * (GoodExt (v, d)).card) := by ring
  -- Step 4: Combine `hCore_card`, `prod_falling_lower_bound`, and `hGE_card`!
  have hsub_GH : Core.biUnion GoodExt ⊆ GoodHit N K T i t j := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨vd, _, hp'⟩
    exact (Finset.mem_filter.mp hp').1
  have h4GH : 3 * (Core.card * (N - (t + j)).factorial) ≤ 4 * (GoodHit N K T i t j).card := by
    calc 3 * (Core.card * (N - (t + j)).factorial)
        = ∑ _vd ∈ Core, 3 * (N - (t + j)).factorial := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ vd ∈ Core, 4 * (GoodExt vd).card := Finset.sum_le_sum hGE_card
      _ = 4 * ∑ vd ∈ Core, (GoodExt vd).card := (Finset.mul_sum _ _ _).symm
      _ = 4 * (Core.biUnion GoodExt).card := by rw [Finset.card_biUnion hGE_disj]
      _ ≤ 4 * (GoodHit N K T i t j).card := Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_GH)
  -- Apply `prod_falling_lower_bound` with `r = t + j < 2 * T`:
  set r := t + j
  have hr_lt : r < 2 * T := by omega
  have hKr : K + 2 * r ≤ N := by omega
  have hfall := prod_falling_lower_bound (N := N) (K := K) (r := r) hKr
  have hfall_core : (N - r - r * (K + r)) * N.factorial ≤
      (N - r) * (Core.card * (N - r).factorial) :=
    le_trans hfall (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCore_card))
  -- Show `4 * N ≤ 5 * (N - r - r * (K + r))`!
  have hr_prod : r * (K + r) ≤ 6 * (K * T ^ 2) := by
    have h1 : r * (K + r) ≤ (2 * T) * (K + 2 * T) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * T) * (K + 2 * T) = 2 * (K * T) + 4 * T ^ 2 := by ring
    omega
  have h54 : 4 * N ≤ 5 * (N - r - r * (K + r)) := by omega
  have hNpos : 0 < N := by omega
  -- Finish: `20 * N * GoodHit ≥ 12 * N * N!`, so `2 * GoodHit ≥ N!`!
  have h5core : 4 * N.factorial ≤ 5 * (Core.card * (N - r).factorial) := by
    apply Nat.le_of_mul_le_mul_left _ hNpos
    calc N * (4 * N.factorial)
        = (4 * N) * N.factorial := by ring
      _ ≤ (5 * (N - r - r * (K + r))) * N.factorial := Nat.mul_le_mul_right _ h54
      _ = 5 * ((N - r - r * (K + r)) * N.factorial) := by ring
      _ ≤ 5 * ((N - r) * (Core.card * (N - r).factorial)) := Nat.mul_le_mul_left 5 hfall_core
      _ ≤ 5 * (N * (Core.card * (N - r).factorial)) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (by omega))
      _ = N * (5 * (Core.card * (N - r).factorial)) := by ring
  have h12 : 12 * N.factorial ≤ 20 * (GoodHit N K T i t j).card := by
    calc 12 * N.factorial
        = 3 * (4 * N.factorial) := by ring
      _ ≤ 3 * (5 * (Core.card * (N - r).factorial)) := Nat.mul_le_mul_left 3 h5core
      _ = 5 * (3 * (Core.card * (N - r).factorial)) := by ring
      _ ≤ 5 * (4 * (GoodHit N K T i t j).card) := Nat.mul_le_mul_left 5 h4GH
      _ = 20 * (GoodHit N K T i t j).card := by ring
  omega

/-- **Bernstein–Lange / Hellman Chain-Merge Preprocessing Ceiling (`Ω(K * T² / N)`):**
For any `N ≥ 1`, any label space `L` with `|L| = N`, any `K, T ≥ 1` with `40 * K * T² ≤ N`,
and any advice budget `S` storing `K` endpoint pairs (`N ^ (2 * K) ≤ 2 ^ S`), the explicit
adversary `chainMergeAdversary N hL K T S hS` makes `2 * T` online queries and wins on at least
`(K * T² / 2) * N!` pairs `(σ, x)` (i.e., `Pr[win] ≥ K * T² / (2 * N)`). -/
theorem bernstein_lange_chain_merge_ceiling {L : Type} [Fintype L] [DecidableEq L]
    (hL : Fintype.card L = N) {K T S : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hKT : 40 * K * T ^ 2 ≤ N) (hS : N ^ (2 * K) ≤ 2 ^ S) :
    K * T ^ 2 * Fintype.card (ZMod N ≃ L) ≤
      2 * aiTotalWinCount (chainMergeAdversary N hL K T S hS) := by
  classical
  let A := chainMergeAdversary N hL K T S hS
  let h : L ≃ ZMod N := (Fintype.equivFinOfCardEq hL).trans (ZMod.finEquiv N).toEquiv
  -- Re-index `σ : ZMod N ≃ L` via the bijection `σ ↦ σ.trans h : Equiv.Perm (ZMod N)`.
  let ePerm : (ZMod N ≃ L) ≃ Equiv.Perm (ZMod N) :=
    Equiv.equivCongr (Equiv.refl (ZMod N)) h
  have hcard_eq : Fintype.card (ZMod N ≃ L) = N.factorial := by
    rw [Fintype.card_congr ePerm, Fintype.card_perm, ZMod.card]
  rw [hcard_eq]
  -- Define winning pairs on `Equiv.Perm (ZMod N) × ZMod N`:
  let WinPerm : Finset (Equiv.Perm (ZMod N) × ZMod N) :=
    Finset.univ.filter fun p =>
      ∃ (i : Fin K) (t j : ℕ), t < T ∧ j < T ∧
        walkIter N p.1 p.2 j = walkIter N p.1 (i.val : ZMod N) t
  -- Step 1: `WinPerm.card ≤ aiTotalWinCount A`.
  have hWin_le : WinPerm.card ≤ aiTotalWinCount A := by
    have hsum_perm : WinPerm.card =
        ∑ π : Equiv.Perm (ZMod N),
          (Finset.univ.filter fun x : ZMod N =>
            ∃ (i : Fin K) (t j : ℕ), t < T ∧ j < T ∧
              walkIter N π x j = walkIter N π (i.val : ZMod N) t).card := by
      have hbi : WinPerm =
          (Finset.univ : Finset (Equiv.Perm (ZMod N))).biUnion fun π =>
            (Finset.univ.filter fun x : ZMod N =>
              ∃ (i : Fin K) (t j : ℕ), t < T ∧ j < T ∧
                walkIter N π x j = walkIter N π (i.val : ZMod N) t).image fun x => (π, x) := by
        ext ⟨π, x⟩
        simp only [WinPerm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        exact ⟨fun h => ⟨π, x, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro π₁ _ π₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨π, x⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, h1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2⟩
        exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    rw [hsum_perm]
    unfold aiTotalWinCount onlineWinCount
    rw [← Equiv.sum_comp ePerm]
    refine Finset.sum_le_sum fun σ _ => ?_
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact chainMergeAdversary_wins_of_hit N hL K T S hS σ x hx
  -- Step 2: The pairwise-disjoint union of all `K * T²` sets `GoodHit N K T i t j` lies in `WinPerm`!
  let UnionGood := (Finset.univ : Finset (Fin K × Fin T × Fin T)).biUnion
    fun q => GoodHit N K T q.1 q.2.1.val q.2.2.val
  have hUnion_sub : UnionGood ⊆ WinPerm := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨⟨i, t, j⟩, _, hgood⟩
    simp only [GoodHit, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
    simp only [WinPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, t.val, j.val, t.isLt, j.isLt, hgood.2.2.2.1⟩
  have h2Union : K * T ^ 2 * N.factorial ≤ 2 * UnionGood.card := by
    rw [Finset.card_biUnion (goodHit_pairwiseDisjoint N K T), Finset.mul_sum]
    calc K * T ^ 2 * N.factorial
        = (Finset.univ : Finset (Fin K × Fin T × Fin T)).card * N.factorial := by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      _ = ∑ _q : Fin K × Fin T × Fin T, N.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q : Fin K × Fin T × Fin T, 2 * (GoodHit N K T q.1 q.2.1.val q.2.2.val).card :=
          Finset.sum_le_sum fun q _ => card_goodHit_ge N hK hT hKT q.1 q.2.1.isLt q.2.2.isLt
  exact le_trans h2Union (Nat.mul_le_mul_left 2 (le_trans (Finset.card_le_card hUnion_sub) hWin_le))

end ChainMerge

/-! ## 3. Concrete Balanced Instantiation on Bitcoin's `secp256k1` (Closing the `n^(1/3)` Vise) -/

/-- Pure abstract scaling lemma (avoids unfolding `Secp256k1.n.factorial` in the kernel!). -/
private theorem scale_win_bound {C W K T N M : ℕ}
    (h1 : K * T ^ 2 * C ≤ 2 * W) (h2 : 2 * N ≤ M * (K * T ^ 2)) :
    C * N ≤ M * W := by
  have h3 : 2 * (C * N) ≤ 2 * (M * W) := by
    calc 2 * (C * N)
        = C * (2 * N) := by ring
      _ ≤ C * (M * (K * T ^ 2)) := Nat.mul_le_mul_left C h2
      _ = M * (K * T ^ 2 * C) := by ring
      _ ≤ M * (2 * W) := Nat.mul_le_mul_left M h1
      _ = 2 * (M * W) := by ring
  omega

/-- Pure abstract bit-budget helper: if `N < 2 ^ b`, then `N ^ (2 * K) ≤ 2 ^ (2 * b * K)`. -/
private theorem pow_le_two_pow_budget {N b K : ℕ} (hN : N ≤ 2 ^ b) :
    N ^ (2 * K) ≤ 2 ^ (2 * b * K) := by
  calc N ^ (2 * K)
      ≤ (2 ^ b) ^ (2 * K) := Nat.pow_le_pow_left hN (2 * K)
    _ = 2 ^ (b * (2 * K)) := (pow_mul 2 b (2 * K)).symm
    _ = 2 ^ (2 * b * K) := by ring_nf

/-- **Bitcoin `secp256k1` Balanced Bernstein–Lange Preprocessing Ceiling (`S = T_online = 2 ^ 87`):**
There exists an explicit AI-GGM adversary on Bitcoin's exact curve `secp256k1` using **exactly
balanced** cheat-sheet size `S = 2 ^ 87` bits (`K = 2 ^ 78` stored endpoints) and `T = 2 ^ 87`
online group operations (`2 * 2 ^ 86`) that achieves unconditional constant win rate **`≥ 1 / 129`**
(`129 * aiTotalWinCount ≥ |S_n| * n`)!

Combined with `AIGenericFloor.secp256k1_ai_ggm_balanced_129_gt_2pow81` (`T > 2 ^ 81` at matched
`Pr ≥ 1/129`, and `T > 2 ^ 83` at `Pr ≥ 1/2`), this pins Bitcoin's exact preprocessing-generic
complexity between `2 ^ 81` and `2 ^ 87` in the identical `AIGenericAdversary` model — sealing the
`n^(1/3)` AI-GGM exponent from BOTH sides! -/
theorem secp256k1_bernstein_lange_ceiling (L : Type) [Fintype L] [DecidableEq L]
    (hL : Fintype.card L = Secp256k1.n) :
    ∃ A : AIGenericAdversary Secp256k1.n L (2 ^ 87) (2 ^ 87),
      Fintype.card (ZMod Secp256k1.n ≃ L) * Secp256k1.n ≤ 129 * aiTotalWinCount A := by
  have hS : Secp256k1.n ^ (2 * 2 ^ 78) ≤ 2 ^ (2 ^ 87) := by
    have h1 := pow_le_two_pow_budget (N := Secp256k1.n) (b := 256) (K := 2 ^ 78) (by decide)
    have h2 : 2 * 256 * 2 ^ 78 = 2 ^ 87 := by decide
    rwa [h2] at h1
  have hT_eq : 2 * 2 ^ 86 = 2 ^ 87 := by decide
  have hceil := bernstein_lange_chain_merge_ceiling Secp256k1.n hL
    (K := 2 ^ 78) (T := 2 ^ 86) (S := 2 ^ 87) (by decide) (by decide) (by decide) hS
  refine ⟨hT_eq ▸ chainMergeAdversary Secp256k1.n hL (2 ^ 78) (2 ^ 86) (2 ^ 87) hS, ?_⟩
  cases hT_eq
  exact scale_win_bound hceil (by decide)

end RhoFloor.CircuitCeilings
