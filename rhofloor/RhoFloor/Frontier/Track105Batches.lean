module
public import RhoFloor.Frontier.Track105Growth
public import RhoFloor.Frontier.Track105Bank

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

variable {X : Type} [DecidableEq X]

def joint (pool : Finset X) (fail : ℕ → Finset X) (S : Finset ℕ) : Finset X :=
  pool.filter (fun x => ∀ i ∈ S, x ∈ fail i)

/-- Conditional probabilities in integer counts. The bound is imposed before
conditioning on global success. Empty histories need no division. -/
theorem specified_failures (pool : Finset X) (fail : ℕ → Finset X) (p n : ℕ)
    (step : ∀ i < n, ∀ S ⊆ range i,
      (joint pool fail (insert i S)).card * 2^p ≤ (joint pool fail S).card)
    (S : Finset ℕ) (inside : S ⊆ range n) :
    (joint pool fail S).card * 2^(p*S.card) ≤ pool.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S.Nonempty
    · let i := S.max' emp
      have hi : i ∈ S := max'_mem S emp
      have small : S.erase i ⊆ range i := by
        intro k hk
        obtain ⟨ne,mem⟩ := mem_erase.mp hk
        exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ mem) ne)
      have h := step i (mem_range.mp (inside hi)) _ small
      rw [insert_erase hi] at h
      have sub := ih _ (erase_ssubset hi) ((erase_subset _ _).trans inside)
      rw [← card_erase_add_one hi,mul_add,mul_one,pow_add,mul_comm (_^_ : ℕ) (2^p),← mul_assoc]
      exact (Nat.mul_le_mul_right _ h).trans sub
    rw [not_nonempty_iff_eq_empty.mp emp]; simp [joint]

theorem failure_union (pool bad : Finset X) (fail : ℕ → Finset X) (p n k : ℕ)
    (step : ∀ i < n, ∀ S ⊆ range i,
      (joint pool fail (insert i S)).card * 2^p ≤ (joint pool fail S).card)
    (cover : ∀ x ∈ bad, ∃ S ⊆ range n, S.card = k ∧ x ∈ joint pool fail S) :
    bad.card * 2^(p*k) ≤ 2^n * pool.card := by
  let A := (range n).powersetCard k
  have le : bad ⊆ A.biUnion (joint pool fail) := by
    intro x hx
    obtain ⟨S,sub,eq,hit⟩ := cover x hx
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨sub,eq⟩,hit⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card le).trans card_biUnion_le)).trans
  rw [sum_mul]
  have bound : A.card ≤ 2^n := by
    simpa using card_le_card (show A ⊆ (range n).powerset from
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_right _ bound)
  apply sum_le_card_nsmul
  intro S hs
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
  rw [← eq]
  exact specified_failures pool fail p n step _ sub

theorem batch_exponent (w t : ℕ) (large : 8 ≤ t) (wide : 4*t ≤ w) :
    2*w+t*w ≤ 2*((t-1)*(w-t)) := by
  have eq : (t-1)*(w-t)+w+t*t = t*w+t := by
    have m : w-t+t = w := by omega
    have l : t-1+1 = t := by omega
    nlinarith [congrArg (fun v => v*w) l,congrArg (fun v => (t-1)*v) m]
  nlinarith [Nat.mul_le_mul_left t wide,Nat.mul_le_mul_right w large]

theorem compressed_bank (pool bad : Finset X) (fail : ℕ → Finset X) (t h : ℕ)
    (step : ∀ i < h, ∀ S ⊆ range i,
      (joint pool fail (insert i S)).card * 2^t ≤ (joint pool fail S).card)
    (miss : ∀ x ∈ bad, x ∈ pool ∧
      t + #{i ∈ range h | x ∈ fail i} ≥ h) :
    bad.card * 2^(t*(h-t)) ≤ 2^h * pool.card := by
  apply failure_union _ _ _ _ _ _ step
  intro x hx
  obtain ⟨mem,le⟩ := miss x hx
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq (s := (range h).filter fun i => x ∈ fail i)
    (show h-t ≤ _ by omega)
  exact ⟨S,sub.trans (filter_subset _ _),eq,mem_filter.mpr ⟨mem,fun i hi => (mem_filter.mp (sub hi)).2⟩⟩

omit [DecidableEq X] in
theorem unconditioned_activity (pool : Finset X) (active stalled : X → Prop)
    [DecidablePred active] [DecidablePred stalled] (t : ℕ)
    (bound : #{x ∈ pool | active x ∧ stalled x} * 2^t ≤ #{x ∈ pool | active x}) :
    #{x ∈ pool | active x ∧ stalled x} * 2^t ≤ pool.card :=
  bound.trans (card_filter_le _ _)

/-- P is frozen for this stage, whereas the test for missing columns uses U i. -/
theorem frozen_source (P Q : Finset (Finset X)) (U : ℕ → Finset (Finset X))
    (growing : Monotone U) (i j t : ℕ) (le : i ≤ j) :
    P.filter (fun p => decide (2*t ≤ (missingPairs p Q (U j)).card)) ⊆
    P.filter (fun p => decide (2*t ≤ (missingPairs p Q (U i)).card)) := by
  intro p hp
  simp only [mem_filter,decide_eq_true_eq] at *
  exact ⟨hp.1,deficiency_mono t p Q _ _ (growing le) hp.2⟩

theorem scales_bill (L : ℕ) (η n seed : ℝ) (b : ℕ → ℝ)
    (initial : seed ≤ (1+η/4)*n+1) (slack : 8 ≤ η*n)
    (pools : ∀ j < L, b j ≤ η*n/32 *
      (1/((j:ℝ)+1)^2 + 1/((↑(L-1-j):ℝ)+1)^2)) :
    seed + 3 * ∑ j ∈ range L, b j ≤ (1+η)*n := by
  let f := fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2
  have cap : (∑ j ∈ range L, f j) ≤ 2 := by
    suffices (∑ j ∈ range L, f j) ≤ 2 - 2/((L:ℝ)+1) by
      exact this.trans (sub_le_self _ (by positivity))
    have step (j : ℕ) : f j ≤ 2/((j:ℝ)+1)-2/((↑(j+1):ℝ)+1) := by
      unfold f
      push_cast
      field_simp
      linarith
    have e := sum_le_sum (s := range L) (fun i _ => step i)
    rw [sum_range_sub' (fun i => 2/((i:ℝ)+1))] at e
    simpa using e
  have e := sum_le_sum (s := range L) (fun i hi => pools i (mem_range.mp hi))
  change (∑ j ∈ range L, b j) ≤ ∑ j ∈ range L, η*n/32 * (f j+f (L-1-j)) at e
  rw [← mul_sum,sum_add_distrib,sum_range_reflect] at e
  linarith [mul_le_mul_of_nonneg_left cap (show 0 ≤ η*n by linarith)]

theorem compression_step {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (P Z : Submodule (ZMod 2) V) (t : ℕ)
    (density : 2*t ≤ finrank (ZMod 2) P) (low : finrank (ZMod 2) Z ≤ t) :
    Nat.card ↥(P ⊓ Z) * 2^t ≤ Nat.card P := by
  have dim := Submodule.finrank_mono (show P ⊓ Z ≤ Z from inf_le_right)
  have card (S : Submodule (ZMod 2) V) : Nat.card S = 2^finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card,ZMod.card]
  rw [card,card,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Apply the same conditional union bound to whole batches, counting misses
of degree increments jointly over 2D attempts. -/
theorem missed_level (pool bad : Finset X) (fail : ℕ → Finset X) (D t w : ℕ)
    (step : ∀ i < 2*D, ∀ S ⊆ range i,
      (joint pool fail (insert i S)).card * 2^(t*w/2) ≤ (joint pool fail S).card)
    (miss : ∀ x ∈ bad, x ∈ pool ∧ #{i ∈ range (2*D) | x ∉ fail i} < D) :
    bad.card * 2^((t*w/2)*D) ≤ 2^(2*D)*pool.card := by
  apply failure_union _ _ _ _ _ _ step
  intro x hx
  obtain ⟨mem,le⟩ := miss x hx
  have h := card_filter_add_card_filter_not (s := range (2*D)) (fun i => x ∈ fail i)
  rw [card_range] at h
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq (s := (range (2*D)).filter fun i => x ∈ fail i)
    (show D ≤ _ by omega)
  exact ⟨S,sub.trans (filter_subset _ _),eq,mem_filter.mpr ⟨mem,fun i hi => (mem_filter.mp (sub hi)).2⟩⟩

theorem active_failure_bound (pool bad : Finset X) (active failed : ℕ → Finset X)
    (b t w T r : ℕ) (counts : ∀ x ∈ bad, x ∈ pool ∧ w ≤ #{i ∈ range b | x ∈ active i})
    (progress : ∀ x ∈ bad, #{i ∈ range b | x ∈ active i ∧ x ∉ failed i} ≤ T*r)
    (step : ∀ i < b, ∀ S ⊆ range i,
      (joint pool (fun j => active j ∩ failed j) (insert i S)).card * 2^t ≤
      (joint pool (fun j => active j ∩ failed j) S).card) :
    bad.card * 2^(t*(w-T*r)) ≤ 2^b * pool.card := by
  apply failure_union _ _ _ _ _ _ step
  intro x hx
  obtain ⟨mem,le⟩ := counts x hx
  have hi := progress x hx
  have h := card_filter_add_card_filter_not
    (s := (range b).filter (fun i => x ∈ active i)) (fun i => x ∈ failed i)
  rw [filter_filter,filter_filter] at h
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq
    (s := (range b).filter fun i => x ∈ active i ∧ x ∈ failed i)
    (show w-T*r ≤ _ by omega)
  exact ⟨S,sub.trans (filter_subset _ _),eq,mem_filter.mpr
    ⟨mem,fun i hi => mem_inter.mpr (mem_filter.mp (sub hi)).2⟩⟩

end RhoFloor.Track105
