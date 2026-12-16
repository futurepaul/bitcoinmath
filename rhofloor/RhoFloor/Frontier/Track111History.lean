module
public import RhoFloor.Frontier.Track111Spectrum
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- The more frequent blocks in this weight class precede the chosen block.
Mass is the size of the prefix fiber before extending. -/
theorem rank_loss {B : Type} (before : Finset B) (freq : B → ℕ) (chosen : B)
    (ahead : ∀ x ∈ before, freq chosen ≤ freq x)
    (rare : 2^48 ≤ before.card) :
    2^48 * freq chosen ≤ ∑ x ∈ before, freq x := by
  have h := sum_le_sum (s := before) ahead
  rw [sum_const,smul_eq_mul] at h
  exact (Nat.mul_le_mul_right _ rare).trans h

theorem history_budget (T : ℕ) (mass count : ℕ → ℕ)
    (init : mass 0 ≤ 2^(32*T)) (zero : count 0 = 0) (last : 0 < mass T)
    (step : ∀ i < T, mass (i+1)*2^(48*count (i+1)) ≤ mass i*2^(48*count i)) :
    3*count T ≤ 2*T := by
  have h (j : ℕ) (hj : j ≤ T) : mass j*2^(48*count j) ≤ 2^(32*T) := by
    induction j with
    | zero => simpa [zero] using init
    | succ j ih => exact (step j hj).trans (ih (by omega))
  have pow := (Nat.le_mul_of_pos_left (2^(48*count T)) last).trans (h T le_rfl)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow
  omega

theorem rank_states (T : ℕ) :
    65*2^48 < 2^55 ∧ (T+1)*65*2^64 ≤ 2^(Nat.clog 2 (T+1)+71) := by
  refine ⟨by decide,?_⟩
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (by decide)

theorem weight_permutation {I : Type} (σ : Equiv.Perm I) (word : I → Bool) :
    (fun i => (word ∘ σ) (σ.symm i)) = word := by
  ext
  simp

theorem history_language {X : Type} [DecidableEq X] {T : ℕ}
    (L : Finset X) (bucket : Finset (Fin T) → Finset X)
    (assign : ∀ x ∈ L, ∃ e : Finset (Fin T), 3*e.card ≤ 2*T ∧ x ∈ bucket e)
    (codes : ∀ e, (bucket e).card ≤ (2^64)^e.card * (2^55)^(T-e.card)) :
    L.card ≤ 2^(62*T) ∧ 32*(64*T-62*T) = 64*T := by
  let R := univ.filter fun e : Finset (Fin T) => 3*e.card ≤ 2*T
  have h : L ⊆ R.biUnion bucket := by
    intro x hx
    obtain ⟨e,he,hb⟩ := assign x hx
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,hb⟩
  refine ⟨((card_le_card h).trans card_biUnion_le).trans ?_,by omega⟩
  calc
    _ ≤ ∑ _e ∈ R, 2^(61*T) := by
      apply sum_le_sum
      intro e he
      apply (codes e).trans
      rw [← pow_mul,← pow_mul,← pow_add]
      have := (mem_filter.mp he).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^T * 2^(61*T) := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      simpa using card_le_univ R
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem fiber_pairs {I : Type} [Fintype I] (size : I → ℕ) (q : ℕ)
    (enough : q + Fintype.card I ≤ ∑ i, size i) :
    q ≤ 2 * (∑ i, size i / 2) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    show size i ≤ 2*(size i/2)+1 by omega
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at h
  omega

/-- Partition each side into sixteen equal classes. Some cell already
has the required density, without random sampling. -/
theorem two_hash_cell {K M q : ℕ} (edges : Fin 16 × Fin 16 → ℕ)
    (sumEdges : ∑ i, edges i = M) (scale : 64*K ≤ M) (block : K = 4*q)
    (div : 16 ∣ K) :
    ∃ i, M ≤ 256*edges i ∧ q ≤ edges i ∧ 2*(K/16) = q/2 := by
  obtain ⟨i,_,best⟩ := exists_max_image univ edges univ_nonempty
  have h := sum_le_sum best
  rw [sumEdges,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at h
  exact ⟨i,h,by omega,by omega⟩

theorem endpoint_rank {Y : Type} [AddCommGroup Y] [Module Bit Y] {K : ℕ}
    (A : (Fin (K/16) × Bool → Bit) →ₗ[Bit] Y) :
    Module.finrank Bit (LinearMap.range A) ≤ K/8 := by
  have h := LinearMap.finrank_range_le A
  rw [Module.finrank_pi, Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

end RhoFloor.Track111
