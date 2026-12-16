module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

abbrev Table (M : ℕ) := Fin M → Bool
abbrev Answers (N Q : ℕ) := Fin Q → Fin (2^N+1)

variable {M N Q B : ℕ}

def changes (x y : Table M) := univ.filter fun i => x i ≠ y i

theorem record_bound {R : Type} [Fintype R] (record : Table M → R) (d : ℕ)
    (near : ∀ x y, record x = record y → (changes x y).card ≤ d) :
    2^M ≤ Fintype.card R * ∑ j ∈ range (d+1), M.choose j := by
  let ball := (range (d+1)).biUnion fun j => powersetCard j (univ : Finset (Fin M))
  have bound : ball.card ≤ ∑ j ∈ range (d+1), M.choose j := by
    apply card_biUnion_le.trans
    simp
  let center : R → Table M := Function.invFun record
  have hit (x : Table M) : changes x (center (record x)) ∈ ball := by
    have eq : record (center (record x)) = record x := Function.invFun_eq ⟨x,rfl⟩
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (near x _ eq.symm)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  let code (x : Table M) : R × ball := (record x,⟨_,hit x⟩)
  have inj : Function.Injective code := by
    intro x y h
    have e : record x = record y := congrArg Prod.fst h
    have f : changes x (center (record x)) = changes y (center (record y)) :=
      congrArg (fun z : R × ball => z.2.val) h
    rw [e] at f
    funext i
    have g := Finset.ext_iff.mp f i
    simp only [changes,mem_filter,mem_univ,true_and] at g
    exact (show ∀ a b c : Bool, (a ≠ c ↔ b ≠ c) → a = b by decide) _ _ _ g
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_coe] at h
  simpa [Table] using h.trans (Nat.mul_le_mul_left _ bound)

def contribution (S : Finset (Fin M)) (y : Table M) : Fin (M+1) :=
  ⟨#{j ∈ S | y j},Nat.lt_succ_of_le ((card_filter_le _ _).trans
    (by simpa using card_le_univ S))⟩

/-- Answers are checked against their own transcript. The Y query and the
contribution of all other tags can depend on the preceding answers. The
argument even works for arbitrary simultaneous consistency constraints. -/
theorem adaptive_splice {Aux : Type} (d : ℕ)
    (query : Table B → Answers N Q → Fin Q → Finset (Fin M))
    (other : Table M → Aux → Table B → Answers N Q → Fin Q → ℕ)
    (accept : Table B → Answers N Q → Prop)
    (complete : ∀ x, ∃ a g t, accept g t ∧ ∀ i,
      (t i).val = other x a g t i + (contribution (query g t i) x).val)
    (sound : ∀ x y a g t, accept g t → (∀ i,
      (t i).val = other x a g t i + (contribution (query g t i) y).val) →
      (changes x y).card ≤ d) :
    2^M ≤ 2^B*(2^N+1)^Q*(M+1)^Q*(∑ j ∈ range (d+1), M.choose j) := by
  choose a g t h using complete
  let tag (x : Table M) (i : Fin Q) := contribution (query (g x) (t x) i) x
  let record (x : Table M) := ((g x,t x),tag x)
  have near (x y : Table M) (eq : record x = record y) : (changes x y).card ≤ d := by
    obtain ⟨p,e⟩ := Prod.mk.inj eq
    obtain ⟨eg,et⟩ := Prod.mk.inj p
    apply sound x y (a x) (g x) (t x) (h x).1
    intro i
    have hi := congrFun e i
    unfold tag at hi
    rw [← eg,← et] at hi
    rw [← hi]
    exact (h x).2 i
  simpa [Table,Answers] using record_bound record d near

theorem splice_witness : ∀ x y : Table 2, (∀ i, contribution {i} x = contribution {i} y) →
    x = y := by
  intro x y h
  funext i
  have e := congrArg Fin.val (h i)
  by_cases hx : x i <;> by_cases hy : y i <;> simp_all [contribution,filter_singleton]

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
  [Fintype (Dual Bit V)]

theorem simultaneous_balance {I : Type} [Fintype I] (W : I → Submodule Bit V)
    (small : ∑ i, (2:ℝ)^(-(finrank Bit (W i):ℝ)) < 1) :
    ∃ r : Dual Bit V, ∀ i, ∀ x : V,
      ∑ y : W i, signBit (r (x+y.val)) = 0 := by
  let bad (i : I) := univ.filter fun r : Dual Bit V => r ∈ (W i).dualAnnihilator
  have count (i : I) : ((bad i).card:ℝ) = Fintype.card (Dual Bit V) *
      (2:ℝ)^(-(finrank Bit (W i):ℝ)) := by
    have e : (bad i).card = Fintype.card (W i).dualAnnihilator := by
      simp [bad,Fintype.card_subtype]
    rw [e,Real.rpow_neg (by norm_num),Real.rpow_natCast,← div_eq_mul_inv,
      eq_div_iff (by positivity)]
    have eq : Fintype.card (W i).dualAnnihilator * 2^finrank Bit (W i) =
        Fintype.card (Dual Bit V) := by
      rw [Module.card_eq_pow_finrank (K := Bit) (V := (W i).dualAnnihilator),
        Module.card_eq_pow_finrank (K := Bit) (V := Dual Bit V),Subspace.dual_finrank_eq,
        show Fintype.card Bit = 2 by simp [Bit,ZMod.card],← pow_add,add_comm,
        Subspace.finrank_add_finrank_dualAnnihilator_eq]
    exact_mod_cast eq
  have bound : ∑ i, (bad i).card < Fintype.card (Dual Bit V) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    simp_rw [count,← mul_sum]
    exact mul_lt_of_lt_one_right (by positivity) small
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset (Dual Bit V)).card by
      rw [card_univ]; exact card_biUnion_le.trans_lt bound)
  refine ⟨r,fun i x => ?_⟩
  have nz : r.comp (W i).subtype ≠ 0 := by
    intro zero
    apply hr
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,
      (Submodule.mem_dualAnnihilator _).mpr (fun v hv => DFunLike.congr_fun zero ⟨v,hv⟩)⟩⟩
  have h := orthogonal (r.comp (W i).subtype)
  simp only [map_add,Track105.sign_sum,← mul_sum]
  simpa [nz] using congrArg (fun t => signBit (r x)*t) h

end
end RhoFloor.Track110
