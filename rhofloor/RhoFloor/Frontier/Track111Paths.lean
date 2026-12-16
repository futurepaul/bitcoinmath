module
public import RhoFloor.Frontier.Track111Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Prefixes and suffixes carry fixed coordinate labels. Any pair meeting
at the vertex must concatenate to a complete, repetition-free path. -/
theorem visited_fixed {I P S : Type} [Nonempty S] (past : P → Set I) (future : S → Set I)
    (splice : ∀ p s, Disjoint (past p) (future s) ∧ past p ∪ future s = Set.univ)
    (a b : P) : past a = past b := by
  let s := Classical.arbitrary S
  have eq (p : P) : past p = (future s)ᶜ := by
    obtain ⟨h,u⟩ := splice p s
    exact (isCompl_iff.mpr ⟨h, codisjoint_iff.mpr u⟩).symm.compl_eq.symm
  rw [eq a,eq b]

theorem interval_fixed {I : Type} (u v path : Set I) (dis : Disjoint u path)
    (arrive : u ∪ path = v) : path = v \ u := by
  rw [← arrive]
  ext x
  have : x ∈ u → x ∈ path → False := fun h => Set.disjoint_left.mp dis h
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

theorem suffix_avoids_union {I P : Type} (hist : P → Set I) (tail : Set I)
    (splice : ∀ p, Disjoint (hist p) tail) : Disjoint (⋃ p, hist p) tail :=
  Set.disjoint_iUnion_left.mpr splice

theorem completion_edge {I : Type} (u v J : Set I) (fresh : Disjoint u J)
    (extendsTo : u ∪ J ⊆ v) :
    Disjoint u (J ∪ (v \ (u ∪ J))) ∧ u ∪ (J ∪ (v \ (u ∪ J))) = v := by
  constructor
  · apply Set.disjoint_left.mpr
    intro i hu hj
    exact hj.elim (Set.disjoint_left.mp fresh hu) fun h => h.2 (.inl hu)
  rw [← Set.union_assoc, Set.union_sdiff_cancel extendsTo]

theorem dummy_free {I : Type} (p d : Set I) (label x : I → Bool) :
    (∀ i ∈ p, x i = label i) ↔
    ∃ y : I → Bool, (∀ i ∈ p, x i = label i) ∧ ∀ i ∈ d, x i = y i :=
  ⟨fun h => ⟨x,h,fun _ _ => rfl⟩, fun ⟨_,h,_⟩ => h⟩

theorem completion_size (E M : ℕ) (steps : Fin E → ℕ) (last : ℕ)
    (short : ∀ i, steps i ≤ M) (endcap : last ≤ M) :
    (∑ i, steps i) + last ≤ M*(E+1) := by
  have h := sum_le_sum (s := univ) fun i _ => short i
  simpa [mul_add,mul_comm] using Nat.add_le_add h endcap

theorem overshoot (a b x y Q t : ℕ) (start : a ≤ x) (stop : y ≤ b+Q)
    (gap : b ≤ a+t) (small : Q ≤ t) : y-x ≤ 2*t := by omega

theorem overshoot_width (W Q : ℕ) (n : Fin (Q+1) → ℕ) (bound : ∀ i, n i ≤ 2^W) :
    ∑ i, n i ≤ 2^(W+Nat.clog 2 (Q+1)) := by
  have a := sum_le_sum (s := univ) fun i _ => bound i
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
  rw [pow_add,mul_comm]
  exact a.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

/-- The selected sequence specifies only endpoint pairs. A fixed-label
path between them can be substituted without a history test. -/
theorem cartesian_paths {I X L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
    (paths : I → Finset L) (language : Finset X) (read : I → X → L)
    (splice : ∀ z : (i : I) → ↥(paths i), ∃ x ∈ language, ∀ i, read i x = (z i).val) :
    (∏ i, (paths i).card) ≤ language.card := by
  choose emit belongs recover using splice
  let f := fun z => (⟨emit z, belongs z⟩ : ↥language)
  have inj : Function.Injective f := by
    intro a b h
    have same : emit a = emit b := congrArg Subtype.val h
    funext i
    exact Subtype.ext ((recover a i).symm.trans (same ▸ recover b i))
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective _ inj

theorem small_interval {I : Type} [Fintype I] (count len : I → ℕ) {D H M : ℕ}
    (sizes : ∑ i, len i = M) (product : (∏ i, count i)*2^D ≤ 2^M)
    (gap : H^Fintype.card I < 2^D) :
    ∃ i, count i * H < 2 ^ len i := by
  by_contra! h
  have p := prod_le_prod (s := univ) fun i _ => h i
  rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, sizes] at p
  have pos : 0 < ∏ i, count i := Nat.pos_of_mul_pos_right ((by positivity : 0 < 2^M).trans_le p)
  exact (not_lt.mpr (product.trans p)) (Nat.mul_lt_mul_of_pos_left gap pos)

theorem cover_mass {E X : Type} [Fintype E] [Fintype X] [Nonempty X] [DecidableEq X]
    (event : E → Finset X) (rare : E → Prop) [DecidablePred rare]
    (covered : ∀ x, ∃ e, rare e ∧ x ∈ event e)
    (bound : ∀ e, rare e → (event e).card * Fintype.card E < Fintype.card X) : False := by
  let r := univ.filter rare
  have pos := (Fintype.card_pos (α := X))
  have h : univ ⊆ r.biUnion event := by
    intro x _
    obtain ⟨e,a,b⟩ := covered x
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,a⟩,b⟩
  have c := (card_le_card h).trans card_biUnion_le
  rw [card_univ] at c
  have ne : r.Nonempty := by
    obtain ⟨e,a,_⟩ := covered (Classical.arbitrary X)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have d := sum_lt_sum_of_nonempty ne fun e he => bound e (mem_filter.mp he).2
  rw [← sum_mul, sum_const, smul_eq_mul] at d
  have b := Nat.mul_le_mul_right (Fintype.card X) (card_le_univ r)
  rw [mul_comm (Fintype.card E)] at b
  exact (not_lt.mpr (b.trans (Nat.mul_le_mul_right _ c))) d

theorem adaptive_bound {E I X L : Type} [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq L]
    (labels : E → Finset L) (read : E → X → L) (len : E → ℕ)
    (source : Finset X) (route : X → I → E) (lang : X → Finset X) {D M H W : ℕ}
    (width : Fintype.card E ≤ H * Fintype.card I * 2^(2*W))
    (sizes : ∀ x, ∑ i, len (route x i) = M)
    (hit : ∀ x ∈ source, ∀ i, read (route x i) x ∈ labels (route x i))
    (splice : ∀ x ∈ source, ∀ z : (i : I) → ↥(labels (route x i)),
      ∃ y ∈ lang x, ∀ i, read (route x i) y = (z i).val)
    (saving : ∀ x ∈ source, (lang x).card*2^D ≤ 2^M)
    (flat : ∀ e, (source.filter fun x => read e x ∈ labels e).card * 2^len e =
      (labels e).card * source.card) (live : source.Nonempty) :
    2^D ≤ (H * Fintype.card I * 2^(2*W)) ^ Fintype.card I := by
  classical
  by_contra! bad
  let rare := fun e => (labels e).card * Fintype.card E < 2^len e
  let event := fun e => univ.filter fun x : ↥source => read e x.val ∈ labels e
  let _ : Nonempty ↥source := live.to_subtype
  apply cover_mass event rare
  · intro x
    have p := cartesian_paths (fun i => labels (route x.val i)) (lang x.val)
      (fun i => read (route x.val i)) (splice x.val x.property)
    obtain ⟨i,hi⟩ := small_interval _ _ (sizes x.val)
      ((Nat.mul_le_mul_right _ p).trans (saving x.val x.property))
      ((Nat.pow_le_pow_left width _).trans_lt bad)
    exact ⟨route x.val i,hi,mem_filter.mpr ⟨mem_univ _, hit x.val x.property i⟩⟩
  intro e he
  have eq : (event e).card = (source.filter fun x => read e x ∈ labels e).card := by
    apply card_bij' (fun x _ => x.val)
      (fun x h => ⟨x,(mem_filter.mp h).1⟩)
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro x h
      exact mem_filter.mpr ⟨x.property,(mem_filter.mp h).2⟩
    · intro x h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  rw [eq,Fintype.card_coe]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^len e))
  rw [mul_right_comm,flat,mul_right_comm,mul_comm source.card]
  exact Nat.mul_lt_mul_of_pos_right he (card_pos.mpr live)

theorem saving_log {D H T W : ℕ} (hh : 0 < H) (ht : 0 < T)
    (bound : 2^D ≤ (H*T*2^(2*W))^T) :
    (D:ℝ) ≤ T * (2*W + Real.logb 2 (H*T)) := by
  have h : (2:ℝ)^D ≤ ((H:ℝ)*T*2^(2*W))^T := by exact_mod_cast bound
  have k := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at k
  push_cast at k
  linarith

end RhoFloor.Track111
