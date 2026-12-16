module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

def moved (A : Finset V) (d : V) : Finset V := univ.filter (fun x => x+d ∈ A)

omit [Fintype V] [DecidableEq V] in
/-- On the translate of an agreement one adds the first difference to
the shifted affine predictor. Here that difference is L x + c. -/
theorem quadratic_translate {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [Module (ZMod 2) V] (Q : V → E) (A L : V →ₗ[ZMod 2] E) (c b : E) (d : V)
    (quad : ∀ x, Q x - Q (x+d) = L x + c) (x : V) (hit : Q (x+d) = A (x+d)+b) :
    Q x = (A+L) x + (A d + b + c) := by
  rw [← sub_add_cancel (Q x) (Q (x+d)), quad, hit, map_add, LinearMap.add_apply]
  abel

theorem translation_average (S A : Finset V) :
    ∑ d, (S ∩ moved A d).card = S.card * A.card := by
  have e (d : V) : S ∩ moved A d = S.filter (fun x => x+d ∈ A) := by
    ext
    simp [moved]
  simp_rw [e,card_filter]
  rw [sum_comm]
  have row (x : V) : (∑ d : V, if x+d ∈ A then 1 else 0) = A.card := by
    calc
      _ = ∑ z : V, if z ∈ A then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      _ = _ := by rw [← card_filter]; simp
  simp [row]

theorem average_hit (S A : Finset V) :
    ∃ d, S.card * A.card ≤ Fintype.card V * (S ∩ moved A d).card := by
  obtain ⟨d,_,best⟩ := exists_max_image univ (fun d => (S ∩ moved A d).card) univ_nonempty
  have h := sum_le_card_nsmul univ _ _ best
  rw [translation_average, card_univ, smul_eq_mul] at h
  exact ⟨d,h⟩

/-- α records the restricted optima. Only whole-cube optimality and
the feasible translates of this one agreement are needed. -/
theorem hereditary_ratio (A : Finset V) (pos : A.Nonempty) (α : Finset V → ℕ)
    (full : α univ = A.card) (allowed : ∀ S d, (S ∩ moved A d).card ≤ α S) :
    IsGreatest {q : ℝ | ∃ S : Finset V, S.Nonempty ∧ q = (S.card : ℝ) / α S}
      ((Fintype.card V : ℝ) / A.card) := by
  refine ⟨⟨univ,univ_nonempty,by rw [full,card_univ]⟩, ?_⟩
  rintro _ ⟨S,hs,rfl⟩
  obtain ⟨d,le⟩ := average_hit S A
  have n := le.trans (Nat.mul_le_mul_left _ (allowed S d))
  have p : 0 < α S := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at n
    exact (Nat.mul_pos (card_pos.mpr hs) (card_pos.mpr pos)).not_ge n)
  have hp := card_pos.mpr pos
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast n

omit [AddCommGroup V] in
theorem cover_lower {I : Type} (A : Finset V) (pos : A.Nonempty)
    (C : Finset I) (sets : I → Finset V) (maximal : ∀ i ∈ C, (sets i).card ≤ A.card)
    (cover : ∀ v, ∃ i ∈ C, v ∈ sets i) :
    (Fintype.card V : ℝ) / A.card ≤ C.card := by
  have h : univ ⊆ C.biUnion sets := fun x _ => mem_biUnion.mpr (cover x)
  have b := (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ maximal)
  rw [card_univ] at b
  have hp := card_pos.mpr pos
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast b

private theorem log_step (s t n a : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hn : 0 < n) (ha : 0 < a) (shrink : s*a ≤ n*(s-t)) :
    1 + Real.log t * (n/a) + 1 ≤ 1 + Real.log s * (n/a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at h
  have u : t/s ≤ 1-a/n := by
    rw [div_le_iff₀ hs, sub_mul, div_mul_eq_mul_div]
    apply le_sub_comm.mp
    apply (div_le_iff₀ hn).mpr
    nlinarith
  have v := mul_le_mul_of_nonneg_right (h.trans (sub_le_sub_right u 1 :
    t / s - 1 ≤ 1 - a / n - 1)) (show 0 ≤ n/a by positivity)
  have e : a/n*(n/a) = 1 := by field_simp
  linarith

theorem greedy_cover (A S : Finset V) (pos : A.Nonempty) (hs : S.Nonempty) :
    ∃ D : Finset V, (∀ x ∈ S, ∃ d ∈ D, x ∈ moved A d) ∧
      (D.card : ℝ) ≤ 1 + Real.log S.card * ((Fintype.card V : ℝ)/A.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨d,hit⟩ := average_hit S A
    let R := S \ moved A d
    have hS := card_pos.mpr hs
    have hp := card_pos.mpr pos
    have hn : 0 < (S ∩ moved A d).card := by
      by_contra! e
      have z := Nat.eq_zero_of_le_zero e
      rw [z,mul_zero] at hit
      exact (Nat.mul_pos hS hp).not_ge hit
    have eq : R.card + (S ∩ moved A d).card = S.card := card_sdiff_add_card_inter _ _
    by_cases h : R.Nonempty
    · have sub : R ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr (by
        obtain ⟨x,hx⟩ := card_pos.mp hn
        exact ⟨x,(mem_inter.mp hx).1, fun hr => (mem_sdiff.mp hr).2 (mem_inter.mp hx).2⟩)
      obtain ⟨D,cov,size⟩ := ih R sub h
      refine ⟨insert d D, ?_, ?_⟩
      · intro x hx
        by_cases mem : x ∈ moved A d
        · exact ⟨d,mem_insert_self _ _,mem⟩
        obtain ⟨k,hk,ok⟩ := cov x (mem_sdiff.mpr ⟨hx,mem⟩)
        exact ⟨k,mem_insert_of_mem hk,ok⟩
      · have hr := card_pos.mpr h
        have step := log_step S.card R.card (Fintype.card V) A.card (by positivity)
          (by positivity) (by positivity) (by positivity) (by
            have e : (R.card : ℝ) + (S ∩ moved A d).card = S.card := by exact_mod_cast eq
            rw [← e, add_sub_cancel_left,e]
            exact_mod_cast hit)
        have bound : ((insert d D).card : ℝ) ≤ D.card + 1 := by exact_mod_cast card_insert_le d D
        linarith
    · refine ⟨{d}, ?_, ?_⟩
      · intro x hx
        exact ⟨d,by simp,by_contra fun he => h ⟨x,mem_sdiff.mpr ⟨hx,he⟩⟩⟩
      · have nonneg := Real.log_nonneg (show (1:ℝ) ≤ S.card by exact_mod_cast hS)
        simp only [card_singleton, Nat.cast_one]
        exact le_add_of_nonneg_right (by positivity)

/-- A designated representative of each syndrome, of weight zero or one. -/
theorem radius_one (h r : ℕ)
    (H : (Fin h → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (error : (Fin r → ZMod 2) → Fin h → ZMod 2)
    (syndrome : ∀ z, H (error z) = z)
    (light : ∀ z, #{i | error z i ≠ 0} ≤ 1) :
    Nat.card (LinearMap.ker H) = 2^(h-r) ∧
      ∀ x, x - error (H x) ∈ LinearMap.ker H ∧ #{i | x i ≠ (x - error (H x)) i} ≤ 1 := by
  have top := LinearMap.range_eq_top.mpr (show Function.Surjective H from
    fun z => ⟨error z,syndrome z⟩)
  have rank := H.finrank_range_add_finrank_ker
  rw [top] at rank
  simp at rank
  constructor
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card,
      show finrank (ZMod 2) (LinearMap.ker H) = h-r by omega]
  intro x
  refine ⟨by rw [LinearMap.mem_ker,map_sub,syndrome,sub_self], ?_⟩
  apply le_trans _ (light (H x))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 (by simp [e])⟩

theorem cover_examples :
    let A : Finset (ZMod 2) := {0}
    let α := fun S : Finset (ZMod 2) => min 1 S.card
    A.Nonempty ∧ α univ = A.card ∧ (∀ S d, (S ∩ moved A d).card ≤ α S) ∧
    (∀ z : Fin 1 → ZMod 2, #{i | z i ≠ 0} ≤ 1) := by
  dsimp
  refine ⟨by simp,by simp [ZMod.card],?_,fun z => ?_⟩
  · intro S d
    apply le_min _ (card_le_card inter_subset_left)
    rw [card_le_one]
    intro x hx y hy
    have a := (mem_filter.mp (mem_inter.mp hx).2).2
    have b := (mem_filter.mp (mem_inter.mp hy).2).2
    exact add_right_cancel ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  · exact (card_filter_le _ _).trans (by simp)

end RhoFloor.Track99
