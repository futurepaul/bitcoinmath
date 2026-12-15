module

public import RhoFloor.Frontier.Track80Strata
public import RhoFloor.Frontier.Track80Counting

/-! The weighted cost charges the dictionary and all terms written.
Merging repeated subsets and removing zero coefficients can only lower it. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Strata
open RhoFloor.Track67 Finset Submodule
open scoped Classical

variable {n k s m : ℕ} {f : Signal n} {I : Type}

def expansion (D : I → Finset (Signal n)) (p : I → Signal n) [Fintype I] :=
  ∑ i, p i * (∏ q ∈ D i, q)

def Weighted (f : Signal n) (s : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (C : Finset (Signal n)) (D : I → Finset (Signal n))
    (p : I → Signal n), C.card + Fintype.card I ≤ s ∧ (∀ q ∈ C, q ∈ Q n) ∧
    (∀ i, D i ⊆ C) ∧ (∀ i, p i ∈ A n) ∧ expansion D p = f

theorem expansion_from_cover (h : Fits .tri f k) : Weighted f (4*2^k-2) := by
  obtain ⟨V,hV,hf⟩ := h
  obtain ⟨I,fin,D,C,hi,hc,hd,hC,hs⟩ := tri_cover hV
  obtain ⟨p,hp,ep⟩ := representative hc hf
  let E (i : I) := insert (p i) (D i)
  refine ⟨I,fin,C ∪ univ.image p,E,fun _ => 1,?_,?_,?_,fun _ => one_le.mp unitA,?_⟩
  · have := card_union_le C (univ.image p)
    have h' := card_image_le (s := univ) (f := p)
    rw [card_univ,hi] at h'
    have := Nat.two_pow_pos k
    omega
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact hC a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hp i
  · intro i a ha
    rcases mem_insert.mp ha with rfl|h
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    exact mem_union_left _ (hd _ h)
  ext x
  obtain ⟨i,hx,uniq⟩ := hc.1 x
  have eq (j : I) : (∏ q ∈ E j, q) x = p j x * ∏ q ∈ D j, q x := by
    have z := congrFun (mon_insert (id : Signal n → Signal n) (p j) (D j)) x
    change mon id (insert (p j) (D j)) x = _
    rw [z,Pi.mul_apply,mon_apply]; rfl
  unfold expansion
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.mul_apply,eq,prod_eq_one (fun q hq => hx q hq),mul_one,ep _ _ hx]
    exact one_mul _
  intro j _ hji
  have hn : ¬ holds (D j) x := fun h => hji (uniq j h)
  unfold holds at hn
  push Not at hn
  obtain ⟨q,hq,ne⟩ := hn
  rw [Pi.mul_apply,eq,prod_eq_zero hq ((bit _).resolve_right ne),mul_zero,mul_zero]

private theorem weighted_one (h : f ∈ Q n) (hs : 2 ≤ s) : Weighted f s := by
  refine ⟨Unit,inferInstance,{f},fun _ => {f},fun _ => 1,by simpa using hs,?_,
    fun _ => le_rfl,fun _ => one_le.mp unitA,?_⟩
  · simpa using h
  · simp [expansion]

theorem weighted_wall (h : MCle f s) : Weighted f (2^s+s) := by
  by_cases hs : s < 2
  · cases s with
    | zero =>
      obtain ⟨P,hp,hf⟩ := budget h
      cases hp
      exact ⟨Unit,inferInstance,∅,fun _ => ∅,fun _ => f,by simp,by simp,
        fun _ => le_rfl,fun _ => hf,by simp [expansion]⟩
    | succ j =>
      obtain ⟨P,hp,hf⟩ := budget (mc_mono h (show j+1 ≤ 1 by omega))
      exact weighted_one (hp.degree unitA hf) (by have := Nat.two_pow_pos (j+1); omega)
  let r := max s 3
  have hw := triangular_wall (show 3 ≤ r from le_max_right _ _) (mc_mono h (le_max_left s 3))
  have fits : Fits .tri f (r-2) := by
    generalize r-2 = j at hw ⊢
    induction hw with
    | refl => exact waist_spec _ _
    | step _ ih =>
      obtain ⟨V,hV,hf⟩ := ih
      exact ⟨_,hV.step (a := 0) (zero_mem _),refine_flat le_sup_left hf⟩
  obtain ⟨I,fin,C,D,p,hc,rest⟩ := expansion_from_cover fits
  refine ⟨I,fin,C,D,p,hc.trans ?_,rest⟩
  by_cases hr : 3 ≤ s
  · rw [show r = s from max_eq_left hr,show 4*2^(s-2) = 2^s by
      rw [show 4 = 2^2 by decide,← pow_add,show 2+(s-2) = s by omega]]
    exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have e : s = 2 := by omega
  subst s; decide

/-- Counting input for the random bound. Each support subset costs k bits. -/
abbrev Code (n k m : ℕ) := (Fin k → Q n) × (Fin m → Finset (Fin k) × A n)

def decode (c : Code n k m) : Signal n :=
  ∑ i, (c.2 i).2.val * ∏ j ∈ (c.2 i).1, (c.1 j).val

theorem dictionary_count (n k m : ℕ) :
    (univ.image (decode (n := n) (k := k) (m := m))).card ≤
      2^((n+1)^2*k + (k+(n+1))*m) := by
  apply card_image_le.trans
  have h (S : Bank n) : Fintype.card S = 2^dim S := by
    rw [Module.card_eq_pow_finrank (K := B),show Fintype.card B = 2 from ZMod.card _]
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_finset,Fintype.card_fin,Fintype.card_fin,h,h,dim_A,← pow_add,
    ← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Counting.quad_dim n)) _)

end RhoFloor.Track80.Strata
