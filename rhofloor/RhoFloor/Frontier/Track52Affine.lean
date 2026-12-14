module

public import RhoFloor.Frontier.Track48VarietyMM

/-! Affine families over the binary field. Projection onto pivot columns recovers each bottom row
when the rank equals the size of the invertible top block. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
open Module Submodule
local notation "F" => ZMod 2

variable {r s n : ℕ}

/-- The parameter is the bottom block, so it can be read back without solving equations. -/
def stack (T : Mat48 r n) (W : Mat48 s n) : Mat48 (r+s) n := Matrix.of (Fin.append T W)

@[simp] lemma stack_top (T : Mat48 r n) (W : Mat48 s n) (i : Fin r) :
    stack T W (Fin.castAdd s i) = T i := Fin.append_left ..

@[simp] lemma stack_bottom (T : Mat48 r n) (W : Mat48 s n) (i : Fin s) :
    stack T W (Fin.natAdd r i) = W i := Fin.append_right ..

def AffineRankAvoid (A : Mat48 s n → Mat48 (r+s) n) (d : ℕ) : Prop :=
  finrank F (Mat48 s n) = d ∧ Function.Injective A ∧
  (∀ x y, A (x+y) + A 0 = A x + A y) ∧ (A 0).rank = r ∧
  ∀ x, (A x).rank ≤ r → x = 0

def pivots (T : Mat48 r n) (c : Fin r → Fin n) := T.submatrix id c

lemma pivot_lower (T : Mat48 r n) (W : Mat48 s n) (c : Fin r → Fin n)
    (hp : (pivots T c).det ≠ 0) : r ≤ (stack T W).rank := by
  have h := (stack T W).rank_submatrix_le (Fin.castAdd s) c
  rw [show (stack T W).submatrix (Fin.castAdd s) c = pivots T c by ext; simp [pivots],
    Matrix.rank_of_det_ne_zero hp,Fintype.card_fin] at h
  exact h

lemma pivot_recover (T : Mat48 r n) (W : Mat48 s n) (c : Fin r → Fin n)
    (hp : (pivots T c).det ≠ 0) (hr : (stack T W).rank ≤ r)
    (i : Fin s) (v : Fin n → F) (hv : v ∈ span F (Set.range T.row))
    (he : ∀ j, W i (c j) = v (c j)) : W i = v := by
  let A := stack T W
  let U := span F (Set.range A.row)
  let f := LinearMap.funLeft F F c
  let g := f.comp U.subtype
  have hm : ∀ j, T.row j ∈ U := by
    intro j
    exact subset_span ⟨Fin.castAdd s j,stack_top ..⟩
  have hsub : span F (Set.range (pivots T c).row) ≤ LinearMap.range g := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨_,hm j⟩,rfl⟩
  have hl := Submodule.finrank_mono hsub
  rw [← Matrix.rank_eq_finrank_span_row,Matrix.rank_of_det_ne_zero hp,Fintype.card_fin] at hl
  have hg := g.finrank_range_add_finrank_ker
  have hu : finrank F U ≤ r := (Matrix.rank_eq_finrank_span_row A).symm.le.trans hr
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (show finrank F (LinearMap.ker g) = 0 by omega))
  have hw : W i ∈ U := subset_span ⟨Fin.natAdd r i,stack_bottom ..⟩
  have hv' : v ∈ U := (span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hm j) :
    span F (Set.range T.row) ≤ U) hv
  exact congrArg Subtype.val (inj (a₁ := ⟨_,hw⟩) (a₂ := ⟨_,hv'⟩) (funext he))

theorem stack_avoid (T : Mat48 s n → Mat48 r n) (c : Fin r → Fin n)
    (hp : ∀ W, (pivots (T W) c).det ≠ 0)
    (ha : ∀ x y, T (x+y) + T 0 = T x + T y)
    (hz : ∀ W, (stack (T W) W).rank ≤ r → W = 0) :
    AffineRankAvoid (fun W => stack (T W) W) (s*n) := by
  refine ⟨finrank_matrix_fin ..,?_,?_,?_,hz⟩
  · intro x y h
    ext i j
    simpa using congrArg (fun A : Mat48 (r+s) n => A (Fin.natAdd r i) j) h
  · intro x y
    ext i j
    cases i using Fin.addCases with
    | left i => simpa using congrArg (fun A : Mat48 r n => A i j) (ha x y)
    | right i => simp
  · refine le_antisymm ?_ (pivot_lower _ _ c (hp _))
    rw [Matrix.rank_eq_finrank_span_row]
    have h : span F (Set.range (stack (T 0) (0 : Mat48 s n)).row) ≤
        span F (Set.range (T 0).row) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact subset_span ⟨i,(stack_top ..).symm⟩
      | right i =>
        rw [show (stack (T 0) (0 : Mat48 s n)).row (Fin.natAdd r i) = 0 from stack_bottom ..]
        exact zero_mem _
    exact (Submodule.finrank_mono h).trans
      ((finrank_range_le_card _).trans (Fintype.card_fin _).le)

def codimTop (c : Fin (r+1) ↪ Fin n) (W : Mat48 1 n) : Mat48 r n :=
  Matrix.of fun i j =>
    if j = c (Fin.last r) then W 0 j + W 0 (c i.castSucc)
    else if j = c i.castSucc then 1
    else if ∃ l : Fin r, i < l ∧ c l.castSucc = j then W 0 j else 0

private lemma top_at (c : Fin (r+1) ↪ Fin n) (W : Mat48 1 n) (i j : Fin r) :
    codimTop c W i (c j.castSucc) = if j=i then 1 else if i<j then W 0 (c j.castSucc) else 0 := by
  simp [codimTop,c.injective.eq_iff,Fin.castSucc_ne_last]

private lemma top_last (c : Fin (r+1) ↪ Fin n) (W : Mat48 1 n) (i : Fin r) :
    codimTop c W i (c (Fin.last r)) = W 0 (c (Fin.last r)) + W 0 (c i.castSucc) := by
  simp [codimTop]

theorem affineAvoidCodim1_rect (c : Fin (r+1) ↪ Fin n) :
    AffineRankAvoid (fun W => stack (codimTop c W) W) (1*n) := by
  let b (i : Fin r) := c i.castSucc
  have hdet (W : Mat48 1 n) : (pivots (codimTop c W) b).det ≠ 0 := by
    have h : (pivots (codimTop c W) b).IsUpperTriangular := by
      intro i j h
      change j < i at h
      simp [pivots,b,top_at,h.ne,h.not_gt]
    rw [Matrix.det_of_isUpperTriangular h]
    simp [pivots,b,top_at]
  refine stack_avoid _ b hdet ?_ ?_
  · intro x y
    ext i j
    simp only [Matrix.add_apply,codimTop,Matrix.of_apply,Matrix.zero_apply]
    split_ifs <;> ring
  · intro W hr
    let s := univ.filter fun i : Fin r => W 0 (c i.castSucc) ≠ 0
    by_cases hs : s.Nonempty
    · let a := s.min' hs
      have ha : W 0 (c a.castSucc) ≠ 0 := (mem_filter.mp (min'_mem s hs)).2
      have he : W 0 = codimTop c W a := by
        refine pivot_recover _ _ b (hdet W) hr _ _ (subset_span ⟨a,rfl⟩) ?_
        intro j
        unfold b
        rw [top_at]
        split
        · subst j; exact (zmod2_eq_zero_or_one _).resolve_left ha
        split
        · rfl
        · rename_i hn
          by_contra hne
          have hle : a ≤ j := min'_le s j (mem_filter.mpr ⟨mem_univ _,hne⟩)
          omega
      have hh := congrFun he (c (Fin.last r))
      rw [top_last] at hh
      exact (ha (add_left_cancel ((add_zero _).trans hh).symm)).elim
    · have he : W 0 = 0 := by
        refine pivot_recover _ _ b (hdet W) hr _ _ (zero_mem _) ?_
        exact fun j => by_contra fun h => hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      ext i j
      exact (Subsingleton.elim i (0 : Fin 1)) ▸ congrFun he j

def affineAvoidCodim1 (w : Fin r → F) (x : F) : Mat48 (r+1) (r+1) :=
  let W : Mat48 1 (r+1) := Matrix.of (fun _ => Fin.snoc w x)
  stack (codimTop (Function.Embedding.refl _) W) W

theorem affineAvoidCodim1_rank (w : Fin r → F) (x : F) :
    (affineAvoidCodim1 w x).rank = if w = 0 ∧ x = 0 then r else r+1 := by
  let W : Mat48 1 (r+1) := Matrix.of (fun _ => Fin.snoc w x)
  obtain ⟨_,_,_,hz,hh⟩ := affineAvoidCodim1_rect (r := r) (Function.Embedding.refl _)
  split
  · next h =>
      have he : W = 0 := by
        ext i j
        cases j using Fin.lastCases <;> simp [W,h.1,h.2]
      change (stack (codimTop (Function.Embedding.refl _) W) W).rank = _
      rw [he]
      exact hz
  · next h =>
      have hne : ¬ (affineAvoidCodim1 w x).rank ≤ r := by
        intro hl
        have he := hh W hl
        exact h ⟨funext fun i => by simpa [W] using congrArg (fun A : Mat48 1 (r+1) => A 0 i.castSucc) he,
          by simpa [W] using congrArg (fun A : Mat48 1 (r+1) => A 0 (Fin.last r)) he⟩
      exact le_antisymm (Matrix.rank_le_height _) (by omega)

def rankOneTop (W : Mat48 s (n+1)) : Mat48 1 (n+1) :=
  Matrix.of fun _ => Fin.cons 1 fun j : Fin n =>
    if h : j.val < s then W ⟨j.val,h⟩ j.succ + W ⟨j.val,h⟩ 0 else 0

def affineAvoidRank1 (W : Mat48 s (n+1)) := stack (rankOneTop W) W

theorem affineAvoidRank1_rank (h : s ≤ n) :
    AffineRankAvoid (@affineAvoidRank1 s n) (s*(n+1)) := by
  let c (_ : Fin 1) : Fin (n+1) := 0
  have hp (W : Mat48 s (n+1)) : (pivots (rankOneTop W) c).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact one_ne_zero
  refine stack_avoid rankOneTop c hp ?_ ?_
  · intro x y
    ext i j
    cases j using Fin.cases with
    | zero => simp [rankOneTop]
    | succ j => simp [rankOneTop]; split_ifs <;> ring
  · intro W hr
    ext i j
    let T := rankOneTop W
    have he : W i = W i 0 • T 0 := by
      refine pivot_recover _ _ c (hp W) hr i _ (smul_mem _ _ (subset_span ⟨0,rfl⟩)) ?_
      intro l
      change W i 0 = W i 0 * 1
      rw [mul_one]
    have hz : W i 0 = 0 := by
      rcases zmod2_eq_zero_or_one (W i 0) with hh|hh
      · exact hh
      have hx := congrFun he (Fin.castLE h i).succ
      simp [hh,T,rankOneTop] at hx
    rw [he,hz,zero_smul]
    rfl
