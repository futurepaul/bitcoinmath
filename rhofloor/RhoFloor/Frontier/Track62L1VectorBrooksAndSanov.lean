module

public import RhoFloor.Frontier.Track59SlpVsLogAreaF2xF2
public import RhoFloor.Frontier.Track56SlpDehnRetraction
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Boundary counts for the actual binary Track 59 code, rank and area certificates. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Track59 FreeGroup List Finset
variable {n L s : ℕ}

-- Local versions of the elementary private word lemmas from Track 59.
private theorem occ_mono (z u v : Letters) : occ z u + occ z v ≤ occ z (u ++ v) := by
  induction u with
  | nil => simp [occ]
  | cons c u ih =>
    rw [occ, cons_append, occ]
    have h : z <+: c :: u → z <+: c :: (u ++ v) :=
      fun e => e.trans (prefix_append (c::u) v)
    split_ifs <;> first | omega | grind

private theorem occ_nn (z u : Letters) : 0 ≤ occ z u := by
  induction u with
  | nil => exact le_rfl
  | cons c u ih => rw [occ]; split <;> omega

private def front (u : Letters) := (u.head?.map Prod.snd).getD false
private def back (u : Letters) := (u.getLast?.map Prod.snd).getD false

private theorem occ_cross {z : Letters} (hp : Positive z) (hs : BifixFree z)
    (u v : Letters) :
    occ z (u ++ v) ≤ occ z u + occ z v + (if back u && front v then 1 else 0) := by
  induction u with
  | nil => simp [occ, back]
  | cons c u ih =>
    rw [cons_append, occ, occ]
    by_cases h : z <+: c :: (u ++ v) ∧ ¬ z <+: c :: u
    · obtain ⟨r,hr⟩ := h.1
      obtain ⟨q, e, f⟩ := (append_eq_append_iff.mp
        (show z ++ r = (c::u) ++ v from hr)).resolve_left (by
          rintro ⟨s,es,_⟩; exact h.2 ⟨s,es.symm⟩)
      have hq : q ≠ [] := by rintro rfl; exact h.2 (by simp [e])
      have hb : back (c::u) = true := by
        have hpos := hp _ (show (c::u).getLast (by simp) ∈ z by
          rw [e]; exact mem_append_left _ (getLast_mem _))
        simpa [back, getLast?_eq_some_getLast] using hpos
      have hf : front v = true := by
        cases q with
        | nil => contradiction
        | cons d q =>
          have hd := hp d (by simp [e])
          simp [front, f, hd]
      have ht : u ++ v = z.tail ++ r := by simp [e,f]
      have hv : occ z r ≤ occ z v := by
        rw [f]; exact (le_add_of_nonneg_left (occ_nn z q)).trans (occ_mono z q r)
      rw [ite_eq_left h.1, ite_eq_right h.2,hb,hf,ht,hs r]
      simp only [Bool.and_self, ↓reduceIte]
      linarith [occ_nn z u]
    have e : (z <+: c :: (u ++ v)) ↔ z <+: c :: u :=
      ⟨fun f => by_contra fun g => h ⟨f,g⟩, fun f => f.trans (prefix_append (c::u) v)⟩
    rw [if_congr e rfl rfl]
    have hb : back u = true → back (c::u) = true := by
      cases u <;> simp [back]
    cases he : back u <;> cases hf : front v <;>
      simp [he,hf,show back u = true → back (c::u) = true from hb] at ih ⊢ <;> grind

private theorem sign_exclusion (u : Letters) : (back (invRev u) && front u) = false := by
  cases u with
  | nil => rfl
  | cons c u => simp [front, back, invRev_cons, show invRev [c] = [(c.1,!c.2)] by rfl]

private theorem sep_a {z u : Letters} (h : Separated (b::b::z) u) :
    Separated (b::b::z) (a::u) := by
  intro v
  simp [occ, h v, a, b]

private theorem sep_b {z u : Letters} (h : Separated (b::b::z) (a::u)) :
    Separated (b::b::z) (b::a::u) := by
  intro v
  rw [cons_append,occ, h v]
  simp [a,b]

private theorem clean_code (z : Letters) (j L : ℕ) : Separated (b::b::z) (b::Track59.code j L) := by
  induction L generalizing j with
  | zero => exact sep_b (sep_a (sep_a (sep_a (fun _ => rfl))))
  | succ L ih =>
    rw [Track59.code]
    split
    · exact sep_b (sep_a (ih _))
    · exact sep_b (sep_a (sep_a (ih _)))

private theorem code_prefix (i j L : ℕ) (hi : i < 2^L) (hj : j < 2^L) (v : Letters) :
    Track59.code i L <+: Track59.code j L ++ v ↔ i = j := by
  induction L generalizing i j with
  | zero =>
    have e : i = j := by simp at hi hj; omega
    subst i; simp
  | succ L ih =>
    rw [pow_succ] at hi hj
    have e := ih (i/2) (j/2) (by omega) (by omega)
    simp only [Track59.code]
    split_ifs <;> simp [a,b,e] <;> omega

private theorem pos_red {w : Letters} (h : Positive w) : reduce w = w := by
  apply IsReduced.reduce_eq
  induction w with
  | nil => exact IsReduced.nil
  | cons c w ih =>
    have t := ih (fun d hd => h d (mem_cons_of_mem c hd))
    cases w with
    | nil => exact IsReduced.singleton
    | cons d w =>
      exact isReduced_cons_cons.mpr ⟨fun _ => (h c (by simp)).trans (h d (by simp)).symm,t⟩

private theorem occ_neg (z : Letters) {w : Letters} (h : Positive w) :
    occ (b::z) (invRev w) = 0 := by
  suffices ∀ u : Letters, (∀ c ∈ u, c.2 = false) → occ (b::z) u = 0 by
    apply this
    simp only [invRev, List.mem_map, mem_reverse]
    rintro c ⟨d,hd,rfl⟩
    simp [h d hd]
  intro u hu
  induction u with
  | nil => rfl
  | cons c u ih =>
    have e : b ≠ c := by rintro rfl; exact Bool.noConfusion (hu b (by simp))
    rw [occ,ih (fun d hd => hu d (by simp [hd]))]
    simp [e]

def crossCount (z u v : Letters) := occ z (u ++ v) - occ z u - occ z v

private theorem cross_nn (z u v : Letters) : 0 ≤ crossCount z u v := by
  unfold crossCount; have := occ_mono z u v; omega

private theorem unique_start (hL : n ≤ 2^L) (i j : Fin n) (w : Letters)
    (hi : bifixWord i L <+: w) (hj : bifixWord j L <+: w) : i = j := by
  obtain ⟨v,rfl⟩ := hj
  apply Fin.ext
  exact (code_prefix i j L (i.isLt.trans_le hL) (j.isLt.trans_le hL) v).mp
    (by simpa only [bifixWord,cons_append,prefix_cons_inj] using hi)

/-- If a new start crosses the cut, its entire remaining tail is clean
for every codeword, including all the other indices. -/
theorem bifixWord_singleBoundary_exclusive (hL : n ≤ 2^L) (u v : Letters) :
    ∑ i : Fin n, crossCount (bifixWord i L) u v ≤ 1 := by
  induction u with
  | nil => simp [crossCount,occ]
  | cons c u ih =>
    by_cases h : ∃ j : Fin n, bifixWord j L <+: (c::u) ++ v ∧ ¬bifixWord j L <+: c::u
    · obtain ⟨j,hj,hn⟩ := h
      apply le_trans (b := ∑ i : Fin n, if i = j then (1:ℤ) else 0) _ (by simp)
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨r,hr⟩ := hj
      obtain ⟨q,eq,ev⟩ := (append_eq_append_iff.mp hr).resolve_left
        (by rintro ⟨w,e,_⟩; exact hn ⟨w,e.symm⟩)
      have he : u ++ v = b :: Track59.code j L ++ r := by
        have e : u ++ v = (bifixWord j L).tail ++ r := by simp [eq,ev]
        exact e
      have hv : occ (bifixWord i L) r ≤ occ (bifixWord i L) v := by
        rw [ev]; exact (le_add_of_nonneg_left (occ_nn _ _)).trans (occ_mono _ _ _)
      unfold crossCount
      rw [cons_append,occ,he,show occ (bifixWord i L) ((b::Track59.code j L) ++ r) = occ (bifixWord i L) r from clean_code _ _ _ r]
      have heq : bifixWord i L <+: c :: (b :: Track59.code j L ++ r) → i = j := by
        rw [← he]
        exact fun hi => unique_start hL i j _ hi ⟨r,hr⟩
      have := occ_nn (bifixWord i L) (c::u)
      split_ifs <;> grind
    · push Not at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) ih
      intro i _
      have he : (bifixWord i L <+: (c::u) ++ v) ↔ bifixWord i L <+: c::u :=
        ⟨h i,fun hi => hi.trans (prefix_append _ v)⟩
      unfold crossCount
      rw [cons_append] at he
      rw [cons_append,occ,occ,if_congr he rfl rfl]
      ring

private def cost (u v : Letters) : ℤ := if back u && front v then 1 else 0

private theorem cross_sum (hL : n ≤ 2^L) (u v : Letters) :
    ∑ i : Fin n, crossCount (bifixWord i L) u v ≤ cost u v := by
  unfold cost
  split
  · exact bifixWord_singleBoundary_exclusive hL _ _
  · rename_i h
    apply Finset.sum_nonpos
    intro i _
    have hc := occ_cross (bifixWord_spec i L).1 (bifixWord_no_self_overlap i L) u v
    rw [ite_eq_right h] at hc
    unfold crossCount; omega

private theorem cost_bound (u v t : Letters) :
    cost u v + cost (invRev v) (invRev u) + cost u t + cost (invRev t) (invRev u) +
      cost (invRev t) v + cost (invRev v) t ≤ 2 := by
  have hu := sign_exclusion (invRev u)
  rw [invRev_invRev] at hu
  have ht := sign_exclusion t
  have hv := sign_exclusion v
  simp only [cost,Bool.and_eq_true] at *
  grind

theorem brooksCount_l1_defect_le_two (hL : n ≤ 2^L) (x y : F₂) :
    ∑ i : Fin n, |brooksCount (bifixWord i L) (x*y) -
      brooksCount (bifixWord i L) x - brooksCount (bifixWord i L) y| ≤ 2 := by
  obtain ⟨u,t,v,hx,hy,h⟩ := red_split x y
  have bound (z : Letters) :
      |brooksCount z (x*y) - brooksCount z x - brooksCount z y| ≤
      crossCount z u v + crossCount z (invRev v) (invRev u) +
      crossCount z u t + crossCount z (invRev t) (invRev u) +
      crossCount z (invRev t) v + crossCount z (invRev v) t := by
    unfold brooksCount
    rw [hx,hy,h,invRev_append,invRev_append,invRev_append,invRev_invRev,abs_le]
    have a := cross_nn z u v
    have b := cross_nn z (invRev v) (invRev u)
    have c := cross_nn z u t
    have d := cross_nn z (invRev t) (invRev u)
    have e := cross_nn z (invRev t) v
    have f := cross_nn z (invRev v) t
    unfold crossCount at *
    constructor <;> linarith
  refine (Finset.sum_le_sum fun (i : Fin n) _ => bound (bifixWord i L)).trans ?_
  simp only [Finset.sum_add_distrib]
  refine le_trans ?_ (cost_bound u v t)
  repeat' first | exact cross_sum hL _ _ | apply add_le_add

private theorem neg_prefix (z : Letters) {w : Letters} (h : Positive w) (v : Letters) :
    occ (b::z) (invRev w ++ v) = occ (b::z) v := by
  suffices ∀ u : Letters, (∀ c ∈ u, c.2 = false) → occ (b::z) (u ++ v) = occ (b::z) v by
    apply this
    simp only [invRev, List.mem_map, mem_reverse]
    rintro c ⟨d,hd,rfl⟩
    simp [h d hd]
  intro u hu
  induction u with
  | nil => rfl
  | cons c u ih =>
    have e : b ≠ c := by rintro rfl; exact Bool.noConfusion (hu b (by simp))
    rw [cons_append,occ,ih (fun d hd => hu d (by simp [hd]))]
    simp [e]

theorem brooksCount_l1_defect_eq_two_witness (hn : 2 ≤ n) (hL : n ≤ 2^L) :
    let x := spike 0 L 1
    let y := x⁻¹ * spike 1 L 1
    ∑ i : Fin n, |brooksCount (bifixWord i L) (x*y) -
      brooksCount (bifixWord i L) x - brooksCount (bifixWord i L) y| = 2 := by
  cases L with
  | zero => simp at hL; omega
  | succ L =>
    let t := b :: Track59.code 0 L
    let v := a :: t
    have ht : Positive t := by
      intro c hc
      exact (bifixWord_spec 0 L).1 _ (mem_cons_of_mem _ hc)
    have hv : Positive v := by
      intro c hc
      rcases mem_cons.mp hc with rfl|h
      · rfl
      · exact ht c h
    have hy : (spike 0 (L+1) 1)⁻¹ * spike 1 (L+1) 1 =
        FreeGroup.mk (invRev t ++ v) := by
      let p : Letters := [b,b,a]
      have h0 : spike 0 (L+1) 1 = FreeGroup.mk p * FreeGroup.mk t := by rw [spike,pow_one]; rfl
      have h1 : spike 1 (L+1) 1 = FreeGroup.mk p * FreeGroup.mk v := by rw [spike,pow_one]; rfl
      rw [h0,h1,mul_inv_rev,mul_assoc,inv_mul_cancel_left,inv_mk,mul_mk]
    have hr : IsReduced (invRev t ++ v) := by
      have hrt : IsReduced (invRev t) := by
        simpa only [toWord_inv,toWord_mk,pos_red ht] using
          (isReduced_toWord (x := (FreeGroup.mk t)⁻¹))
      unfold t at hrt ⊢
      rw [invRev_cons] at hrt ⊢
      apply IsReduced.append_overlap hrt _ (by decide)
      exact isReduced_cons_cons.mpr ⟨by simp,isReduced_iff_reduce_eq.mpr (pos_red hv)⟩
    have hy0 (i : ℕ) : brooksCount (bifixWord i (L+1))
        ((spike 0 (L+1) 1)⁻¹ * spike 1 (L+1) 1) = 0 := by
      rw [hy,brooksCount,toWord_mk,hr.reduce_eq,invRev_append,invRev_invRev]
      unfold bifixWord
      rw [neg_prefix _ ht,neg_prefix _ hv]
      have h1 : Separated (b::b::Track59.code i (L+1)) t := clean_code _ _ _
      have h2 := sep_a h1
      simpa [v] using congrArg₂ (· - ·) (h2 []) (h1 [])
    let i0 : Fin n := ⟨0,by omega⟩
    let i1 : Fin n := ⟨1,by omega⟩
    have hh (i : Fin n) : i.val < 2^(L+1) := i.isLt.trans_le hL
    dsimp only
    rw [mul_inv_cancel_left]
    calc
      _ = ∑ i : Fin n, ((if i = i0 then 1 else 0) + (if i = i1 then 1 else 0) : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hy0,brooksCount_orthogonal (hh i) (hh i1),brooksCount_orthogonal (hh i) (hh i0)]
        simp only [Fin.ext_iff,i0,i1]
        split_ifs <;> norm_num; omega
      _ = 2 := by simp [Finset.sum_add_distrib]

open Matrix
theorem columnGershgorin_l1_rank_full_rat (A : Matrix (Fin n) (Fin n) ℚ)
    (M : ℚ) (ha : ∀ j, ∑ i, |A i j - (if i = j then M else 0)| < M) : A.rank = n := by
  have inj : Function.Injective Aᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun k => |x k|) ⟨j,mem_univ _⟩
    have hp : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
    have eq : ∑ k, A k i * x k = 0 := congrFun hx i
    have h : |∑ k, (A k i - (if k = i then M else 0))*x k| < M*|x i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_
        (mul_lt_mul_of_pos_right (ha i) hp))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k hk) (abs_nonneg _)
    simp [sub_mul,Finset.sum_sub_distrib,eq,ite_mul,abs_mul] at h
    exact h.not_ge (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj inj]
  simp

private def counts (L : ℕ) (g : F₂) (i : Fin n) := brooksCount (bifixWord i L) g
private def approx (L : ℕ) (u : List F₂) (v : Fin u.length → Bool) (i : Fin n) :=
  ∑ r, counts L (u.get r) i * (if v r then (1:ℤ) else 0)

private theorem product_error (hL : n ≤ 2^L) (u : List F₂) (v : Fin u.length → Bool) :
    ∑ i : Fin n, |counts L (orderedProd u v) i - approx L u v i| ≤
      2*((u.length-1 : ℕ) : ℤ) := by
  induction u with
  | nil => simp [orderedProd,counts,approx,brooksCount,occ,invRev]
  | cons g u ih =>
    cases u with
    | nil => cases h : v 0 <;> simp [approx,orderedProd,h,counts,brooksCount,occ,invRev]
    | cons d u =>
      let y := orderedProd (d::u) (Fin.tail v)
      let x := if v 0 then g else (1 : F₂)
      have he (i : Fin n) : approx L (g::d::u) v i =
          counts L x i + approx L (d::u) (Fin.tail v) i := by
        unfold approx
        simp only [length_cons] at v ⊢
        rw [Fin.sum_univ_succ]
        congr 1
        · cases h : v 0 <;> simp [x,h,counts,brooksCount,occ,invRev]
      have h := brooksCount_l1_defect_le_two hL x y
      have t := ih (Fin.tail v)
      have hb := add_le_add h t
      rw [← Finset.sum_add_distrib] at hb
      refine le_trans ?_ (hb.trans (by simp; omega))
      apply Finset.sum_le_sum
      intro i _
      rw [he]
      change |counts L (x*y) i - _| ≤ |counts L (x*y) i - counts L x i - counts L y i| + _
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; change _ = _ + (counts L y i - _); ring

private def model (n L : ℕ) (u : List F₂) : Matrix (Fin n) (Fin u.length) ℚ :=
  .of fun i r => counts L (u.get r) i

private def coeffs {m : ℕ} (u : List F₂) (v : Fin m → Fin u.length → Bool) :
    Matrix (Fin u.length) (Fin m) ℚ := .of fun r j => if v j r then 1 else 0

private theorem model_eval {m : ℕ} (u : List F₂) (v : Fin m → Fin u.length → Bool)
    (i : Fin n) (j : Fin m) :
    (model n L u * coeffs u v) i j = (approx L u (v j) i : ℚ) := by
  simp [Matrix.mul_apply,model,coeffs,approx,apply_ite]

theorem brooks_support_sharp (hn : 2 ≤ n) (u : List F₂)
    (h : ∀ j, covered u (places n (2*n-3) j)) : n ≤ u.length := by
  choose v hv using h
  let L := Nat.clog 2 n
  have hL : n ≤ 2^L := Nat.le_pow_clog (by decide) n
  by_contra! hs
  have hr := columnGershgorin_l1_rank_full_rat (model n L u * coeffs u v)
    ((2*n-3 : ℕ) : ℚ) (by
      intro j
      have hc := product_error hL u (v j)
      have he (i : Fin n) : counts L (orderedProd u (v j)) i =
          if i = j then ((2*n-3 : ℕ) : ℤ) else 0 := by
        rw [hv]
        simpa only [counts,places,L,Fin.ext_iff,apply_ite,Nat.cast_zero] using
          brooksCount_orthogonal (i.isLt.trans_le hL) (j.isLt.trans_le hL) (2*n-3)
      simp_rw [he] at hc
      simp_rw [model_eval,abs_sub_comm (↑(approx _ _ _ _ ) : ℚ)]
      have hlt : 2*((u.length-1 : ℕ) : ℤ) < ((2*n-3 : ℕ) : ℤ) := by omega
      exact_mod_cast hc.trans_lt hlt)
  have ht := (rank_mul_le_left (model n L u) (coeffs u v)).trans (model n L u).rank_le_card_width
  simp [hr] at ht
  omega

theorem f2xF2_proofDag_l1Brooks_lb_2n_sub_3 (W : Definitions F2xF2Gen s) (hn : 2 ≤ n)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n (2*n-3))) :
    n+1 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := proof_places W n _ P hP
  exact (brooks_support_sharp hn u h).trans_lt hu

theorem f2xF2_homSlp_l1Brooks_lb (hn : 2 ≤ n) (P : ChainSlp Base)
    (hP : P.evalProof = coefficient (f2xF2TargetWord n (2*n-3))) : n+1 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := chain_places n _ P hP
  exact (brooks_support_sharp hn u h).trans_lt hu

def catPrefix (L t : ℕ) : F₂ :=
  FreeGroup.mk ((List.range t).flatMap fun i => bifixWord i L)

def catCells (n : ℕ) (i : Fin n) : Cell :=
  ⟨FreeGroup.map Sum.inl (catPrefix (Nat.clog 2 n) (i.val+1)),false,false,true⟩

def caterpillar (n : ℕ) := fill (catCells n)

private theorem cat_count (hL : n ≤ 2^L) {t : ℕ} (ht : t ≤ n) (i : Fin n) :
    counts L (catPrefix L t) i = if i.val < t then 1 else 0 := by
  let f := fun j => bifixWord j L
  have aux (w : List ℕ) (hw : ∀ j ∈ w, j < 2^L) :
      Positive (w.flatMap f) ∧ occ (bifixWord i L) (w.flatMap f) = w.count i.val := by
    induction w with
    | nil => simp [Positive,occ]
    | cons j w ih =>
      obtain ⟨hp,he⟩ := ih (fun k hk => hw k (by simp [hk]))
      rw [flatMap_cons]
      refine ⟨fun c hc => (mem_append.mp hc).elim ((bifixWord_spec j L).1 c) (hp c),?_⟩
      have hh := code_prefix i j L (i.isLt.trans_le hL) (hw j (by simp)) (w.flatMap f)
      unfold bifixWord at he
      change occ (b::b::Track59.code i L) ((b::b::Track59.code j L) ++ _) = _
      rw [cons_append,occ, clean_code _ _ _ _,he,List.count_cons]
      simp only [cons_append,prefix_cons_inj,hh,beq_iff_eq]
      by_cases hj : i.val = j
      · simp [hj,add_comm]
      · simp [hj,Ne.symm hj]
  obtain ⟨hp,he⟩ := aux (List.range t) (fun j hj => (List.mem_range.mp hj).trans_le (ht.trans hL))
  change brooksCount (bifixWord i L) (FreeGroup.mk ((List.range t).flatMap f)) = _
  rw [brooksCount,toWord_mk,pos_red hp,he]
  unfold bifixWord
  rw [occ_neg _ hp,sub_zero]
  by_cases hi : i.val < t
  · rw [List.count_eq_one_of_mem (List.nodup_range) (List.mem_range.mpr hi)]
    simp [hi]
  · simp [List.count_eq_zero_of_not_mem (show i.val ∉ List.range t by simpa using hi), hi]

private theorem cat_places (W : Definitions F2xF2Gen s) (n : ℕ)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (caterpillar n)) :
    ∃ u : List F₂, u.length < P.proofSize ∧
      ∀ t ≤ n, covered u (catPrefix (Nat.clog 2 n) t) := by
  let f := (path (gamma 1 1)).comp (retract W)
  let π := fun x => (f x).pos.1
  have h := supportProduct P π (fun x => (f x).pos = 1)
    (fun x g => ∃ h : F₂, (f x).fee (g⁻¹,h) ≠ 0)
    (by
      rintro x (⟨i,j,rfl⟩|⟨i,rfl⟩)
      · constructor
        · simp [f,path_pos]
        · rintro g ⟨y,hy⟩
          simp [f,f2xF2_treeCutDeltaCochain] at hy
          grind
      · simp [f])
    (by
      intro x hx
      simp only [_root_.map_inv,Travel.pos_inv,Travel.fee_inv,hx,inv_one,mul_one,neg_ne_zero]
      simp)
    (by
      intro x y hx hy
      simp only [_root_.map_mul,Travel.pos_mul,Travel.fee_mul,hx,hy,mul_one]
      refine ⟨trivial,?_⟩
      rintro g ⟨t,ht⟩
      by_cases e : (f x).fee (g⁻¹,t) = 0
      · exact .inr ⟨t,by simpa [e] using ht⟩
      · exact .inl ⟨t,e⟩)
    (by
      intro d x hx
      constructor
      · simp [hx]
      · rintro g ⟨y,hy⟩
        refine ⟨y*(f d).pos.2,?_⟩
        rw [_root_.map_mul,_root_.map_mul,_root_.map_inv,Travel.conj_fee _ _ hx] at hy
        simp only [π,_root_.mul_inv_rev,inv_inv]
        exact hy)
  refine ⟨P.shifts.map π,by simpa using P.shift_lt,?_⟩
  intro t ht
  cases t with
  | zero =>
    generalize P.shifts.map π = l
    refine ⟨fun _ => false,?_⟩
    clear ht
    induction l with
    | nil => rfl
    | cons d l ih => simp only [orderedProd,Bool.false_eq_true,↓reduceIte,one_mul]; exact ih
  | succ j =>
    apply h.2
    refine ⟨1,?_⟩
    simp only [f,MonoidHom.comp_apply,hP]
    rw [retract_map]
    simp only [caterpillar,fill_fee,cell_fee,catCells,dest_inl,Prod.mk_mul_mk,
      f2xF2_treeCutDeltaCochain,one_mul,↓reduceIte]
    apply ne_of_lt
    apply Finset.sum_neg' (fun i _ => by split <;> norm_num)
    exact ⟨⟨j,ht⟩,mem_univ _,by simp⟩

variable {m k : ℕ}
private def blocks (m k : ℕ) (A : Matrix (Fin (m*k)) (Fin s) ℚ) :
    Matrix (Fin m) (Fin s) ℚ :=
  .of fun i j => ∑ r : Fin k, A (finProdFinEquiv (i,r)) j

private theorem block_eval (u : List F₂) (v : Fin m → Fin u.length → Bool)
    (i j : Fin m) :
    (blocks m k (model (m*k) L u) * coeffs u v) i j =
      ∑ r : Fin k, (approx L u (v j) (finProdFinEquiv (i,r)) : ℚ) := by
  simp_rw [← model_eval]
  simp only [Matrix.mul_apply, blocks, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem block_error (hL : m*k ≤ 2^L) (u : List F₂)
    (v : Fin m → Fin u.length → Bool) (j : Fin m) (b : ℕ) (hb : b ≤ m)
    (hv : orderedProd u (v j) = catPrefix L (b*k)) :
    ∑ i : Fin m, |(blocks m k (model (m*k) L u) * coeffs u v) i j -
      (if i.val < b then (k:ℚ) else 0)| ≤ 2*((u.length-1:ℕ):ℚ) := by
  let f := fun i : Fin (m*k) => (if i.val < b*k then (1:ℚ) else 0) -
    (approx L u (v j) i : ℚ)
  have hc : ∑ i, |f i| ≤ 2*((u.length-1:ℕ):ℚ) := by
    have he := product_error hL u (v j)
    simp_rw [hv,cat_count hL (Nat.mul_le_mul_right k hb)] at he
    unfold f
    exact_mod_cast he
  rw [← Equiv.sum_comp finProdFinEquiv (fun i => |f i|),Fintype.sum_prod_type] at hc
  refine le_trans (Finset.sum_le_sum ?_) hc
  intro i _
  rw [block_eval,abs_sub_comm]
  have hj (r : Fin k) : (finProdFinEquiv (i,r)).val < b*k ↔ i.val < b := by
    change r.val+k*i.val < b*k ↔ _
    constructor
    · intro hl
      by_contra! h
      nlinarith [Nat.mul_le_mul_right k h]
    · intro hl
      have := Nat.mul_le_mul_right k (show i.val+1 ≤ b from hl)
      nlinarith [r.isLt]
  have he : (if i.val < b then (k:ℚ) else 0) =
      ∑ r : Fin k, (if (finProdFinEquiv (i,r)).val < b*k then (1:ℚ) else 0) := by
    simp only [hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; split <;> simp
  rw [he,← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem cat_support (hm : 2 ≤ m) (u : List F₂)
    (h : ∀ t ≤ m*(4*m-3), covered u (catPrefix (Nat.clog 2 (m*(4*m-3))) t)) :
    m ≤ u.length := by
  let k := 4*m-3
  let L := Nat.clog 2 (m*k)
  have hL : m*k ≤ 2^L := Nat.le_pow_clog (by decide) _
  by_contra! hs
  choose v hv using fun j : Fin m => h ((j.val+1)*k) (Nat.mul_le_mul_right k j.isLt)
  choose w hw using fun j : Fin m => h (j.val*k) (Nat.mul_le_mul_right k j.isLt.le)
  let A := blocks m k (model (m*k) L u)
  let B := coeffs u v - coeffs u w
  have hr := columnGershgorin_l1_rank_full_rat (A*B) k (by
    intro j
    have he := add_le_add (block_error hL u v j _ j.isLt (hv j))
      (block_error hL u w j _ j.isLt.le (hw j))
    rw [← Finset.sum_add_distrib] at he
    have hk : 2*((u.length-1:ℕ):ℚ) + 2*((u.length-1:ℕ):ℚ) < k := by
      exact_mod_cast (show 2*(u.length-1) + 2*(u.length-1) < k by unfold k; omega)
    unfold B
    rw [Matrix.mul_sub]
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (he.trans_lt hk)
    intro i _
    rw [Matrix.sub_apply,show (if i = j then (k:ℚ) else 0) =
        (if i.val < j.val+1 then (k:ℚ) else 0) - (if i.val < j.val then (k:ℚ) else 0) by
      split_ifs <;> first | omega | ring]
    rw [sub_sub_sub_comm]
    exact abs_sub _ _)
  have ht := (rank_mul_le_left A B).trans A.rank_le_card_width
  simp [hr] at ht
  omega

theorem f2xF2_caterpillar_m1_lb (W : Definitions F2xF2Gen s) (hm : 2 ≤ m)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (caterpillar (m*(4*m-3)))) :
    m+1 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := cat_places W (m*(4*m-3)) P hP
  exact (cat_support hm u h).trans_lt hu

theorem f2xF2_caterpillar_homSlp_lb (hm : 2 ≤ m) (P : ChainSlp Base)
    (hP : P.evalProof = coefficient (caterpillar (m*(4*m-3)))) : m+1 ≤ P.proofSize := by
  let n := m*(4*m-3)
  let L := Nat.clog 2 n
  have hs : (P.shifts.map Prod.fst).length < P.proofSize := by simpa using P.shift_lt
  refine lt_of_le_of_lt (cat_support hm _ ?_) hs
  intro t ht
  cases t with
  | zero =>
    generalize P.shifts.map Prod.fst = l
    refine ⟨fun _ => false,?_⟩
    induction l with
    | nil => rfl
    | cons d l ih => simp only [orderedProd,Bool.false_eq_true,↓reduceIte,one_mul]; exact ih
  | succ j =>
    have hit : P.evalProof (catPrefix L (j+1),1) ≠ 0 := by
      rw [hP,coefficient]
      apply neg_ne_zero.mpr
      simp only [caterpillar,fill_fee,cell_fee,catCells,dest_inl,Prod.inv_mk,Prod.mk_mul_mk,
        f2xF2_treeCutDeltaCochain,inv_one,one_mul,↓reduceIte]
      apply ne_of_lt
      apply Finset.sum_neg' (fun i _ => by split <;> norm_num)
      exact ⟨⟨j,ht⟩,mem_univ _,by simp [L,n]⟩
    have hh := f2xF2_supportProduct_subset P _ hit
    suffices ∀ u : List Base, ∀ g : Base, covered u g → covered (u.map Prod.fst) g.1 from
      this _ _ hh
    intro u g hg
    obtain ⟨v,rfl⟩ := hg
    induction u with
    | nil => exact ⟨Fin.elim0,rfl⟩
    | cons d u ih =>
      obtain ⟨w,hw⟩ := ih (Fin.tail v)
      rw [List.map_cons]
      refine ⟨Fin.cons (v 0) w,?_⟩
      cases e : v 0 <;> simp [orderedProd,e,hw]

def f2xF2BaseRelators : Set F₄ := { r | ∃ i j : Bool, r = square i j }

def f2xF2EmptyDefs : Definitions F2xF2Gen 0 := fun i => i.elim0

private theorem simulate_track56_run {W : Set F₄} {q : ℕ} {B : Track56.Bank F2xF2Gen}
    (p : Track56.Run (Track56.ProofOp f2xF2BaseRelators W) ∅ q B) :
    ∃ u S, Steps (f2xF2ExtRelators (s := 0) f2xF2EmptyDefs) Inv.inv (· * ·) (fun g x => g * x * g⁻¹)
      q u S ∧ ∀ a ∈ B, FreeGroup.map Sum.inl a.1 ∈ S := by
  induction p with
  | nil => exact ⟨[], ∅, .start, by simp⟩
  | @snoc k T a _ h ih =>
    obtain ⟨u, S, hS, hmem⟩ := ih
    cases h with
    | @rel r hr =>
      obtain ⟨i, j, rfl⟩ := hr
      refine ⟨u, insert (FreeGroup.map Sum.inl (square i j)) S,
        hS.base (.inl ⟨i, j, rfl⟩), ?_⟩
      rintro b (rfl | hb)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hmem b hb)
    | @inv x d hx =>
      refine ⟨u, insert (FreeGroup.map Sum.inl x)⁻¹ S, hS.flip (hmem _ hx), ?_⟩
      rintro b (rfl | hb)
      · rw [_root_.map_inv]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hmem b hb)
    | @shift g x d _ hx =>
      refine ⟨FreeGroup.map Sum.inl g :: u,
        insert (FreeGroup.map Sum.inl g * FreeGroup.map Sum.inl x *
          (FreeGroup.map Sum.inl g)⁻¹) S,
        hS.shift (FreeGroup.map Sum.inl g) (hmem _ hx), ?_⟩
      rintro b (rfl | hb)
      · simp only [Track56.conjW, _root_.map_mul, _root_.map_inv]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hmem b hb)
    | @mul x y d e hx hy =>
      refine ⟨u, insert (FreeGroup.map Sum.inl x * FreeGroup.map Sum.inl y) S,
        hS.plus (hmem _ hx) (hmem _ hy), ?_⟩
      rintro b (rfl | hb)
      · rw [_root_.map_mul]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hmem b hb)

/-- Size-preserving simulation from Track 56 base proofs (with non-identity output, ruling out
the empty-output branch) into Track 59's proof-DAG model. -/
theorem track56_proofDag_to_track59_of_ne_one
    (Q : Track56.ProofDag F2xF2Gen f2xF2BaseRelators) (hne : Q.evalProof ≠ 1) :
    ∃ P : ProofDag (F2xF2Gen ⊕ Fin 0) (f2xF2ExtRelators (s := 0) f2xF2EmptyDefs),
      P.evalProof = FreeGroup.map Sum.inl Q.evalProof ∧ P.proofSize = Q.proofSize := by
  obtain ⟨u, S, hS, hmem⟩ := simulate_track56_run Q.proofCode
  have hout : (Q.evalProof, Q.mulDepth) ∈ Q.proofs :=
    Q.output.resolve_right (fun h => hne h.1)
  exact ⟨⟨Q.proofSize, u, S, FreeGroup.map Sum.inl Q.evalProof, hS, hmem _ hout⟩, rfl, rfl⟩

private theorem targetWord_ne_one (hn : 2 ≤ n) (M : ℕ) : f2xF2TargetWord n M ≠ 1 := by
  intro heq
  have h := target_hit n M ⟨0, by omega⟩
  rw [heq, _root_.map_one, Travel.fee_one] at h
  exact h rfl

private theorem caterpillar_ne_one (hm : 2 ≤ m) : caterpillar (m*(4*m-3)) ≠ 1 := by
  intro heq
  have hpos : 0 < m*(4*m-3) := Nat.mul_pos (by omega) (by omega)
  let j0 : Fin (m*(4*m-3)) := ⟨0, hpos⟩
  have hne : (path (gamma 1 1) (caterpillar (m*(4*m-3)))).fee
      ((catPrefix (Nat.clog 2 (m*(4*m-3))) (j0.val + 1), 1)⁻¹ : Base) ≠ 0 := by
    simp only [caterpillar, fill_fee, cell_fee, catCells, dest_inl, Prod.inv_mk, Prod.mk_mul_mk,
      f2xF2_treeCutDeltaCochain, inv_one, one_mul, ↓reduceIte]
    apply ne_of_lt
    apply Finset.sum_neg' (fun i _ => by split <;> norm_num)
    exact ⟨j0, mem_univ _, by simp⟩
  rw [heq, _root_.map_one, Travel.fee_one] at hne
  exact hne rfl

/-- Direct Track 56 retraction-integrated sharp `M = 2n - 3` separation in `F_2 × F_2`. -/
theorem f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3
    (D : Track56.Definitions F2xF2Gen s) (hn : 2 ≤ n)
    (P : Track56.ProofDag (F2xF2Gen ⊕ Fin s) (Track56.extRelators f2xF2BaseRelators D))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n (2*n-3))) :
    n+1 ≤ P.proofSize := by
  obtain ⟨Q, hQeval, hQsize, _⟩ := Track56.slpDehn_ext_retraction_invariance D P
  rw [hP, Track56.retract_inl] at hQeval
  have hne : Q.evalProof ≠ 1 := hQeval ▸ targetWord_ne_one hn (2*n-3)
  obtain ⟨P', hP'eval, hP'size⟩ := track56_proofDag_to_track59_of_ne_one Q hne
  rw [hQeval] at hP'eval
  have hlb := f2xF2_proofDag_l1Brooks_lb_2n_sub_3 (s := 0) f2xF2EmptyDefs hn P' hP'eval
  omega

/-- Direct Track 56 retraction-integrated zero-repetition `M = 1` Caterpillar separation. -/
theorem f2xF2_track56_caterpillar_m1_lb
    (D : Track56.Definitions F2xF2Gen s) (hm : 2 ≤ m)
    (P : Track56.ProofDag (F2xF2Gen ⊕ Fin s) (Track56.extRelators f2xF2BaseRelators D))
    (hP : P.evalProof = FreeGroup.map Sum.inl (caterpillar (m*(4*m-3)))) :
    m+1 ≤ P.proofSize := by
  obtain ⟨Q, hQeval, hQsize, _⟩ := Track56.slpDehn_ext_retraction_invariance D P
  rw [hP, Track56.retract_inl] at hQeval
  have hne : Q.evalProof ≠ 1 := hQeval ▸ caterpillar_ne_one hm
  obtain ⟨P', hP'eval, hP'size⟩ := track56_proofDag_to_track59_of_ne_one Q hne
  rw [hQeval] at hP'eval
  have hlb := f2xF2_caterpillar_m1_lb (s := 0) f2xF2EmptyDefs hm P' hP'eval
  omega

def variation (x : ℕ → Fin n → ℚ) (t : ℕ) : ℚ :=
  ∑ r ∈ Finset.range t, ∑ i, |x (r+1) i - x r i|

private theorem variation_dist (x : ℕ → Fin n → ℚ) {r t : ℕ} (hr : r ≤ t) :
    ∑ i, |x t i - x r i| ≤ variation x t - variation x r := by
  induction t, hr using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [variation, Finset.sum_range_succ,add_comm (∑ r ∈ Finset.range t, ∑ i, |x (r+1) i - x r i|),add_sub_assoc]
    refine le_trans ?_ (add_le_add (le_refl _) ih)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

/-- Sampling a walk by cumulative variation, with unrestricted repeated
station indices. The representatives are actual stations of the walk. -/
theorem totalVariation_piecewiseConst_rank_ceiling (x : ℕ → Fin n → ℚ) (t : ℕ)
    (hs : 0 < s) (j : Fin m → Fin (t+1)) :
    ∃ A : Matrix (Fin n) (Fin m) ℚ, A.rank ≤ s+1 ∧
      (∀ i, ∃ r ≤ t, ∀ l, A l i = x r l) ∧
      ∀ i, ∑ l, |A l i - x (j i) l| ≤ variation x t / s := by
  let V := variation x t
  let d := V / s
  have hv : 0 ≤ V := by unfold V variation; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hsd : s*d = V := by unfold d; field_simp
  have bounds (i : Fin (t+1)) : 0 ≤ variation x i ∧ variation x i ≤ V := by
    refine ⟨by unfold variation; positivity,?_⟩
    exact sub_nonneg.mp (le_trans (by positivity) (variation_dist x (Nat.le_of_lt_succ i.isLt)))
  have label (i : Fin (t+1)) : ∃ k : Fin (s+1),
      k.val*d ≤ variation x i ∧ variation x i ≤ k.val*d + d := by
    rcases hd.eq_or_lt with h|h
    · exact ⟨0, by simp [← h,(bounds i).1],by
        simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_add]
        rw [← h,mul_zero] at hsd
        linarith [(bounds i).2]⟩
    let k := ⌊variation x i / d⌋₊
    have h1 : (k:ℚ)*d ≤ variation x i := (le_div_iff₀ h).mp
      (Nat.floor_le (div_nonneg (bounds i).1 h.le))
    have h2 : variation x i < (k+1:ℚ)*d :=
      (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
    have h3 : (k:ℚ) ≤ s := (mul_le_mul_iff_left₀ h).mp (by linarith [(bounds i).2])
    exact ⟨⟨k,Nat.lt_succ_of_le (by exact_mod_cast h3)⟩,h1,by dsimp; linarith⟩
  choose bin hb using label
  let rep := Function.invFun bin
  let M : Matrix (Fin n) (Fin (s+1)) ℚ := Matrix.of fun l k => x (rep k) l
  refine ⟨M.submatrix id (bin ∘ j), (M.rank_submatrix_le _ _).trans
    (by simpa using M.rank_le_card_width),fun i => ⟨_,Nat.le_of_lt_succ (rep (bin (j i))).isLt,
    fun _ => rfl⟩, fun i => ?_⟩
  let a := rep (bin (j i))
  have e : bin a = bin (j i) := Function.invFun_eq ⟨j i,rfl⟩
  have ha := hb a
  rw [e] at ha
  have hj := hb (j i)
  change ∑ l, |x a l - x (j i) l| ≤ d
  rcases le_total (j i).val a.val with h|h
  · exact (variation_dist x h).trans (by linarith)
  · simp_rw [abs_sub_comm (x a _)]
    exact (variation_dist x h).trans (by linarith)

section Sanov

def sanovHom : F₂ →* SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift fun i =>
  if i then .mk !![1,0;2,1] (by simp [det_fin_two])
  else .mk !![1,2;0,1] (by simp [det_fin_two])

private def shear (c : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  let r : ℤ := if c.2 then 2 else -2
  if c.1 then !![1,0;r,1] else !![1,r;0,1]

private def smat (w : Letters) : Matrix (Fin 2) (Fin 2) ℤ := (sanovHom (FreeGroup.mk w)).val

private theorem smat_cons (c : Bool × Bool) (w : Letters) :
    smat (c::w) = shear c * smat w := by
  have eq : (sanovHom (FreeGroup.mk [c])).val = shear c := by
    rcases c with ⟨i,s⟩
    cases s
    · change (sanovHom ((FreeGroup.of i)⁻¹)).val = _
      rw [_root_.map_inv]
      cases i <;> simp [sanovHom,SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,shear]
    · change (sanovHom (FreeGroup.of i)).val = _
      cases i <;> simp [sanovHom,shear]
  change (sanovHom (FreeGroup.mk [c] * FreeGroup.mk w)).val = _
  rw [_root_.map_mul,SpecialLinearGroup.coe_mul,eq]; rfl

-- The sign of the leading shear records which half of a cone is occupied.
private def zone (c : Bool × Bool) (x y : ℤ) : Prop :=
  let heavy := if c.1 then y else x
  let light := if c.1 then x else y
  let z := if c.2 then heavy else -heavy
  0 < light ∧ light < z ∨ z < light ∧ light < 0

private theorem ping (c d : Bool × Bool) (h : c.1 = d.1 → c.2 = d.2)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) (hz : zone d (A 0 j) (A 1 j)) :
    zone c ((shear c * A) 0 j) ((shear c * A) 1 j) := by
  rcases c with ⟨a,b⟩; rcases d with ⟨e,f⟩
  cases a <;> cases b <;> cases e <;> cases f <;>
    simp [zone,shear,Matrix.mul_apply,Fin.sum_univ_two] at h hz ⊢ <;> omega

private theorem ping_word (c : Bool × Bool) (w : Letters) (h : IsReduced (c::w)) :
    ∃ j, zone c (smat (c::w) 0 j) (smat (c::w) 1 j) := by
  induction w generalizing c with
  | nil =>
    have he : smat [] = 1 := by change (sanovHom 1).val = _; rw [_root_.map_one]; rfl
    rw [smat_cons,he,mul_one]
    exact ⟨if c.1 then 0 else 1,by rcases c with ⟨a,b⟩; cases a <;> cases b <;> norm_num [zone,shear]⟩
  | cons d w ih =>
    obtain ⟨hc,hd⟩ := isReduced_cons_cons.mp h
    obtain ⟨j,hj⟩ := ih d hd
    exact ⟨j,by rw [smat_cons]; exact ping c d hc _ j hj⟩

theorem sanovHom_injective : Function.Injective sanovHom := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have he : smat x.toWord = 1 := by rw [smat,mk_toWord,hx]; rfl
  have hr := isReduced_toWord (x := x)
  apply toWord_injective
  rw [toWord_one]
  cases hw : x.toWord with
  | nil => rfl
  | cons c w =>
    rw [hw] at hr he
    obtain ⟨j,hj⟩ := ping_word c w hr
    rw [he] at hj
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> fin_cases j <;> norm_num [zone,Matrix.one_apply] at hj

theorem sanovHom_entry_bound (w : Letters) (i j : Fin 2) :
    |sanovHom (FreeGroup.mk w) i j| ≤ 3^w.length := by
  change |smat w i j| ≤ _
  induction w generalizing i with
  | nil =>
    have he : smat [] = 1 := by change (sanovHom 1).val = _; rw [_root_.map_one]; rfl
    simp [he,Matrix.one_apply]; split <;> norm_num
  | cons c w ih =>
    have h0 := abs_le.mp (ih 0)
    have h1 := abs_le.mp (ih 1)
    rw [smat_cons,length_cons,pow_succ,abs_le]
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> fin_cases i <;>
      simp [shear,Matrix.mul_apply,Fin.sum_univ_two] <;> omega

end Sanov
end RhoFloor.Track62
