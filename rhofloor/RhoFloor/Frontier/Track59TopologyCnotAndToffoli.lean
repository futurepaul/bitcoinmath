module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track59
open Finset Matrix
noncomputable section

section Cuts
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Binary (V : Type) := Matrix V V (ZMod 2)
abbrev Graph (V : Type) := Finset (V × V)

def Adj (G : Graph V) (x y : V) := (x,y) ∈ G ∨ (y,x) ∈ G
abbrev Circuit (G : Graph V) := List {e : V × V // Adj G e.1 e.2}
def cnotGraphSize (G : Graph V) (c : Circuit G) := c.length

def rowAdd (M : Binary V) (x y : V) : Binary V :=
  Matrix.of fun i j => M i j + if i = x then M y j else 0

def runCnot {G : Graph V} : Circuit G → Binary V
  | [] => 1
  | e :: c => rowAdd (runCnot c) e.val.1 e.val.2

def block (M : Binary V) (S : Finset V) := M.submatrix
  (fun i : S => i.val) (fun i : ↥(Sᶜ) => i.val)
def pairRank (M : Binary V) (S : Finset V) := (block M S).rank + (block M Sᶜ).rank

private theorem rank_plus {ι κ : Type} [Fintype κ] (A B : Matrix ι κ (ZMod 2)) [Fintype ι] :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem block_step (M : Binary V) (S : Finset V) (x y : V) :
    (block (rowAdd M x y) S).rank ≤ (block M S).rank +
      (if x ∈ S ∧ y ∉ S then 1 else 0) := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · let u : S → ZMod 2 := fun i => if i.val = x then 1 else 0
      let v : S → ZMod 2 := fun i => if i.val = y then 1 else 0
      have eq : block (rowAdd M x y) S = (1 + vecMulVec u v) * block M S := by
        rw [Matrix.add_mul,Matrix.one_mul]
        ext i j
        have e (k : S) : k.val = y ↔ k = ⟨y,hy⟩ := by rw [Subtype.ext_iff]
        rw [Matrix.add_apply,Matrix.mul_apply]
        simp [block,rowAdd,vecMulVec_apply,u,v,e,ite_mul]
      rw [eq,ite_eq_right (by simp [hy]),add_zero]
      exact rank_mul_le_right _ _
    · let u : S → ZMod 2 := fun i => if i.val = x then 1 else 0
      let v : ↥(Sᶜ) → ZMod 2 := fun i => M y i.val
      have eq : block (rowAdd M x y) S = block M S + vecMulVec u v := by
        ext i j; simp [block,rowAdd,vecMulVec_apply,u,v,ite_mul]
      rw [eq,ite_eq_left ⟨hx,hy⟩]
      exact (rank_plus _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)
  · have e : block (rowAdd M x y) S = block M S := by
      ext i j
      have hi : i.val ≠ x := by rintro rfl; exact hx i.property
      simp [block,rowAdd,hi]
    rw [e]; omega

structure WeightedCutFamily (V : Type) where
  index : Type
  finite : Fintype index
  side : index → Finset V
  weight : index → ℝ
  nonneg : ∀ i, 0 ≤ weight i

attribute [instance] WeightedCutFamily.finite

def cutRankPotential (C : WeightedCutFamily V) (M : Binary V) :=
  ∑ i, C.weight i * (pairRank M (C.side i) : ℝ)
def crossing (S : Finset V) (x y : V) : ℝ := if x ∈ S ↔ y ∈ S then 0 else 1
def load (C : WeightedCutFamily V) (x y : V) :=
  ∑ i, C.weight i * crossing (C.side i) x y
def maxEdgeCongestion (C : WeightedCutFamily V) (G : Graph V) : ℝ :=
  if h : G.Nonempty then G.sup' h (fun e => load C e.1 e.2) else 0

omit [Fintype V] in
theorem load_le (C : WeightedCutFamily V) (G : Graph V) {x y} (h : Adj G x y) :
    load C x y ≤ maxEdgeCongestion C G := by
  have aux (i j : V) (e : (i,j) ∈ G) : load C i j ≤ maxEdgeCongestion C G := by
    rw [maxEdgeCongestion,dite_eq_left (show G.Nonempty from ⟨_,e⟩)]
    exact Finset.le_sup' (fun t => load C t.1 t.2) e
  rcases h with h|h
  · exact aux _ _ h
  · have e : load C x y = load C y x := by
      apply Finset.sum_congr rfl
      intro i _
      unfold crossing; split_ifs <;> grind
    rw [e]; exact aux _ _ h

theorem cutRank_step (C : WeightedCutFamily V) (M : Binary V) (x y : V) :
    cutRankPotential C (rowAdd M x y) ≤ cutRankPotential C M + load C x y := by
  unfold cutRankPotential load
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (C.nonneg i)
  let S := C.side i
  have a := block_step M S x y
  have b := block_step M Sᶜ x y
  change (pairRank _ S : ℝ) ≤ (pairRank M S : ℝ) + crossing S x y
  unfold pairRank crossing
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp only [mem_compl,hx,hy,not_true_eq_false,not_false_eq_true,and_true,and_false,iff_true,iff_false,↓reduceIte] at a b ⊢ <;>
    norm_cast <;> omega

theorem cnotGraph_dualCutRank_lb (C : WeightedCutFamily V) (G : Graph V) (c : Circuit G) :
    cutRankPotential C (runCnot c) ≤ maxEdgeCongestion C G * cnotGraphSize G c := by
  unfold cnotGraphSize
  induction c with
  | nil =>
    have e (S : Finset V) : block 1 S = 0 := by
      ext i j
      have h : i.val ≠ j.val := by
        intro h
        exact (mem_compl.mp j.property) (h ▸ i.property)
      simp [block,h]
    simp [runCnot,cutRankPotential,pairRank,e]
  | cons e c ih =>
    rw [runCnot,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (cutRank_step _ _ _ _).trans (add_le_add ih (load_le C G e.property))

theorem pairRank_le (M : Binary V) (S : Finset V) :
    pairRank M S ≤ 2*min S.card Sᶜ.card := by
  have h (T : Finset V) : (block M T).rank ≤ min T.card Tᶜ.card := by
    apply le_min
    · simpa using rank_le_card_height (block M T)
    · simpa only [Fintype.card_coe] using rank_le_card_width (block M T)
  have e := h Sᶜ
  have l := h S
  have f : min Sᶜ.card Sᶜᶜ.card = min S.card Sᶜ.card := by rw [compl_compl,min_comm]
  unfold pairRank
  omega

def boundary (G : Graph V) (S : Finset V) := ∑ e ∈ G, crossing S e.1 e.2

theorem cutRankPotential_le_edgeExpansion_ceiling (C : WeightedCutFamily V) (G : Graph V)
    (M : Binary V) (phi : ℝ) (hp : 0 ≤ phi)
    (h : ∀ S : Finset V, phi * (min S.card Sᶜ.card : ℕ) ≤ boundary G S) :
    cutRankPotential C M * phi ≤ 2 * G.card * maxEdgeCongestion C G := by
  calc
    _ ≤ ∑ i, 2*C.weight i * boundary G (C.side i) := by
      rw [cutRankPotential,Finset.sum_mul]
      apply sum_le_sum
      intro i _
      have e : (pairRank M (C.side i):ℝ) ≤ 2*(min (C.side i).card (C.side i)ᶜ.card:ℕ) := by
        exact_mod_cast pairRank_le M (C.side i)
      have t := mul_le_mul_of_nonneg_right e hp
      have w := C.nonneg i
      nlinarith [mul_le_mul_of_nonneg_left (h (C.side i)) w, mul_le_mul_of_nonneg_left t w]
    _ = ∑ e ∈ G, 2*load C e.1 e.2 := by
      simp only [boundary,load,Finset.mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ G, 2*maxEdgeCongestion C G := by
      apply sum_le_sum
      exact fun e he => mul_le_mul_of_nonneg_left (load_le C G (Or.inl he)) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
inductive Route (G : Graph V) : V → V → ℕ → Prop
  | here (x) : Route G x x 0
  | next {x y z n} : Adj G x y → Route G y z n → Route G x z (n+1)

omit [Fintype V] in
theorem route_load (C : WeightedCutFamily V) {G : Graph V} {x y : V} {n : ℕ}
    (h : Route G x y n) : load C x y ≤ n * maxEdgeCongestion C G := by
  induction h with
  | here => simp [load,crossing]
  | @next x y z n e _ ih =>
    push_cast
    rw [add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add (load_le C G e) ih)
    unfold load
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (C.nonneg i)
    unfold crossing
    split_ifs <;> first | norm_num1; done | tauto

private theorem pair_sum (M : Binary V) (S : Finset V) :
    (Fintype.card V:ℝ) * pairRank M S ≤ 4 * ∑ x, ∑ y, crossing S x y := by
  have e : (S.card:ℝ)*Sᶜ.card ≤ ∑ x, ∑ y, crossing S x y := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, crossing S x y := by
        have h : ∑ x ∈ S, ∑ y ∈ Sᶜ, crossing S x y = ∑ _ ∈ S, ∑ _ ∈ Sᶜ, (1:ℝ) :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [crossing,hx,mem_compl.mp hy]
        rw [h]; simp
      _ ≤ _ := by
        have hn (x y : V) : 0 ≤ crossing S x y := by unfold crossing; split <;> norm_num
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun x _ _ => sum_nonneg fun y _ => hn x y))
        exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun y _ _ => hn x y)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))
  norm_cast
  have h := pairRank_le M S
  have f : S.card + Sᶜ.card = Fintype.card V := by simp [Finset.card_compl,Finset.card_le_univ]
  rcases min_choice S.card Sᶜ.card with hl|hl <;> nlinarith [min_le_left S.card Sᶜ.card,
    min_le_right S.card Sᶜ.card]

def averageDistance (dist : V → V → ℕ) : ℝ :=
  (∑ x, ∑ y, (dist x y : ℝ)) / (Fintype.card V : ℝ)^2

theorem cutRankPotential_le_averageDistance_ceiling [Nonempty V] (C : WeightedCutFamily V)
    (G : Graph V) (M : Binary V) (dist : V → V → ℕ) (hd : ∀ x y, Route G x y (dist x y)) :
    cutRankPotential C M ≤ 4 * Fintype.card V * averageDistance dist * maxEdgeCongestion C G := by
  have hp : 0 < (Fintype.card V:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ∑ i, C.weight i * (4 * ∑ x, ∑ y, crossing (C.side i) x y) := by
      rw [cutRankPotential,Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pair_sum M _) (C.nonneg i)
    _ = 4 * ∑ x, ∑ y, load C x y := by
      simp only [load,mul_left_comm (C.weight _) 4,← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 4 * ∑ x, ∑ y, (dist x y:ℝ)*maxEdgeCongestion C G :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ =>
        route_load C (hd x y)) (by norm_num)
    _ = _ := by simp only [← Finset.sum_mul,averageDistance]; field_simp

def unitCuts {I : Type} [Fintype I] (S : I → Finset V) : WeightedCutFamily V :=
  ⟨I,inferInstance,S,fun _ => 1,fun _ => zero_le_one⟩

theorem disjointCuts_lb {I : Type} [Fintype I] (S : I → Finset V) (G : Graph V)
    (c : Circuit G) (h : ∀ e ∈ G, ∃ i, ∀ j, j ≠ i → (e.1 ∈ S j ↔ e.2 ∈ S j)) :
    ∑ i, pairRank (runCnot c) (S i) ≤ cnotGraphSize G c := by
  have hm : maxEdgeCongestion (unitCuts S) G ≤ 1 := by
    unfold maxEdgeCongestion
    split
    · apply Finset.sup'_le
      intro e he
      obtain ⟨i,hi⟩ := h e he
      change (∑ j, (1:ℝ)*crossing (S j) e.1 e.2) ≤ 1
      rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [crossing,hi j hj])]
      simp [crossing]; split <;> norm_num
    · norm_num
  have t := (cnotGraph_dualCutRank_lb (unitCuts S) G c).trans
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  change ∑ i, (1:ℝ)*pairRank (runCnot c) (S i) ≤ 1*cnotGraphSize G c at t
  simpa only [one_mul,← Nat.cast_sum,Nat.cast_le] using t

/-- Each fundamental tree cut separates only its own edge. -/
theorem tree_full_block_lb (G : Graph V) (c : Circuit G) (S : ↥G → Finset V)
    (h : ∀ e f : ↥G, e ≠ f → (e.val.1 ∈ S f ↔ e.val.2 ∈ S f))
    (full : ∀ e, 2 * min (S e).card (S e)ᶜ.card ≤ pairRank (runCnot c) (S e)) :
    ∑ e, 2 * min (S e).card (S e)ᶜ.card ≤ cnotGraphSize G c :=
  (sum_le_sum fun e _ => full e).trans
    (disjointCuts_lb S G c fun e he => ⟨⟨e,he⟩,fun j hj => h _ j (Ne.symm hj)⟩)

def permMatrix (f : V → V) : Binary V := Matrix.of fun i j => if f i = j then 1 else 0

theorem permutation_block_lb (S : Finset V) (f : V → V) (hf : Function.Injective f)
    {I : Type} [Fintype I] [DecidableEq I] (u : I → V) (hu : Function.Injective u)
    (hin : ∀ i, u i ∈ S) (hout : ∀ i, f (u i) ∉ S) :
    Fintype.card I ≤ (block (permMatrix f) S).rank := by
  let r (i : I) : S := ⟨u i,hin i⟩
  let c (i : I) : ↥(Sᶜ) := ⟨f (u i),mem_compl.mpr (hout i)⟩
  have e : (block (permMatrix f) S).submatrix r c = 1 := by
    ext i j
    simp [block,permMatrix,r,c,hf.eq_iff,hu.eq_iff,Matrix.one_apply]
  have t := rank_submatrix_le (block (permMatrix f) S) r c
  rwa [e,rank_one] at t

theorem tree_cnot_lb (G : Graph V) (c : Circuit G) (S : ↥G → Finset V)
    (h : ∀ e f : ↥G, e ≠ f → (e.val.1 ∈ S f ↔ e.val.2 ∈ S f))
    (f : V → V) (hf : Function.Involutive f) (hc : runCnot c = permMatrix f)
    (mirror : ∀ e, ∀ x ∈ S e, f x ∉ S e) :
    ∑ e, 2 * (S e).card ≤ cnotGraphSize G c := by
  apply le_trans _ (disjointCuts_lb S G c fun e he =>
    ⟨⟨e,he⟩,fun j hj => h _ j (Ne.symm hj)⟩)
  rw [hc]
  apply sum_le_sum
  intro e _
  let u := fun i : S e => i.val
  have l := permutation_block_lb (S e) f hf.injective u Subtype.val_injective
    (fun i => i.property) (fun i => mirror e _ i.property)
  have r := permutation_block_lb (S e)ᶜ f hf.injective (f ∘ u)
    (hf.injective.comp Subtype.val_injective) (fun i => mem_compl.mpr (mirror e _ i.property))
    (fun i => by simp [hf (u i),u])
  rw [Fintype.card_coe] at l r
  rw [two_mul]
  exact Nat.add_le_add l r

end Cuts
section Grid
abbrev Grid (L d : ℕ) := Fin d → Fin L

def dGridGraph (L d : ℕ) : Graph (Grid L d) :=
  univ.filter fun e => ∃ i, (e.1 i).val + 1 = (e.2 i).val ∧ ∀ j, j ≠ i → e.1 j = e.2 j

def reverseGrid {L d : ℕ} (x : Grid L d) : Grid L d := fun i => Fin.rev (x i)

def slice {L d : ℕ} (p : Fin d × Fin (L+1)) : Finset (Grid L d) :=
  univ.filter fun x => (x p.1).val < p.2.val

theorem grid_pairRank {L d : ℕ} (i : Fin (d+1)) (k : Fin (L+1)) :
    2*min k.val (L-k.val)*L^d ≤ pairRank (permMatrix reverseGrid) (slice (L := L) (i,k)) := by
  let I := Fin (min k.val (L-k.val)) × Grid L d
  let u (p : I) : Grid L (d+1) :=
    i.insertNth (α := fun _ => Fin L) ⟨p.1.val,by have := p.1.isLt; omega⟩ p.2
  have inj : Function.Injective u := by
    intro p q h
    obtain ⟨e,f⟩ := Fin.insertNth_injective2 (α := fun _ => Fin L) (p := i) h
    exact Prod.ext (Fin.ext (congrArg (@Fin.val L) e)) f
  have hrev : Function.Involutive (reverseGrid (L := L) (d := d+1)) :=
    fun x => funext fun j => Fin.rev_involutive (x j)
  have hl (p : I) : u p ∈ slice (L := L) (i,k) := by
    simp [slice,u]
    have := p.1.isLt; omega
  have hr (p : I) : reverseGrid (u p) ∉ slice (L := L) (i,k) := by
    simp [reverseGrid,slice,u,Fin.val_rev]
    have := p.1.isLt; omega
  have t := permutation_block_lb _ _ hrev.injective u inj hl hr
  have s := permutation_block_lb (slice (L := L) (i,k))ᶜ _ hrev.injective
    (reverseGrid ∘ u) (hrev.injective.comp inj) (fun p => mem_compl.mpr (hr p))
    (fun p => by simpa [Function.comp_def,hrev (u p)] using hl p)
  have e : Fintype.card I = min k.val (L-k.val)*L^d := by simp [I,Grid]
  unfold pairRank
  rw [mul_assoc,two_mul,← e]
  exact Nat.add_le_add t s

private theorem triangle_sum (L : ℕ) :
    ∑ k ∈ Finset.range (L+1), min k (L-k) = L^2/4 := by
  induction L using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more L ih _ =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    have h : ∑ k ∈ Finset.range (L+1), min (k+1) (L+2-(k+1)) =
        ∑ k ∈ Finset.range (L+1), (min k (L-k)+1) :=
      Finset.sum_congr rfl (fun k hk => by rw [mem_range] at hk; omega)
    rw [h,sum_add_distrib,ih,sum_const,card_range,smul_eq_mul]
    have e : (L+2)^2 = L^2+4*L+4 := by ring
    omega

theorem dGrid_rev_cnot_lb (L d : ℕ) (c : Circuit (dGridGraph L d))
    (h : runCnot c = permMatrix reverseGrid) :
    2 * d * L ^ (d - 1) * (L ^ 2 / 4) ≤ cnotGraphSize (dGridGraph L d) c := by
  cases d with
  | zero => simp
  | succ d =>
    apply le_trans _ (disjointCuts_lb slice _ c (by
      intro e he
      obtain ⟨i,hi,t⟩ := (mem_filter.mp he).2
      refine ⟨(i,(e.2 i).castSucc),?_⟩
      rintro ⟨j,k⟩ hne
      simp only [slice,mem_filter,mem_univ,true_and]
      by_cases hj : j = i
      · subst j
        have hn : k.val ≠ (e.2 i).val := fun f => hne (Prod.ext rfl (Fin.ext f))
        omega
      · rw [t j hj]))
    rw [h,Fintype.sum_prod_type]
    apply le_trans _ (sum_le_sum (fun i _ => sum_le_sum (fun k _ => grid_pairRank i k)))
    have hs : ∑ k : Fin (L+1), min k.val (L-k.val) = L^2/4 := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k => min k (L-k)) (L+1)).trans (triangle_sum L)
    simp only [← Finset.sum_mul,← Finset.mul_sum,hs,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.add_sub_cancel]
    exact le_of_eq (by ring)

end Grid
section Boolean
abbrev Bit := ZMod 2
abbrev Input (N : ℕ) := Fin N → Bit
abbrev BFun (N : ℕ) := Input N → Bit

variable {N : ℕ}

def monomial (S : Finset (Fin N)) : BFun N := fun x => ∏ i ∈ S, x i
def vector (T : Finset (Fin N)) : Input N := fun i => if i ∈ T then 1 else 0
def anfCoeff (f : BFun N) (S : Finset (Fin N)) := ∑ T ∈ S.powerset, f (vector T)
def anfDegree (f : BFun N) :=
  (univ.filter fun S => anfCoeff f S ≠ 0).sup Finset.card

private theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

private theorem mono_value (S T : Finset (Fin N)) :
    monomial S (vector T) = if S ⊆ T then 1 else 0 := by
  unfold monomial
  split
  · next h => exact prod_eq_one fun i hi => by simp [vector,h hi]
  · next h =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    exact prod_eq_zero hi (by simp [vector,hn])

theorem anfCoeff_monomial (A S : Finset (Fin N)) :
    anfCoeff (monomial A) S = if A = S then 1 else 0 := by
  unfold anfCoeff
  simp_rw [mono_value]
  by_cases h : S ⊆ A
  · rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
    · simp [show A ⊆ S ↔ A = S from ⟨fun e => Subset.antisymm e h,fun e => e ▸ Subset.refl _⟩]
    · intro T ht ne
      exact ite_eq_right fun e => ne (Subset.antisymm (mem_powerset.mp ht) (h.trans e))
  obtain ⟨j,hj,hA⟩ := not_subset.mp h
  rw [ite_eq_right (show A ≠ S by rintro rfl; exact h (Subset.refl _))]
  let toggle (T : Finset (Fin N)) := if j ∈ T then T.erase j else insert j T
  have mem (T : Finset (Fin N)) (i : Fin N) :
      i ∈ toggle T ↔ if i = j then i ∉ T else i ∈ T := by
    simp only [toggle]; split_ifs <;> simp_all
  apply sum_involution (fun T _ => toggle T)
  · intro T _
    have e : A ⊆ toggle T ↔ A ⊆ T := by
      simp only [subset_iff,mem]; grind
    simp only [e]
    split <;> decide
  · intro T _ _ e
    have t := mem T j
    rw [e] at t; simp at t
  · intro T ht
    rw [mem_powerset] at *
    intro i hi
    rw [mem] at hi
    split at hi
    · next e => exact e.symm ▸ hj
    · exact ht hi
  · intro T _
    ext i; simp only [mem]; split <;> simp

inductive Poly (d : ℕ) : BFun N → Prop
  | zero : Poly d 0
  | atom (S : Finset (Fin N)) : S.card ≤ d → Poly d (monomial S)
  | plus {f g} : Poly d f → Poly d g → Poly d (f+g)

variable {d e : ℕ} {f g : BFun N}

theorem Poly.raise (h : Poly d f) (l : d ≤ e) : Poly e f := by
  induction h with
  | zero => exact .zero
  | atom S h => exact .atom _ (h.trans l)
  | plus _ _ a b => exact .plus a b

theorem Poly.times (h : Poly d f) (k : Poly e g) : Poly (d+e) (f*g) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | plus _ _ a b => rw [add_mul]; exact .plus a b
  | atom A ha =>
    induction k with
    | zero => rw [mul_zero]; exact .zero
    | plus _ _ a b => rw [mul_add]; exact .plus a b
    | atom B hb =>
      have t : monomial A * monomial B = monomial (A ∪ B) := by
        funext x
        unfold monomial
        rw [Pi.mul_apply,← prod_union_inter]
        by_cases h : ∃ i ∈ A ∩ B, x i = 0
        · obtain ⟨i,hi,he⟩ := h
          rw [prod_eq_zero (mem_union_left B (mem_inter.mp hi).1) he,zero_mul]
        · push Not at h
          rw [prod_eq_one (s := A ∩ B) (fun i hi => (bit_cases _).resolve_left (h i hi)),mul_one]
      rw [t]
      exact .atom _ ((card_union_le A B).trans (Nat.add_le_add ha hb))

theorem Poly.bound (h : Poly d f) : anfDegree f ≤ d := by
  apply Finset.sup_le
  intro S hS
  have hn := (mem_filter.mp hS).2
  by_contra! hl
  apply hn
  clear hS hn
  induction h with
  | zero => simp [anfCoeff]
  | atom A ha => rw [anfCoeff_monomial,ite_eq_right (by rintro rfl; omega)]
  | plus _ _ a b => simpa [anfCoeff,sum_add_distrib] using congrArg₂ (· + ·) a b

theorem proj_poly (i : Fin N) : Poly 1 (fun x => x i) := by
  rw [show (fun x : Input N => x i) = monomial {i} by ext; simp [monomial]]
  exact .atom _ (by simp)

inductive LogicGate (W : Type)
  | flip (t : W)
  | xor (t a : W)
  | toffoli (t a b : W)

variable {W : Type} [DecidableEq W]

def gateEval : LogicGate W → (W → Bit) → W → Bit
  | .flip t, x, i => if i = t then x t + 1 else x i
  | .xor t a, x, i => if i = t then x t + x a else x i
  | .toffoli t a b, x, i => if i = t then x t + x a * x b else x i

def runLogic : List (LogicGate W) → (W → Bit) → W → Bit
  | [], x => x
  | g::gs, x => runLogic gs (gateEval g x)

def toffoliCount : List (LogicGate W) → ℕ
  | [] => 0
  | .toffoli _ _ _ :: gs => toffoliCount gs + 1
  | _ :: gs => toffoliCount gs

private theorem xor_poly (x : Input N → W → Bit) (hx : ∀ i, Poly 1 (fun z => x z i))
    (t a : W) (i : W) : Poly 1 (fun z => gateEval (.xor t a) (x z) i) := by
  by_cases e : i = t
  · subst i; simp only [gateEval,↓reduceIte]; exact (hx t).plus (hx a)
  · simpa [gateEval,e] using hx i

theorem logic_poly (c : List (LogicGate W)) (x : Input N → W → Bit)
    (hx : ∀ i, Poly 1 (fun z => x z i)) (i : W) :
    Poly (toffoliCount c + 1) (fun z => runLogic c (x z) i) := by
  induction c generalizing x with
  | nil => exact hx i
  | cons g c ih =>
    cases g with
    | xor t a => exact ih _ (xor_poly x hx t a)
    | flip t =>
      apply ih (fun z => gateEval (.flip t) (x z))
      intro j
      by_cases e : j = t
      · subst j; simp only [gateEval,↓reduceIte]
        have one : Poly 1 (fun _ : Input N => (1:Bit)) := by
          rw [show (fun _ : Input N => (1:Bit)) = monomial ∅ by ext; simp [monomial]]
          exact .atom _ (by simp)
        exact (hx t).plus one
      · simpa [gateEval,e] using hx j
    | toffoli t a b =>
      let f₀ := fun z => runLogic c (x z) i
      let f₁ := fun z => runLogic c (gateEval (.xor t b) (x z)) i
      have eq : (fun z => runLogic (.toffoli t a b :: c) (x z) i) =
          f₀ + (f₀ + f₁) * (fun z => x z a) := by
        funext z
        simp only [runLogic,Pi.add_apply,Pi.mul_apply]
        rcases bit_cases (x z a) with h|h
        · have e : gateEval (.toffoli t a b) (x z) = x z := by
            ext j; simp [gateEval,h]; rintro rfl; rfl
          simp [e,f₀,h]
        · have e : gateEval (.toffoli t a b) (x z) = gateEval (.xor t b) (x z) := by
            ext j; simp [gateEval,h]
          have f : f₀ z + f₀ z = 0 := by rcases bit_cases (f₀ z) with g|g <;> rw [g] <;> decide
          rw [h,mul_one,← add_assoc,f,zero_add,e]
      rw [eq,toffoliCount]
      have l := ih x hx
      exact (l.raise (Nat.le_succ _)).plus ((l.plus (ih _ (xor_poly x hx t b))).times (hx a))

theorem toffoli_anf_degree_le_succ (c : List (LogicGate W)) (x : Input N → W → Bit)
    (hx : ∀ i, Poly 1 (fun z => x z i)) (i : W) :
    anfDegree (fun z => runLogic c (x z) i) ≤ toffoliCount c + 1 :=
  (logic_poly c x hx i).bound
theorem controlledX_toffoli_lb (c : List (LogicGate W)) (x : Input N → W → Bit)
    (hx : ∀ i, Poly 1 (fun z => x z i)) (i : W) (j : Fin N)
    (S : Finset (Fin N)) (hS : j ∉ S)
    (hc : ∀ z, runLogic c (x z) i = z j + monomial S z) :
    S.card - 1 ≤ toffoliCount c := by
  have h : anfCoeff (fun z => runLogic c (x z) i) S = 1 := by
    have hj : ∀ T ∈ S.powerset, vector T j = 0 := fun T ht =>
      ite_eq_right (fun e => hS (mem_powerset.mp ht e))
    rw [anfCoeff]
    simp_rw [hc,sum_add_distrib]
    rw [sum_eq_zero hj,zero_add]
    simpa only [anfCoeff,↓reduceIte] using anfCoeff_monomial S S
  have t := toffoli_anf_degree_le_succ c x hx i
  have b : S.card ≤ anfDegree (fun z => runLogic c (x z) i) :=
    Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S,by rw [h]; exact one_ne_zero⟩)
  omega

def controlledX (t : Fin N) (S : Finset (Fin N)) (x : Input N) : Input N :=
  fun i => if i = t then x t + monomial S x else x i

/-- One commutator step replaces a control by two fresh controls. -/
theorem cascade_step (t a b c : Fin N) (S : Finset (Fin N))
    (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ht : t ∉ S) (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (x : Input N) :
    let K := controlledX t (insert a S)
    let T := gateEval (.toffoli a b c)
    K (T (K (T x))) = controlledX t (insert b (insert c S)) x := by
  let K := controlledX t (insert a S)
  let T := gateEval (.toffoli a b c)
  have key (z : Input N) : K z t = z t + z a * monomial S z := by
    simp [K,controlledX,monomial,ha]
  have mT (z : Input N) : monomial S (T z) = monomial S z := by
    apply prod_congr rfl
    intro i hi
    simp [T,gateEval,show i ≠ a by rintro rfl; contradiction]
  have mK (z : Input N) : monomial S (K z) = monomial S z := by
    apply prod_congr rfl
    intro i hi
    simp [K,controlledX,show i ≠ t by rintro rfl; contradiction]
  have pair (r : Bit) : r + r = 0 := by revert r; decide
  change K (T (K (T x))) = _
  ext i
  by_cases e : i = t
  · subst i
    rw [key,mT,mK,mT]
    have tt (z : Input N) : T z t = z t := by simp [T,gateEval,hta]
    rw [tt,key,mT,tt]
    simp [T,K,gateEval,controlledX,Ne.symm hta,Ne.symm htb,Ne.symm htc,Ne.symm hab,
      Ne.symm hac,monomial,hbc,hb,hc]
    linear_combination (∏ j ∈ S, x j) * pair (x a) + x b * x c * (∏ j ∈ S, x j) * pair 1
  · by_cases ea : i = a
    · subst i
      simp [T,K,gateEval,controlledX,e,Ne.symm htb,Ne.symm htc,Ne.symm hab,Ne.symm hac,
        add_assoc,pair]
    · simp [K,T,gateEval,controlledX,e,ea]

def cubeEquiv (N : ℕ) : Finset (Fin N) ≃ Input N where
  toFun := vector
  invFun := fun x => univ.filter (fun i => x i = 1)
  left_inv := by intro S; ext i; simp [vector]
  right_inv := by
    intro x
    ext i
    rcases bit_cases (x i) with h|h <;> simp [vector,h]

theorem bijection_anf_degree_lt_N (hN : 2 ≤ N) (F : Input N ≃ Input N) (i : Fin N) :
    anfDegree (fun x => F x i) ≤ N-1 := by
  have e : ({i} : Finset (Fin N)) ≠ univ := by
    intro h
    have := congrArg Finset.card h
    simp at this; omega
  have top : anfCoeff (fun x => F x i) univ = 0 := by
    have h := anfCoeff_monomial {i} univ
    rw [ite_eq_right e] at h
    have u : (univ : Finset (Fin N)).powerset = univ := by ext; simp
    have t : ∑ x : Input N, x i = 0 := by
      rw [← Equiv.sum_comp (cubeEquiv N) (fun x => x i)]
      simpa [cubeEquiv,anfCoeff,u,monomial] using h
    rw [anfCoeff,u]
    exact ((Equiv.sum_comp ((cubeEquiv N).trans F) (fun x => x i))).trans t
  apply Finset.sup_le
  intro S hs
  have h : S ≠ univ := by
    rintro rfl; exact (mem_filter.mp hs).2 top
  have t := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ S) h)
  simp at t; omega

end Boolean
end
end RhoFloor.Track59
