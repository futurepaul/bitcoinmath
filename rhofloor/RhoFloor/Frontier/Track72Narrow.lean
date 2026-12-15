module

public import RhoFloor.Frontier.Track72Counting

/-! A second count for clean paths. When the cumulative space is large,
Track 67 compresses the live register. Each charged step can be encoded
by two controls followed by a fresh affine register. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

open Finset
open scoped Classical
variable [Fintype X] {w t : ℕ}

def nextSpaces (w : ℕ) (P : Space X) : Finset (Space X) :=
  insert P ((choices P).biUnion (fun Q => (outputs w Q).image (fun f => aff (coords f))))

def narrow (w : ℕ) (S : Space X) : ℕ → Finset (Space X)
  | 0 => {S}
  | t+1 => (narrow w S t).biUnion (nextSpaces w)

def slot (w : ℕ) := 2*(w+1)+w*(w+2)+1

theorem next_count (h : dim P ≤ w+1) : #(nextSpaces w P) ≤ 2^slot w := by
  have he : #((choices P).biUnion (fun Q => (outputs w Q).image (fun f => aff (coords f)))) ≤
      2^(2*(w+1)+w*(w+2)) := by
    rw [pow_add]
    refine (card_biUnion_le_card_mul _ _ (2^(w*(w+2))) ?_).trans
      (Nat.mul_le_mul_right _ ((choices_bound P).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))))
    intro Q hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hq
    exact card_image_le.trans ((output_bound _ _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ ((dim_plus ..).trans (by omega)))))
  rw [slot,pow_succ]
  exact (card_insert_le ..).trans (by have := Nat.one_le_pow (2*(w+1)+w*(w+2)) 2 (by decide)
                                      omega)

theorem narrow_count [Nonempty X] (h : dim S ≤ w+1) (t : ℕ) :
    #(narrow w S t) ≤ 2^(t*slot w) ∧ ∀ P ∈ narrow w S t, dim P ≤ w+1 := by
  induction t with
  | zero => simp [narrow,h]
  | succ t ih =>
    rw [narrow,Nat.succ_mul,pow_add]
    refine ⟨(card_biUnion_le_card_mul _ _ _ (fun _ hp => next_count (ih.2 _ hp))).trans
      (Nat.mul_le_mul_right _ ih.1), ?_⟩
    intro P hp
    obtain ⟨Q,hq,hp⟩ := mem_biUnion.mp hp
    rcases mem_insert.mp hp with rfl|hs
    · exact ih.2 _ hq
    obtain ⟨_,_,hs⟩ := mem_biUnion.mp hs
    obtain ⟨f,_,rfl⟩ := mem_image.mp hs
    have h₁ := finrank_sup_add_finrank_inf_eq (1 : Space X) (lin (coords f))
    have h₂ := lin_dim (coords f)
    rw [Fintype.card_fin] at h₂
    change dim _ + dim _ = dim (1 : Space X) + dim _ at h₁
    rw [dim_one] at h₁
    unfold aff
    omega

theorem transition [Fintype I] {y : Reg I X} (width : Fintype.card I ≤ w)
    (hq : Q ∈ choices P) (hy : aff y ≤ Q) :
    ∃ R ∈ nextSpaces w P, aff y ≤ R := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin w) by simpa)
  let a : I → Q := fun i => ⟨y i,hy (aff_mem _ i)⟩
  let z := Function.extend e a (fun _ => (0 : Q))
  let f : X → Cube w := fun x i => (z i).val x
  have hf : f ∈ outputs w Q := mem_image.mpr ⟨z,mem_univ _,rfl⟩
  refine ⟨aff (coords f),mem_insert_of_mem (mem_biUnion.mpr
    ⟨Q,hq,mem_image.mpr ⟨f,hf,rfl⟩⟩),aff_le (aff_one _) (fun i => ?_)⟩
  have he : coords f (e i) = y i := by
    funext x
    simp [coords,f,z,e.injective.extend_apply,a]
  exact he ▸ aff_mem (coords f) (e i)

theorem path_cover [Fintype I] {x y : Reg I X} {W : Space X}
    (width : Fintype.card I ≤ w) (p : Path x y t W)
    (hs : P ∈ narrow w S j) (hx : aff x ≤ P) :
    ∃ R ∈ narrow w S (j+t), aff y ≤ R := by
  induction p generalizing j P with
  | skip => exact ⟨_,hs,hx⟩
  | seq _ _ ih gh =>
    obtain ⟨Q,hq,hy⟩ := ih hs hx
    rw [← add_assoc]
    exact gh hq hy
  | @step x y i a t g ha he =>
    have eq := span_step ha he hx
    have le : aff y ≤ plus P a := by
      rw [← eq]
      exact le_trans le_sup_right le_sup_right
    cases g with
    | neg =>
      rw [plus_absorb (one_le.mp ((aff_one _).trans hx))] at le
      exact ⟨_,hs,le⟩
    | cx l _ =>
      rw [plus_absorb (hx (aff_mem x l))] at le
      exact ⟨_,hs,le⟩
    | ccx l r _ _ _ =>
      have hq : plus P (x l * x r) ∈ choices P :=
        mem_image.mpr ⟨(⟨_,hx (aff_mem x l)⟩,⟨_,hx (aff_mem x r)⟩),mem_univ _,rfl⟩
      obtain ⟨Q,hq,hy⟩ := transition width hq le
      rw [narrow]
      exact ⟨Q,mem_biUnion.mpr ⟨_,hs,hq⟩,hy⟩

theorem trim (p : Program S j P) :
    ∃ k, Program S k P ∧ dim P = dim S + k := by
  induction p with
  | start => exact ⟨0,.start,rfl⟩
  | @gate _ P a b _ ha hb ih =>
    by_cases h : a*b ∈ P
    · rwa [plus_absorb h]
    obtain ⟨k,g,hk⟩ := ih
    exact ⟨_,.gate g ha hb,by rw [dim_new h,hk,Nat.add_assoc]⟩

def compact (n w t : ℕ) := (narrow w (inputs n) t).biUnion (outputs n)

theorem compact_bound (hn : n ≤ w) :
    #(compact n w t) ≤ 2^(t*slot w+n*(w+1)) := by
  obtain ⟨bound,h⟩ := narrow_count (S := inputs n) (w := w) (by rw [input_dim]; omega) t
  rw [pow_add]
  exact (card_biUnion_le_card_mul _ _ _ (fun P hp =>
    (output_bound P n).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (h _ hp))))).trans (Nat.mul_le_mul_right _ bound)

theorem compress_or_small (F : Equiv.Perm (Cube n)) (h : Tclean F ≤ t)
    (bound : n + (t-k) ≤ w) : mc F ≤ k ∨ ⇑F ∈ compact n w t := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  obtain ⟨⟨_,_,p⟩,⟨_,_,q⟩⟩ := CleanToffoliCircuit.ends hc
  obtain ⟨l,g,hl⟩ := trim p
  by_cases small : l ≤ k
  · exact .inl ((mc_le ⟨_,g,q.le⟩).trans small)
  right
  rw [show dim (aff (coords (id : Cube n → Cube n))) = n+1 from input_dim n] at hl
  obtain ⟨D,hd,dt,ds⟩ := compress (L := k) C hc (by omega)
  have width : Fintype.card (Wires n D.scratch) ≤ w := by
    simp only [Wires,Fintype.card_sum,Fintype.card_fin]
    omega
  have path := D.trace
  rw [show D.result = _ from hd] at path
  obtain ⟨R,hr,hy⟩ := path_cover (S := inputs n) (P := inputs n) (j := 0) width path
    (by simp [narrow]) (clean_span _).le
  rw [zero_add] at hr
  rw [clean_span] at hy
  have mono : ∀ i ≥ D.toffolis, R ∈ narrow w (inputs n) i := by
    intro i hi
    induction hi with
    | refl => exact hr
    | step _ ih =>
      rw [narrow]
      exact mem_biUnion.mpr ⟨R,ih,mem_insert_self ..⟩
  exact mem_biUnion.mpr ⟨_,mono _ (by omega),mem_outputs hy⟩

theorem hard_clean (hn : n ≤ w) (hw : n+(t-k) ≤ w)
    (h : 2^(max (bits n n k) (t*slot w+n*(w+1))+1) < (2^n).factorial) :
    ∃ F : Equiv.Perm (Cube n), t < Tclean F := by
  by_contra! bad
  let s := descriptions n n k ∪ compact n w t
  have cover (F : Equiv.Perm (Cube n)) : ⇑F ∈ s :=
    mem_union.mpr ((compress_or_small F (bad F) hw).imp_left covered)
  let e : Equiv.Perm (Cube n) → ↥s := fun F => ⟨F,cover F⟩
  have inj : Function.Injective e := fun _ _ he => Equiv.ext (congrFun (congrArg Subtype.val he))
  have q := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_perm,cube_card,Fintype.card_coe] at q
  apply h.not_ge
  rw [pow_succ,mul_two]
  exact q.trans ((card_union_le ..).trans (Nat.add_le_add
    ((shannon ..).trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
    ((compact_bound hn).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))))

end RhoFloor.Track72
