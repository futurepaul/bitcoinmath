module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public import RhoFloor.Frontier.Track84Scan
public import RhoFloor.Frontier.Track84Garbage

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {m : ℕ} {M : Matrix (Fin m) (Fin m) B}

def DAG (M : Matrix (Fin m) (Fin m) B) :=
  ∀ s : Finset (Fin m), s.Nonempty → ∃ i ∈ s, ∀ j ∈ s, M i j = 0

def ZeroMinors (M : Matrix (Fin m) (Fin m) B) :=
  ∀ s : Finset (Fin m), s.Nonempty →
    (M.submatrix (Subtype.val : ↥s → Fin m) Subtype.val).det = 0

def masked (M : Matrix (Fin m) (Fin m) B) (z : PairBits (Fin m) m) : PairBits (Fin m) m :=
  Sum.elim (ctrl z) (fun i => dataBit z i + ctrl z i * ∑ j, M i j * dataBit z j)

private theorem cycle_rows (h : ¬ DAG M) :
    ∃ s : Finset (Fin m), s.Nonempty ∧
      (∀ j ∈ s, ∃ i ∈ s, M i j = 1 ∧ ∀ k ∈ s, k ≠ j → M i k = 0) ∧
      ∀ i ∈ s, ∃ j ∈ s, M i j = 1 ∧ ∀ k ∈ s, k ≠ j → M i k = 0 := by
  classical
  unfold DAG at h
  push Not at h
  let bad (s : Finset (Fin m)) := s.Nonempty ∧ ∀ i ∈ s, ∃ j ∈ s, M i j ≠ 0
  obtain ⟨s,hs,hm⟩ := exists_min_image (univ.filter bad) Finset.card (by
    obtain ⟨s,hs,hb⟩ := h
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs,hb⟩⟩)
  obtain ⟨hne,hb⟩ := (mem_filter.mp hs).2
  have col (j : Fin m) (hj : j ∈ s) :
      ∃ i ∈ s, M i j = 1 ∧ ∀ k ∈ s, k ≠ j → M i k = 0 := by
    have hh : ¬ bad (s.erase j) := fun hh =>
      (card_lt_card (erase_ssubset hj)).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, ∀ k ∈ s.erase j, M i k = 0 := by
      by_cases he : (s.erase j).Nonempty
      · by_contra! hc
        exact hh ⟨he,fun l hl => hc l (mem_erase.mp hl).2⟩
      exact ⟨j,hj,fun k hk => (he ⟨k,hk⟩).elim⟩
    obtain ⟨k,hk,hz⟩ := hb i hi
    have he : k = j := Classical.byContradiction fun e => hz (hi' _ (mem_erase.mpr ⟨e,hk⟩))
    subst k
    exact ⟨i,hi,(bit _).resolve_left hz,fun k hk e => hi' _ (mem_erase.mpr ⟨e,hk⟩)⟩
  refine ⟨s,hne,col,?_⟩
  choose g hg he hu using fun j : s => col _ j.property
  let f (i : s) : s := ⟨g i,hg i⟩
  have hin : Function.Injective f := by
    intro j k e
    have h : g j = g k := congrArg Subtype.val e
    by_contra ne
    have hh := hu j k.val k.property (fun eq => ne (Subtype.ext eq.symm))
    rw [h,he] at hh
    contradiction
  intro i hi
  obtain ⟨j,hj⟩ := hin.bijective_of_finite.surjective ⟨i,hi⟩
  have h : g j = i := congrArg Subtype.val hj
  rw [← h]
  exact ⟨_,j.property,he j,hu j⟩

theorem minors_iff : ZeroMinors M ↔ DAG M := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨s,hs,hc,_⟩ := cycle_rows hn
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (h s hs)
    apply hv
    ext j
    obtain ⟨i,hi,h1,h0⟩ := hc j.val j.property
    have e := congrFun he ⟨i,hi⟩
    change ∑ k : ↥s, M i k.val * v k = 0 at e
    rwa [Fintype.sum_eq_single j (fun k hk => by
      rw [h0 _ k.property (fun eq => hk (Subtype.ext eq)),zero_mul]),h1,one_mul] at e
  intro h s hs
  obtain ⟨i,hi,he⟩ := h s hs
  exact Matrix.det_eq_zero_of_row_eq_zero (⟨i,hi⟩ : ↥s) (fun j => he _ j.property)

theorem masked_injective : Function.Injective (masked M) ↔ DAG M := by
  constructor
  · intro hin
    by_contra hn
    obtain ⟨s,⟨l,hl⟩,_,hr⟩ := cycle_rows hn
    let a : Cube m := fun i => if i ∈ s then 1 else 0
    have he : masked M (Sum.elim a a) = masked M (Sum.elim a 0) := by
      ext (i|i)
      · rfl
      change a i + a i * (∑ j, M i j * a j) = (0 : B) + a i * ∑ j, M i j * 0
      by_cases hi : i ∈ s
      · obtain ⟨j,hj,h1,h0⟩ := hr i hi
        rw [Fintype.sum_eq_single j (fun k hk => by
          by_cases h : k ∈ s
          · rw [h0 k h hk,zero_mul]
          simp [a,h])]
        simp [a,hi,hj,h1]
      simp [a,hi]
    simpa [a,hl] using congrFun (hin he) (Sum.inr l)
  intro h u v he
  have hc : ctrl u = ctrl v := funext fun i => congrFun he (.inl i)
  have hd : dataBit u = dataBit v := by
    by_contra hn
    let s := univ.filter (fun i => dataBit u i ≠ dataBit v i)
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
    obtain ⟨i,hi,hh⟩ := h s ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
    have e : (∑ j, M i j * dataBit u j) = ∑ j, M i j * dataBit v j := by
      apply sum_congr rfl
      intro j hj
      by_cases h : dataBit u j = dataBit v j
      · rw [h]
      rw [hh _ (mem_filter.mpr ⟨hj,h⟩),zero_mul,zero_mul]
    have hi' := congrFun he (Sum.inr i)
    simp only [masked,Sum.elim_inr,e,hc,add_left_inj] at hi'
    exact (mem_filter.mp hi).2 hi'
  ext (i|i)
  · exact congrFun hc i
  exact congrFun hd i

theorem masked_inverse (h : DAG M) :
    ∃ G, Function.LeftInverse G (masked M) ∧ Computes G m := by
  let F := masked M
  let z := coords F
  let x : Fin m → Word (PairBits (Fin m) m) := coords dataBit
  have grow (s : Finset (Fin m)) (S : Space (PairBits (Fin m) m))
      (hz : aff z ≤ S) (hs : ∀ j ∉ s, x j ∈ S) :
      ∃ P, Program S s.card P ∧ ∀ j, x j ∈ P := by
    induction s using Finset.strongInductionOn generalizing S with
    | _ s ih =>
      by_cases he : s.Nonempty
      · obtain ⟨i,hi,h0⟩ := h s he
        have hr : ∑ j, M i j • x j ∈ S := by
          apply Submodule.sum_mem
          intro j _
          by_cases hj : j ∈ s
          · rw [h0 _ hj,zero_smul]; exact zero_mem _
          exact smul_mem _ _ (hs j hj)
        have p := Program.gate .start (hz (aff_mem z (.inl i))) hr
        have eq : x i = z (.inr i) + z (.inl i) * (∑ j, M i j • x j) := by
          ext y
          simp [z,x,F,coords,masked,add_assoc]
        have hx := add_mem (p.le (hz (aff_mem z (.inr i)))) (new_mem _ _)
        rw [← eq] at hx
        obtain ⟨Q,q,hh⟩ := ih (s.erase i) (erase_ssubset hi) _ (hz.trans p.le) (fun j hj => by
          by_cases hji : j = i
          · rwa [hji]
          exact p.le (hs j (fun e => hj (mem_erase.mpr ⟨hji,e⟩))))
        have r := chain p q le_rfl
        rw [card_erase_of_mem hi,show 0+1+(s.card-1) = s.card by have := card_pos.mpr he; omega] at r
        exact ⟨_,r,fun j => mem_sup_right (hh j)⟩
      rw [not_nonempty_iff_eq_empty.mp he] at hs ⊢
      exact ⟨_,.start,fun j => hs j (notMem_empty _)⟩
  obtain ⟨P,p,hx⟩ := grow univ _ le_rfl (by simp)
  rw [card_univ,Fintype.card_fin] at p
  let G := Function.invFun F
  have hg : Function.LeftInverse G F := Function.leftInverse_invFun (masked_injective.mpr h)
  have hb : Function.RightInverse G F := hg.rightInverse_of_surjective
    (masked_injective.mpr h).bijective_of_finite.surjective
  have hh : Cost (aff z) (vars _) m := by
    refine ⟨_,p,aff_le ((aff_one _).trans p.le) ?_⟩
    rintro (i|i)
    · exact p.le (aff_mem z (.inl i))
    exact hx i
  have e : Cost (aff (coords (F ∘ G))) (aff (coords G)) m :=
    cost_subst (w := coords id) hh G
  rw [hb.comp_eq_id] at e
  exact ⟨G,hg,e⟩

theorem dag_characterization (M : Matrix (Fin m) (Fin m) B) :
    Computes (masked M) m ∧ (Function.Bijective (masked M) ↔ ZeroMinors M) ∧
    (ZeroMinors M ↔ DAG M) ∧ (DAG M → ∃ G, Function.LeftInverse G (masked M) ∧ Computes G m) := by
  refine ⟨?_,?_,minors_iff,masked_inverse⟩
  · let v := coords (id : PairBits (Fin m) m → _)
    let x (i) := v (.inr i)
    have h (i) : ∑ j, M i j • x j ∈ aff v :=
      Submodule.sum_mem _ (fun j _ => smul_mem _ _ (aff_mem _ _))
    obtain ⟨P,p,hp⟩ := products (fun i => aff_mem v (.inl i)) h
    rw [Fintype.card_fin] at p
    refine ⟨_,p,aff_le ((aff_one _).trans p.le) ?_⟩
    rintro (i|i)
    · exact p.le (aff_mem v (.inl i))
    convert add_mem (p.le (aff_mem v (.inr i))) (hp i) using 1
    ext z; simp [coords,masked,x,v,ctrl,dataBit]
  rw [Fintype.bijective_iff_injective_and_card,masked_injective,minors_iff,and_iff_left rfl]

end RhoFloor.Track84
