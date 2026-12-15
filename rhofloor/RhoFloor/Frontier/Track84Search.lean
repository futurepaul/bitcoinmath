module

public import RhoFloor.Frontier.Track84Pivot

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {n : ℕ} {X : Type} {S : Space X}


def recover (y : Word (Cube n)) : Word (Spec n) :=
  Sum.elim (fun i => match i with
    | none => y 0
    | some j => y (Pi.single j 1) + y 0 + pivotA n j y * pivotB n j y)
    (Sum.elim (fun i => pivotA n i y) (fun i => pivotB n i y))

private theorem plucker (u v : Cube n) (i k a b : Fin n) (h : wedge u v i k = 1) :
    wedge (wedge u v i) (wedge u v k) a b = wedge u v a b := by
  exact (show ∀ p q r s t u v w : B, p*s+r*q = 1 →
    (p*u+t*q)*(r*w+v*s)+(p*w+v*q)*(r*u+t*s) = t*w+v*u by decide)
    (u i) (v i) (u k) (v k) (u a) (v a) (u b) (v b) h

theorem pivot_identity (z : Word (Spec n)) (a b : Fin n) :
    polarEntry a b (universal (recover (universal z))) = polarEntry a b (universal z) := by
  rw [polar_expand]
  change wedge (fun i => pivotA n i (universal z)) (fun i => pivotB n i (universal z)) a b = _
  by_cases h : ∃ i j, polarEntry i j (universal z) = 1
  · obtain ⟨i,k,hik,hi,hk⟩ := pivot_live h
    simp only [hi,hk,polar_expand] at hik ⊢
    exact plucker _ _ _ _ _ _ hik
  simp [wedge,(pivot_dead h).1,(pivot_dead h).2]

theorem polar_shift (z : Word (Spec n)) (x : Cube n) (i : Fin n) :
    universal z (x+Pi.single i 1) = universal z x + universal z (Pi.single i 1) +
      universal z 0 + ∑ j, x j*polarEntry i j (universal z) := by
  have eq : ∀ a b c d e : B, a*(b*c+d*e)=b*(a*c)+(a*d)*e := by decide
  simp only [polar_expand,wedge,eq,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simp only [universal,inner_add,inner_point,inner_origin,zero_mul,add_zero]
  unfold innerBits
  exact (show ∀ a b c d e f g : B, a+(b+c)+(d+e)*(f+g) =
    a+b+d*f+(a+c+e*g)+a+(e*f+d*g) by decide) _ _ _ _ _ _ _

theorem recovery_correct (n : ℕ) : SectionOf (universal (n := n)) recover := by
  intro z
  let y := universal z
  have h0 : universal (recover y) 0 = y 0 := by simp [universal,recover]
  have h1 (i) : universal (recover y) (Pi.single i 1) = y (Pi.single i 1) := by
    simp only [universal,inner_point,recover,Sum.elim_inl,Sum.elim_inr]
    exact (show ∀ a b c : B, a+(b+a+c)+c=b by decide) _ _ _
  suffices h : ∀ s : Finset (Fin n),
      universal (recover y) (∑ i ∈ s, Pi.single i 1) = y (∑ i ∈ s, Pi.single i 1) by
    ext x
    have he : ∑ i ∈ univ.filter (fun i => x i = 1), (Pi.single i 1 : Cube n) = x := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
      rcases bit (x i) with h|h <;> simp [h]
    rw [← he]
    exact h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm,polar_shift,h1,h0,ih]
    simp only [y,pivot_identity]
    rw [polar_shift z]

theorem pivot_program (hn : 2 ≤ n) :
    ∃ P, Program (vars (Cube n)) (n*(n-2)+(n-1+n*(n-1))+(n-1+n*(n-1))) P ∧
      ∀ i, pivotA n i ∈ P ∧ pivotB n i ∈ P := by
  have hq (i j : Fin n) : polarEntry i j ∈ vars (Cube n) :=
    add_mem (add_mem (aff_mem _ _) (aff_mem _ _)) (add_mem (aff_mem _ _) (aff_mem _ _))
  have hr (i : Fin n) (_ : i ∈ univ) :
      ∃ P, Program (vars (Cube n)) (n-2) P ∧ ∀ _ : Unit, rowFlag i ∈ P := by
    obtain ⟨P,p,h⟩ := product_cost (aff_one (coords (id : Word (Cube n) → _))) (univ.erase i)
      (fun j => 1+polarEntry i j) (fun j _ => add_mem (one_le.mp (aff_one _)) (hq i j))
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.sub_sub] at p
    exact ⟨_,p,fun _ => h⟩
  obtain ⟨P,p,hp⟩ := repeated univ hr
  rw [card_univ,Fintype.card_fin] at p
  obtain ⟨Q,q,hq'⟩ := select_cost hn ((aff_one _).trans p.le) polarEntry rowFlag
    (fun i j => p.le (hq i j)) polar_diagonal (fun i => hp i (mem_univ _) ()) (by
      intro x h i j
      exact (bit _).resolve_right (fun e => h i ((flag_zero _ _).mpr ⟨j,e⟩)))
  have ho := (aff_one _).trans (p.le.trans q.le)
  obtain ⟨R,r,hr⟩ := select_cost hn ho polarEntry (fun i => 1+pivotA n i)
    (fun i j => q.le (p.le (hq i j))) polar_diagonal
    (fun i => add_mem (one_le.mp ho) (hq' i)) (by
      intro x h
      apply (pivot_dead _).1
      intro he
      obtain ⟨i,k,hik,hi,_⟩ := pivot_live he
      apply h k
      rw [Pi.add_apply,Pi.one_apply,hi,hik,twice])
  exact ⟨_,chain (chain p q le_rfl) r le_sup_right,fun i =>
    ⟨mem_sup_left (mem_sup_right (hq' i)),mem_sup_right (hr i)⟩⟩

theorem universal_search (hn : 2 ≤ n) :
    Exact (universal (n := n)) ((n+1).choose 2) ∧ SectionOf (universal (n := n)) recover ∧
      Computes (recover (n := n)) (3*n^2+n-6) := by
  obtain ⟨P,p,hp⟩ := pivot_program hn
  obtain ⟨Q,q,hq⟩ := products (fun i => (hp i).1) (fun i => (hp i).2)
  rw [Fintype.card_fin] at q
  have r := chain p q le_rfl
  have he : n*(n-2)+(n-1+n*(n-1))+(n-1+n*(n-1))+n ≤ 3*n^2+n-6 := by
    have ha : n*(n-2)+n*2 = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hn]
    have hb : n*(n-1)+n = n*n := by
      simpa using (show n*(n-1)+n*1=n*n by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)])
    rw [sq]; omega
  refine ⟨universal_exact hn,recovery_correct _,_,pad r he,aff_le ((aff_one _).trans r.le) ?_⟩
  rintro (o|i|i)
  · cases o with
    | none => exact r.le (aff_mem _ 0)
    | some i => exact add_mem (r.le (add_mem (aff_mem _ _) (aff_mem _ _))) (mem_sup_right (hq i))
  · exact mem_sup_left (hp i).1
  exact mem_sup_left (hp i).2

end RhoFloor.Track84
