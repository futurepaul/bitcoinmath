module
public import RhoFloor.Frontier.Track65Communication

@[expose] public section
namespace RhoFloor.Track65
open Track59 Finset
noncomputable section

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

theorem grid_comm {L d : ℕ} (i : Fin (d+1)) (k : Fin (L+1)) :
    ((2*min k.val (L-k.val)*L^d:ℕ):ℝ) ≤ comm (fun x i => x (reverseGrid i)) (slice (L := L) (i,k)) := by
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
  have e : Fintype.card I = min k.val (L-k.val)*L^d := by simp [I,Grid]
  rw [mul_assoc,← e,Nat.cast_mul,Nat.cast_ofNat]
  exact reversal_comm _ _ u inj hl hr hrev

lemma disjoint_load {V I : Type} [DecidableEq V] [Fintype I] (S : I → Finset V)
    (G : Graph V) (h : ∀ e ∈ G, ∃ i, ∀ j, j ≠ i → (e.1 ∈ S j ↔ e.2 ∈ S j)) :
    maxEdgeCongestion (unitCuts S) G ≤ 1 := by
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
  exact hm

theorem grid_nonlinear_lb {R : Type} {L d c t : ℕ} {gs : List (Operation (Grid L d) R)}
    (h : LocalCircuit (dGridGraph L d) gs c t) (init : Grid L d → Bit → R)
    (out : Grid L d → R → Bit)
    (he : ∀ x : Data (Grid L d), ∀ i, x (reverseGrid i) = out i (simulate gs (fun j => init j (x j)) i)) :
    2*d*L^(d-1)*(L^2/4) ≤ c + 2*t := by
  cases d with
  | zero => simp
  | succ d =>
    let C := unitCuts (slice (L := L) (d := d+1))
    have hm : maxEdgeCongestion C (dGridGraph L (d+1)) ≤ 1 := by
      apply disjoint_load
      intro e he
      obtain ⟨i,hi,t⟩ := (mem_filter.mp he).2
      refine ⟨(i,(e.2 i).castSucc),?_⟩
      rintro ⟨j,k⟩ hne
      simp only [slice,mem_filter,mem_univ,true_and]
      by_cases hj : j = i
      · subst j
        have hn : k.val ≠ (e.2 i).val := fun f => hne (Prod.ext rfl (Fin.ext f))
        omega
      · rw [t j hj]
    have hu := (graphLocal_cnotToffoli_cutComm_lb C _ (fun x i => x (reverseGrid i))
      h init out he).trans (mul_le_mul_of_nonneg_right hm (by positivity))
    change (∑ j, (1:ℝ)*comm (fun x i => x (reverseGrid i)) (slice (L := L) (d := d+1) j))
      ≤ 1 * _ at hu
    simp only [one_mul,Fintype.sum_prod_type] at hu
    have hb := (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun k _ => grid_comm (L := L) (d := d) i k).trans hu
    have hs : ∑ k : Fin (L+1), min k.val (L-k.val) = L^2/4 := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k => min k (L-k)) (L+1)).trans (triangle_sum L)
    simp only [← Nat.cast_sum,← Finset.sum_mul,← Finset.mul_sum,hs,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at hb
    have hh : (d+1)*2*(L^2/4)*L^d ≤ c+2*t := by exact_mod_cast hb
    rw [Nat.add_sub_cancel]
    exact le_trans (le_of_eq (by ring)) hh
end
end RhoFloor.Track65
