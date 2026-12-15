module

public import RhoFloor.Frontier.Track87Covers
public import RhoFloor.Frontier.Track87Transmission

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical
variable {V E I M Y J : Type} {G : Pairs V E} {D : Pairs V I} {T : ℕ}
variable [Fintype I] [Fintype E] [Fintype V] {P : Protocol G D M Y T}
variable {B : ℝ} (H : Information P B)

theorem weights :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = paid H Set.univ T - Fintype.card I * B ∧
      ∀ S, entropy H S + (∑ v, if v ∈ S then w v else 0) ≤ paid H S T := by
  obtain ⟨w,hw,h⟩ := deficit H T le_rfl
  have bound (S) : entropy H S + (∑ v, if v ∈ S then w v else 0) ≤ paid H S T :=
    (add_le_add (info_mono H (Set.empty_subset _) (Set.Subset.refl _)) le_rfl).trans (h S)
  refine ⟨w,fun v => ?_,hw,bound⟩
  let S : Set V := {v}ᶜ
  have allEdges (e : E) : G.l e ∈ S ∨ G.r e ∈ S := by
    simp only [S,Set.mem_compl_iff,Set.mem_singleton_iff]
    by_contra! hn
    exact G.ne e (hn.1.trans hn.2.symm)
  have eq : paid H S T = paid H Set.univ T := by simp [paid,allEdges]
  have pk : packets P S T = packets P Set.univ T := by
    ext u
    have both : P.src u ∈ S ∨ P.dst u ∈ S := by
      rcases P.physical u with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
      · exact allEdges _
      exact (allEdges _).symm
    simp [packets,both]
  have same : entropy H S = entropy H Set.univ := by rw [entropy,entropy,pk]
  have total (U : Set V) (e : U = S) : (∑ i, if i ∈ U then w i else 0) + w v = ∑ i, w i := by
    rw [← sum_filter,show univ.filter (· ∈ U) = univ.erase v by ext; simp [e,S]]
    exact sum_erase_add _ _ (mem_univ _)
  have hh := bound S
  rw [eq,same,total_entropy] at hh
  linarith only [total S rfl,hw,hh]

variable [Fintype J]

private theorem covered_sum {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (C : J → X → Prop) [∀ j, DecidablePred (C j)] (hc : ∀ x, ∃ j, C j x) :
    (∑ x, w x) ≤ ∑ j, ∑ x, if C j x then w x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  obtain ⟨j,hj⟩ := hc x
  apply le_trans _ (single_le_sum (fun _ _ => by split <;> simp [hw]) (mem_univ j))
  rw [ite_eq_left hj]

theorem vertex_capacity (C : J → Set V) (hc : ∀ v, ∃ j, v ∈ C j) :
    (∑ j, entropy H (C j)) - entropy H Set.univ ≤ load G C - Fintype.card E := by
  obtain ⟨w,hw,he,h⟩ := weights H
  have sum := sum_le_sum (s := univ) (fun j _ => h (C j))
  rw [sum_add_distrib] at sum
  have cost := covered_sum w hw (fun j v => v ∈ C j) hc
  have spare := covered_sum (fun e => 1-charge H e T) (fun e => sub_nonneg.mpr (H.capacity e))
    (fun j e => G.l e ∈ C j ∨ G.r e ∈ C j)
    (fun e => (hc (G.l e)).imp (fun _ h => .inl h))
  have eq (S : Set V) :
      (∑ e, if G.l e ∈ S ∨ G.r e ∈ S then 1-charge H e T else 0) = touch G S - paid H S T := by
    rw [touch,paid,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by split <;> simp
  have hh : (∑ e, (1-charge H e T)) ≤ ∑ j, (touch G (C j) - paid H (C j) T) :=
    spare.trans_eq (sum_congr rfl (fun j _ => eq (C j)))
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  simp only [paid,Set.mem_univ,or_self,ite_true] at he
  rw [total_entropy,load]
  linarith!

include H in
theorem vertex_rate (C : J → Set V) (hc : ∀ v, ∃ j, v ∈ C j) (hd : 0 < excess G D C) :
    B ≤ ratio G D C := by
  rw [ratio,le_div_iff₀ hd,mul_comm,excess,sub_mul]
  have h := sum_le_sum (s := univ) (fun j _ => forced_entropy H (C j))
  rw [← sum_mul] at h
  exact (sub_le_sub h (total_entropy H).le).trans (vertex_capacity H C hc)

end RhoFloor.Track87
