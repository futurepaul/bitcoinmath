module

public import RhoFloor.Frontier.Track84Cliff
public import RhoFloor.Frontier.Track84MDS

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {I : Type} {n m t k b s N : ℕ}

theorem relabel_cost (e : Fin n ≃ I) {F : Equiv.Perm (Word I)} (h : Computes F k) :
    MC (((shuffle e).trans F).trans (shuffle e).symm) ≤ k := by
  classical
  apply Nat.find_min' (cost_exists _)
  have he := cost_subst (v := coords id) h (shuffle e)
  change Cost (aff (coords (shuffle e))) (aff (coords (F ∘ shuffle e))) k at he
  rw [← Function.comp_id (⇑(shuffle e)),shuffle_span] at he
  let G := ((shuffle e).trans F).trans (shuffle e).symm
  have hh := shuffle_span e G
  have hF : shuffle e ∘ G = F ∘ shuffle e := by
    ext z i; exact congrFun ((shuffle e).apply_symm_apply (F (shuffle e z))) i
  rw [hF] at hh
  change Cost (vars (Fin n)) (aff (coords G)) k
  rw [← hh]; exact he

theorem cliff_family (ht : 2 ≤ t) (hm : t < m) :
    ∃ (F : Equiv.Perm (Cube (2*m-1))) (G : Cube (2*m-1) → Cube 1),
      m ≤ MC F ∧ MC F ≤ m+t-2 ∧ 2*m-2*t-gap m t ≤ MC F.symm ∧
      MC F.symm ≤ 2*m+t-4 ∧ MC F.symm ≤ Tclean F ∧ Dirty F G (m+2*(t-2)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (marks ht hm).card by rw [marks_size]; omega)
  obtain ⟨hc,hf,hl,hg,_⟩ := broken_bounds ht hm ha
  let e := (Fintype.equivFinOfCardEq hc).symm
  let F := ((shuffle e).trans (brokenPerm ha)).trans (shuffle e).symm
  obtain ⟨hd,hi,hj,_⟩ := one_bit_cliff ht hm ha e
  exact ⟨F,_,hl _ (shuffle_cost e (brokenPerm ha) _ (MC_spec F)),
    relabel_cost e (F := brokenPerm ha) hf,hi,relabel_cost e (F := (brokenPerm ha).symm) hg,hj,hd⟩

theorem cliff64 :
    ∃ (F : Equiv.Perm (Cube 127)) (G : Cube 127 → Cube 1),
      MC F ≤ 68 ∧ 105 ≤ MC F.symm ∧ 3*MC F < 2*MC F.symm ∧
      105 ≤ Tclean F ∧ Dirty F G 72 := by
  obtain ⟨F,G,_,h1,h2,_,h3,h4⟩ := cliff_family (m := 64) (t := 6) (by decide) (by decide)
  change 105 ≤ MC F.symm at h2
  exact ⟨F,G,h1,h2,by omega,h2.trans h3,h4⟩

theorem cliff_limit (hn : 1 ≤ N) (ht : 4*N ≤ t) (he : m = 2*t*t) :
    ∃ (F : Equiv.Perm (Cube (2*m-1))) (G : Cube (2*m-1) → Cube 1),
      m ≤ MC F ∧ (2*N-1)*MC F ≤ N*MC F.symm ∧ N*MC F.symm ≤ (2*N+1)*MC F ∧
      Dirty F G (m+2*(t-2)) ∧ (2*N-1)*(m+2*(t-2)) ≤ N*Tclean F := by
  have ht' : 2 ≤ t := by omega
  have hm : t < m := by rw [he]; nlinarith
  obtain ⟨F,G,lo,hi,hl,hu,hc,hd⟩ := cliff_family ht' hm
  have hg : gap m t ≤ 2*t := by
    rw [gap]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]; omega
  have hb : N*(8*t) ≤ m := by rw [he]; nlinarith
  have h1 : 2*(m+2*(t-2)) ≤ MC F.symm + 8*t := by omega
  have h2 : MC F.symm ≤ 2*MC F + 8*t := by omega
  have hl' := Nat.mul_le_mul_left N h1
  have hu' := Nat.mul_le_mul_left N h2
  have hj : N*MC F.symm ≤ N*Tclean F := Nat.mul_le_mul_left N hc
  rw [Nat.mul_add N (MC F.symm) (8*t),← Nat.mul_assoc N 2,Nat.mul_comm N 2] at hl'
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm N 2] at hu'
  have h4 : MC F ≤ m+2*(t-2) := by omega
  have h5 := Nat.mul_le_mul_left (2*N-1) h4
  simp only [Nat.sub_mul,one_mul] at h5
  refine ⟨F,G,lo,?_,?_,hd,?_⟩
  · rw [Nat.sub_mul,one_mul]; omega
  · rw [Nat.add_mul,one_mul]; omega
  rw [Nat.sub_mul,one_mul]; omega

theorem uniform_batch_limit (_hn : 1 ≤ N) (hs : 3 ≤ s) (ht : 2*N ≤ s)
    (hb : 1 ≤ b) (a : Fin s) :
    Exact (copies b (parityMap a)) (b*s) ∧
      ∀ G, SectionOf (copies b (parityMap a)) G → ∀ k, Computes G k → (2*N-1)*(b*s) ≤ N*k := by
  obtain ⟨h,_,hl⟩ := parity_many_exact a hs hb
  refine ⟨h,fun G hg k hk => le_trans ?_ (Nat.mul_le_mul_left N (hl G hg k hk))⟩
  rw [mul_left_comm _ b,mul_left_comm N b]
  apply Nat.mul_le_mul_left
  rw [Nat.sub_mul,one_mul,Nat.mul_sub,← Nat.mul_assoc,mul_comm N 2]
  omega

end RhoFloor.Track84
