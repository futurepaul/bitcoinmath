module

public import RhoFloor.Frontier.Track84Synthesis

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {n m s : ℕ}

theorem balanced_split (n : ℕ) :
    ∃ j ≤ n, (2^(n-j)+(n+1)*2^j)^2 ≤ 16*(n+1)*2^n := by
  let P (j : ℕ) := (n+1)*2^j ≤ 2^(n-j)
  let j := Nat.findGreatest P n
  have hj : j ≤ n := Nat.findGreatest_le n
  have hp : (n+1)*2^j ≤ 2^(n-j) := Nat.findGreatest_spec (P := P) (Nat.zero_le n)
    (by simpa [P] using Nat.lt_two_pow_self (n := n))
  have hq : 2^(n-j) ≤ 4*((n+1)*2^j) := by
    rcases Nat.eq_or_lt_of_le hj with eq|hlt
    · rw [eq,Nat.sub_self,pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : ¬ P (j+1) := Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self j) hlt
    unfold P at h
    rw [pow_succ,← Nat.mul_assoc] at h
    rw [show n-j = n-(j+1)+1 by omega,pow_succ]
    omega
  have he : 2^(n-j)*((n+1)*2^j) = (n+1)*2^n := by
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj]
  refine ⟨j,hj,?_⟩
  rw [sq]
  calc
    _ ≤ (2*2^(n-j))*(8*((n+1)*2^j)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 16*(2^(n-j)*((n+1)*2^j)) := by ring
    _ = _ := by rw [he]; ring

theorem bounded_section {F : Cube n → Cube m} (h : Computes F s) :
    ∃ G k, SectionOf F G ∧ Computes G k ∧ k^2 ≤ 16*(3*s+1)*2^(3*s) := by
  obtain ⟨G,hg,hc⟩ := section_synthesis h
  obtain ⟨j,hj,hk⟩ := balanced_split (3*s)
  exact ⟨G,_,hg,hc j hj,hk⟩

theorem bounded_cleanup (F : Equiv.Perm (Cube n)) (h : Computes F s) :
    (MC F.symm)^2 ≤ 16*(3*s+1)*2^(3*s) ∧ Tclean F ≤ 2*(s+MC F.symm) := by
  classical
  obtain ⟨G,k,hg,hk,hu⟩ := bounded_section h
  have he : G = ⇑F.symm := funext fun y => by
    obtain ⟨x,rfl⟩ := F.surjective y
    exact (F.injective (hg x)).trans (F.symm_apply_apply x).symm
  rw [he] at hk
  have hF : MC F ≤ s := Nat.find_min' (cost_exists _) h
  exact ⟨(Nat.pow_le_pow_left (show MC F.symm ≤ k from Nat.find_min' (cost_exists _) hk)
    2).trans hu,(bennett F).2.trans (by omega)⟩

end RhoFloor.Track84
