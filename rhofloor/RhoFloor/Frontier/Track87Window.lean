module

public import RhoFloor.Frontier.Track87Phase
public import RhoFloor.Frontier.Track72Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Equiv
variable {j k n : ℕ}

private theorem scalar_cost {f : Word (Cube n)} (h : Cheap (inputs n) j f) :
    mc (scalar f) ≤ j := by
  obtain ⟨i,hi,P,p,hp⟩ := h
  exact le_trans (mc_le ⟨P,p,aff_le ((aff_one _).trans p.le) (fun _ => hp)⟩) hi

theorem indicator_mc (S : Finset (Cube n)) (hn : 2 ≤ n) (hs : 2 ≤ S.card) :
    mc (scalar (fun x => if x ∈ S then 1 else 0)) ≤ n+S.card-4 :=
  scalar_cost (indicator S hn hs)

theorem table_mc (f : Word (Cube n)) :
    mc (scalar f) ≤ 2*2^(n/2)+2^(n-n/2)-n-2 := by
  have aux (a b) (e : a+b = n) : mc (scalar f) ≤ 2*2^a+2^b-n-2 := by
    subst n; exact scalar_cost (split_table _)
  exact aux _ _ (by omega)

theorem universal_ceiling (hn : 2 ≤ n) (F : Perm (Cube n)) (h : Separated F j k) :
    j < min (n+2^(n-(min k (n-2)+1))-4) (2*2^(n/2)+2^(n-n/2)-n-2) := by
  refine phase_upper F (by omega) (fun f hx hy => h f hx ?_)
  obtain ⟨i,hi,P,p,hp⟩ := hy
  exact ⟨i,by omega,P,p,hp⟩

theorem all_widths (hn : 10 ≤ n) :
    (∃ F : Perm (Cube n), Separated F (2^(n/2)-(n+1)) 0 ∧ 2^(n/2)-1 ≤ Tclean F) ∧
    (∀ (G : Perm (Cube n)) (j k : ℕ), Separated G j k → j < 4*2^(n/2)) ∧
    2^(n/2) ≤ 2*(2^(n/2)-(n+1)) := by
  have h (m : ℕ) (hm : 5 ≤ m) : 4*m+4 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hl := h (n/2) (by omega)
  have hg : n+1+bits n 1 (2^(n/2)-(n+1))+n+1 ≤ 2^n := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show n/2*2 ≤ n by omega))
    rw [pow_mul]
    have he := Nat.sub_add_cancel (by omega : n+1 ≤ 2^(n/2))
    unfold bits
    nlinarith [congrArg (· ^ 2) he]
  obtain ⟨F,hF,ht⟩ := balanced_lower (by omega) hg
  refine ⟨⟨F,hF,by omega⟩,fun G j k hG => ?_,by omega⟩
  have := (lt_min_iff.mp (universal_ceiling (by omega) G hG)).2
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show n-n/2 ≤ n/2+1 by omega)
  rw [pow_succ] at hp
  omega

end RhoFloor.Track87
