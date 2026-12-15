module

public import RhoFloor.Frontier.Track84SL2

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {I J K : Type} {e : Side I J K} {a b c f g : SignalOn K}


def plain (e : Side I J K) := (vars I).comap (here e)

theorem plain_base (h : Regular e) : vars K ≤ plain e :=
  fun _ ha => (slice_aff h ha 0).1

variable [Fintype I] [Fintype J] [Fintype K] {P : Space (Word K)} {k : ℕ}

omit [Fintype I] [Fintype J] in
theorem one_low (h : Regular e) (p : Program (vars K) k P) (hne : P ≠ vars K) :
    dim (vars K)+1 ≤ dim (P ⊓ low e) := by
  classical
  obtain ⟨Q,hq,j,hj,hp,hd⟩ := p.flag 1
  have h₁ : dim (vars K) < dim P := finrank_lt_finrank_of_lt (lt_of_le_of_ne p.le (Ne.symm hne))
  have hl : Q ≤ low e := (hp.degree (aff_one _)).trans
    ((pow_up (aff_one _) (show j+1 ≤ 2 by omega)).trans (quadratic_low h))
  exact (show dim (vars K)+1 ≤ dim Q by omega).trans (finrank_mono (le_inf hq hl))

omit [Fintype I] [Fintype J] in
theorem add_low (h : Regular e) (p : Program (vars K) k P) (hne : P ≠ vars K)
    (hn : f ∉ P) (hf : f ∈ low e) : dim (vars K)+2 ≤ dim (plus P f ⊓ low e) := by
  classical
  have he := dim_new (S := P ⊓ low e) (a := f) (fun hh => hn hh.1)
  have hl : plus (P ⊓ low e) f ≤ plus P f ⊓ low e :=
    le_inf (plus_le (inf_le_left.trans le_sup_left) (new_mem P f)) (plus_le inf_le_right hf)
  exact ((Nat.add_le_add_right (one_low h p hne) 1).trans he.ge).trans (finrank_mono hl)

theorem two_low (h : Regular e) (p : Program (vars K) k P) (hp : P ≤ separated e)
    (hx : ¬ P ≤ plain e) (hy : ¬ P ≤ plain (reverseSide e)) :
    dim (vars K)+2 ≤ dim (P ⊓ low e) ∨
      ∃ a ∈ vars K, ∃ b ∈ vars K, P = plus (vars K) (a*b) := by
  induction p with
  | start => exact (hx (plain_base h)).elim
  | @gate j Q u v q hu hv ih =>
    have hq : Q ≤ separated e := le_sup_left.trans hp
    have hs := hp (new_mem Q (u*v))
    by_cases eq : Q = vars K
    · subst Q; exact Or.inr ⟨_,hu,_,hv,rfl⟩
    by_cases hin : u*v ∈ Q
    · rw [plus_absorb hin] at hx hy ⊢; exact ih hq hx hy
    left
    by_cases fx : Q ≤ plain e
    · apply add_low h q eq hin
      exact flipped (gate_low (e := reverseSide e) ⟨(hq hu).2,(hq hu).1⟩
        ⟨(hq hv).2,(hq hv).1⟩ ⟨hs.2,hs.1⟩ (fx hu) (fx hv) (fun hh => hx (plus_le fx hh)))
    by_cases fy : Q ≤ plain (reverseSide e)
    · exact add_low h q eq hin (gate_low (hq hu) (hq hv) hs (fy hu) (fy hv)
        (fun hh => hy (plus_le fy hh)))
    rcases ih hq fx fy with dimq|⟨a,ha,b,hb,rfl⟩
    · exact dimq.trans (finrank_mono (inf_le_inf_right _ le_sup_left))
    exact add_low h q eq hin (second_low h ha hb
      (fun hh => fx (plus_le (plain_base h) hh))
      (fun hh => fy (plus_le (plain_base (flip_regular h)) hh)) hu hv hs)

theorem separated_prefix (h : Regular e) (p : Program (vars K) k P)
    (hx : ¬ P ≤ (vars I ^ 2).comap (here e)) (hy : ¬ P ≤ (vars J ^ 2).comap (here (reverseSide e))) :
    dim (vars K)+2 ≤ dim (P ⊓ low e) ∨
    (dim (vars K)+1 ≤ dim (P ⊓ low e) ∧ ¬ P ≤ separated e) := by
  have hv {I : Type} : vars I ≤ vars I ^ 2 := by
    simpa using pow_up (aff_one (coords (id : Word I → _))) (show 1 ≤ 2 by decide)
  have fx : ¬ P ≤ plain e := fun hh => hx (hh.trans (comap_mono hv))
  have fy : ¬ P ≤ plain (reverseSide e) := fun hh => hy (hh.trans (comap_mono hv))
  by_cases hs : P ≤ separated e
  · rcases two_low h p hs fx fy with hh|⟨a,ha,b,hb,rfl⟩
    · exact Or.inl hh
    apply False.elim
    apply hx
    have hh : plus (vars K) (a*b) ≤ vars K ^ 2 := plus_le hv (by rw [sq]; exact mul_mem_mul ha hb)
    exact fun _ hf => (quadratic_low h (hh hf)).2.1
  exact Or.inr ⟨one_low h p (fun hh => fx (hh.le.trans (plain_base h))),hs⟩

end RhoFloor.Track84
