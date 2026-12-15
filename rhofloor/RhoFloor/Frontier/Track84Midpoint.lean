module

public import RhoFloor.Frontier.Track84Cost

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {I X : Type} {x y : Reg I X} {t : ℕ} {W : Space X}

theorem split_trace (p : Path x y t W) (k : ℕ) (hk : k ≤ t) :
    ∃ z, Reach x z k ∧ Reach z y (t-k) := by
  induction p generalizing k with
  | skip => exact ⟨_,(Reach.refl _).mono (Nat.zero_le _),(Reach.refl _).mono (Nat.zero_le _)⟩
  | step g h he =>
    have hh := (Path.step g h he).reach
    by_cases e : k = 0
    · subst k; exact ⟨_,Reach.refl _,hh⟩
    have lo : 1 ≤ k := by omega
    refine ⟨_,hh.mono ?_,(Reach.refl _).mono (Nat.zero_le _)⟩
    cases g <;> omega
  | @seq a b c i j P Q p q ih jh =>
    by_cases e : k ≤ i
    · obtain ⟨z,h,g⟩ := ih k e
      exact ⟨_,h,(g.seq q.reach).mono (by omega)⟩
    obtain ⟨z,h,g⟩ := jh (k-i) (by omega)
    exact ⟨_,(p.reach.seq h).mono (by omega),g.mono (by omega)⟩

theorem trace_degree (h : Reach x y t) : aff y ≤ aff x ^ (t+1) := by
  obtain ⟨_,hj,_,⟨p⟩⟩ := h
  obtain ⟨_,hl,hp⟩ := p.program
  exact p.right.trans ((hp.degree (aff_one _)).trans
    (pow_up (aff_one _) (Nat.succ_le_succ (hl.trans hj))))

theorem trace_separates (h : Reach x y t) {u v : X} (he : ∀ i, x i u = x i v) :
    ∀ i, y i u = y i v := by
  obtain ⟨_,hj,_,⟨p⟩⟩ := h
  clear hj
  induction p with
  | skip => exact he
  | @step x y i a k g h e =>
    intro j
    by_cases hj : j = i
    · subst j; rw [e,Pi.add_apply,Pi.add_apply,he]
      cases g <;> simp only [Pi.one_apply,Pi.mul_apply,he]
    rw [h _ hj,he]
  | seq _ _ ih jh => exact jh (ih he)

def hinge (c : Cube 4) : B := c 0 * c 1 * (c 2 * c 3)

def four : Equiv.Perm (Cube 5) :=
  let f (u : Cube 5) : Cube 5 := Fin.cons (u 0 + hinge (Fin.tail u)) (Fin.tail u)
  have h : Function.Involutive f := by
    intro u
    ext i
    cases i using Fin.cases <;> simp [f,add_assoc]; rfl
  ⟨f,f,h,h⟩

private theorem four_act (b : B) (u : Cube 4) :
    four (Fin.cons b u) = Fin.cons (b + hinge u) u := by
  change Fin.cons ((Fin.cons b u : Cube 5) 0 + hinge (Fin.tail (Fin.cons b u : Cube 5))) (Fin.tail (Fin.cons b u : Cube 5)) = _
  simp

private theorem only_one (u : Cube 4) (hu : u ≠ 1) : hinge u = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hz := (bit (u i)).resolve_right hi
  fin_cases i <;> simp_all [hinge]

private theorem parity {f : Word (Cube 5)} (hf : f ∈ inputs 5 ^ 3) :
    ∑ u : Cube 4, f (Fin.cons 0 u) = 0 := by
  let e : Cube 4 → Cube 5 := fun u => Fin.cons 0 u
  have he : ∀ i, coords id i ∘ e ∈ inputs 4 := by
    intro i
    cases i using Fin.cases with
    | zero => exact zero_mem _
    | succ i => exact aff_mem (coords id) i
  exact low_sum (restrict_power e (aff_one _) he hf) (by decide)

private theorem parity_flip {f : Word (Cube 5)} (hf : f ∈ inputs 5 ^ 3)
    (hg : f ∘ four ∈ inputs 5 ^ 3) : f (Fin.cons 0 1) = f (Fin.cons 1 1) := by
  have h : (∑ u : Cube 4, (f (Fin.cons 0 u) + (f ∘ four) (Fin.cons 0 u))) = 0 := by
    rw [sum_add_distrib,parity hf,parity hg,add_zero]
  rw [sum_eq_single_of_mem 1 (mem_univ _) (fun u _ hu => by
    simp [four_act,only_one u hu])] at h
  simp only [Function.comp_apply,four_act,hinge,Pi.one_apply,one_mul,zero_add] at h
  exact add_right_cancel (h.trans (twice _).symm)

theorem four_lower (C : CleanToffoliCircuit 5) (hc : C.computes four) :
    5 ≤ C.toffolis := by
  by_contra! h
  have p := C.trace
  rw [show C.result = _ from hc] at p
  obtain ⟨z,hx,hy⟩ := split_trace p (min 2 C.toffolis) (by omega)
  have ha := trace_degree (hx.mono (show min 2 C.toffolis ≤ 2 by omega))
  have hb := trace_degree (hy.rev.mono (show C.toffolis - min 2 C.toffolis ≤ 2 by omega))
  rw [clean_span] at ha hb
  have he (i) : z i (Fin.cons 0 1) = z i (Fin.cons 1 1) := by
    refine parity_flip (ha (aff_mem z i)) (restrict_power four (aff_one _) ?_ (hb (aff_mem z i)))
    intro j
    rw [show coords four j ∘ four = coords (id : Cube 5 → Cube 5) j by
      funext x; exact congrFun (four.left_inv x) j]
    exact aff_mem _ _
  exact zero_ne_one (α := B) (trace_separates hx.rev he (.inl 0))

theorem four_dirty : MC four = 3 := by
  classical
  let v := coords (id : Cube 5 → Cube 5)
  have hv (i) : v i ∈ inputs 5 := aff_mem v i
  apply le_antisymm
  · have p := Program.gate .start (hv 1) (hv 2)
    have q := p.gate (p.le (hv 3)) (p.le (hv 4))
    have r := q.gate (mem_sup_left (new_mem _ _)) (new_mem _ _)
    apply Nat.find_min' (cost_exists _)
    refine ⟨_,r,aff_le ((aff_one _).trans r.le) ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact add_mem (r.le (hv 0)) (new_mem _ _)
    | succ i => exact r.le (hv i.succ)
  obtain ⟨P,hp,ho⟩ := MC_spec four
  by_contra! h
  have hd := (hp.degree (aff_one _)).trans (pow_up (aff_one _) (show MC four + 1 ≤ 3 by omega))
  have he := parity_flip (hd (hp.le (hv 0))) (hd (ho (aff_mem _ 0)))
  exact zero_ne_one (α := B) he

theorem four_clean : Tclean four = 5 := by
  classical
  apply le_antisymm
  · let x : Reg (Wires 5 2) (Cube 5) := clean id
    have p := toggle (x := x) (i := .inr 0) (.ccx (.inl 1) (.inl 2) (by decide) (by decide) (by decide))
    have q := p.seq (toggle (i := .inr 1) (.ccx (.inl 3) (.inl 4) (by decide) (by decide) (by decide)))
    have r := q.seq (toggle (i := .inl 0) (.ccx (.inr 0) (.inr 1) (by decide) (by decide) (by decide)))
    have s := r.seq (toggle (i := .inr 1) (.ccx (.inl 3) (.inl 4) (by decide) (by decide) (by decide)))
    have z := s.seq (toggle (i := .inr 0) (.ccx (.inl 1) (.inl 2) (by decide) (by decide) (by decide)))
    have h : Reach x (clean four) 5 := by
      refine Eq.mp (congrArg (fun w => Reach x w 5) ?_) z
      funext i u
      simp only [Function.update_apply]
      rcases i with i|i <;> fin_cases i <;> norm_num [x,clean,coords] <;> rfl
    obtain ⟨C,hc,ht,_⟩ := from_clean h
    exact (Nat.find_min' (clean_exists _) ⟨C,hc,rfl⟩).trans ht
  obtain ⟨C,hc,ht⟩ := Tclean_spec four
  exact (four_lower C hc).trans ht.le

end RhoFloor.Track84
