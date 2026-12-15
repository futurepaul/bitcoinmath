module

public import RhoFloor.Frontier.Track84Breaker
public import RhoFloor.Frontier.Track84Garbage

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {m n k t : ℕ} {X I C : Type} [Fintype X] [Nonempty X] [Fintype I]

omit [Nonempty X] [Fintype I] in
theorem extend_dim {J : Type} [Fintype J] {S : Space X} (h : 1 ≤ S) (v : J → Word X) :
    dim (S ⊔ aff v) ≤ dim S + Fintype.card J := by
  rw [aff,← sup_assoc,sup_eq_left.mpr h]
  have e : dim (S ⊔ lin v) + dim (S ⊓ lin v) = dim S + dim (lin v) :=
    finrank_sup_add_finrank_inf_eq ..
  have := lin_dim v
  omega

variable [NeZero m]

private theorem sweep (P : Space X) (hw : dim P + m ≤ Fintype.card I + 1) (ho : 1 ≤ P)
    (x c : Fin m → Word X) (hc : ∀ i, c i ∈ P) (hx : x 0 ∈ P) :
    Move I (P ⊔ aff x) (P ⊔ aff (fun i => x i + c i * x (i+1))) m := by
  let w (j : ℕ) (i : Fin m) := if i.val < j then x i + c i * x (i+1) else x i
  have size (j) : dim (P ⊔ aff (w j)) ≤ Fintype.card I+1 :=
    (extend_dim ho _).trans (by rwa [Fintype.card_fin])
  suffices h : ∀ j ≤ m, Move I (P ⊔ aff x) (P ⊔ aff (w j)) j by
    rw [show (fun i => x i + c i * x (i+1)) = w m from funext fun i =>
      (ite_eq_left i.isLt).symm]
    exact h m le_rfl
  intro j hj
  induction j with
  | zero => exact Move.same (by simp [w]) _
  | succ j ih =>
    let i : Fin m := ⟨j,hj⟩
    let R := P ⊔ bank (w j) (univ.erase i)
    have hr : 1 ≤ R := ho.trans le_sup_left
    have he : P ⊔ aff (w j) = plus R (x i) := by
      rw [← bank_univ,bank_erase _ (mem_univ i),plus,← sup_assoc]
      have hi : w j i = x i := ite_eq_right (lt_irrefl j)
      rw [hi]; rfl
    have hf : P ⊔ aff (w (j+1)) = plus R (x i + c i * x (i+1)) := by
      have eq : bank (w (j+1)) (univ.erase i) = bank (w j) (univ.erase i) := by
        apply bank_agree
        intro l hl
        have hn : l.val ≠ j := fun h => (mem_erase.mp hl).1 (Fin.ext h)
        simp only [w,show l.val < j+1 ↔ l.val < j by omega]
      rw [← bank_univ,bank_erase _ (mem_univ i),eq,plus,← sup_assoc]
      rw [show w (j+1) i = x i + c i * x (i+1) from ite_eq_left (Nat.lt_succ_self j)]
      rfl
    have hnext : x (i+1) ∈ R := by
      by_cases e : i+1 = 0
      · rw [e]; exact mem_sup_left hx
      have hl : (i+1).val = j+1 := by
        have h := Fin.val_sub_one_of_ne_zero e
        rw [add_sub_cancel_right] at h
        have hn : (i+1).val ≠ 0 := fun hh => e (Fin.ext hh)
        exact ((Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)).symm.trans
          (congrArg (· + 1) h.symm))
      rw [← show w j (i+1) = x (i+1) from ite_eq_right (by omega)]
      exact mem_sup_right (bank_mem _ (mem_erase.mpr ⟨fun h => by
        rw [h] at hl; exact Nat.ne_of_lt (Nat.lt_succ_self j) hl,mem_univ _⟩))
    apply (ih (by omega)).seq _ (ho.trans le_sup_left) (size j)
    rw [he,hf]
    exact simulate_product hr (mem_sup_left (hc i)) hnext (he ▸ size j) (hf ▸ size (j+1))

omit [Fintype X] [Nonempty X] [Fintype I] [NeZero m] in
theorem split_bank (z : X → PairBits C m) :
    aff (coords z) = aff (coords (ctrl ∘ z)) ⊔ aff (coords (dataBit ∘ z)) := by
  refine le_antisymm (aff_le ((aff_one _).trans le_sup_left) ?_)
    (sup_le (aff_le (aff_one _) (fun i => aff_mem (coords z) (.inl i)))
      (aff_le (aff_one _) (fun i => aff_mem (coords z) (.inr i))))
  rintro (i|i)
  · exact mem_sup_left (aff_mem _ i)
  exact mem_sup_right (aff_mem _ i)

theorem saved_move [Fintype C] (hw : Fintype.card C + k + 1 + m ≤ Fintype.card I) (z : X → PairBits C m)
    {μ : Word C → Cube m} (h : Computes μ k) :
    Move I (aff (coords z))
      (aff (coords (cycleMap μ ∘ z)) ⊔ aff (fun _ : Fin 1 => coords (dataBit ∘ z) 0))
      (m+2*k) := by
  let u := ctrl ∘ z
  let x := coords (dataBit ∘ z)
  let c := coords (μ ∘ u)
  let y (i : Fin m) := x i + c i * x (i+1)
  let A := aff (fun _ : Fin 1 => x 0)
  have he : Cost (aff (coords u)) (aff c) k := cost_subst (v := coords id) h u
  obtain ⟨P,p,hp⟩ := he
  have ho := (aff_one _).trans p.le
  have dp : dim P ≤ 1 + Fintype.card C + k := by
    have ht := extend_dim (le_refl (1 : Space X)) (coords u)
    rw [sup_eq_right.mpr (aff_one _),dim_one] at ht
    exact p.cost.trans (Nat.add_le_add_right ht _)
  have da : dim (A ⊔ P) + m ≤ Fintype.card I+1 := by
    have ha := extend_dim ho (fun _ : Fin 1 => x 0)
    rw [Fintype.card_fin,sup_comm] at ha
    unfold A; omega
  have dx : dim (aff x ⊔ P) ≤ Fintype.card I+1 := by
    rw [sup_comm]
    apply (extend_dim ho _).trans; rw [Fintype.card_fin]; omega
  have dy : dim (aff y ⊔ A ⊔ P) ≤ Fintype.card I+1 := by
    rw [sup_assoc,sup_comm]
    apply (extend_dim (ho.trans le_sup_right) _).trans
    rwa [Fintype.card_fin]
  have h1 := (p.enlarge (aff x)).grow (I := I) ((aff_one _).trans le_sup_left) dx
  have h2 := (p.enlarge (aff y ⊔ A)).grow (I := I)
    ((aff_one _).trans (le_trans le_sup_left le_sup_left)) dy
  have hs : A ≤ aff x := aff_le (aff_one _) (fun _ => aff_mem _ _)
  have mid := sweep (A ⊔ P) da ((aff_one _).trans le_sup_left) x c
    (fun i => mem_sup_right (hp (aff_mem _ i))) (mem_sup_left (aff_mem (fun _ : Fin 1 => x 0) 0))
  rw [sup_right_comm,sup_eq_right.mpr hs,sup_right_comm (a := A),sup_comm A] at mid
  have mv := (h1.seq mid ((aff_one _).trans le_sup_left) dx).seq h2.rev
    ((aff_one _).trans (le_trans le_sup_left le_sup_left)) dy
  rw [split_bank,split_bank (cycleMap μ ∘ z),sup_comm (aff (coords (ctrl ∘ z))),
    sup_comm (aff (coords (ctrl ∘ (cycleMap μ ∘ z)))),sup_right_comm,
    show m+2*k = k+m+k by omega]
  exact mv

def shuffle (e : Fin n ≃ I) : Cube n ≃ Word I :=
  ⟨fun x i => x (e.symm i),fun y j => y (e j),
    fun x => by ext; simp,fun y => by ext; simp⟩

omit [Fintype X] [Nonempty X] [Fintype I] in
theorem shuffle_span (e : Fin n ≃ I) (z : X → Cube n) :
    aff (coords (shuffle e ∘ z)) = aff (coords z) := by
  refine le_antisymm (aff_le (aff_one _) (fun i => aff_mem _ (e.symm i)))
    (aff_le (aff_one _) (fun i => ?_))
  rw [show coords z i = coords (shuffle e ∘ z) (e i) by funext x; simp [coords,shuffle]]
  exact aff_mem _ _

omit [Fintype I] in
theorem shuffle_cost (e : Fin n ≃ I) (F : Equiv.Perm (Word I)) (k : ℕ)
    (h : Computes (((shuffle e).trans F).trans (shuffle e).symm) k) : Computes F k := by
  have he := cost_subst (v := coords id) h (shuffle e).symm
  have eq (z : Word I → Word I) :
      aff (coords ((shuffle e).symm ∘ z)) = aff (coords z) := by
    have g := shuffle_span e ((shuffle e).symm ∘ z)
    simpa [Function.comp_def] using g.symm
  change Cost (aff (coords ((shuffle e).symm ∘ id)))
    (aff (coords (fun x => (shuffle e).symm (F (shuffle e ((shuffle e).symm x)))))) k at he
  simp only [Equiv.apply_symm_apply,eq id] at he
  rw [show (fun x => (shuffle e).symm (F x)) = (shuffle e).symm ∘ F from rfl] at he
  rw [eq] at he
  exact he

theorem one_bit_cliff (h : 2 ≤ t) (h' : t < m) {a : Fin m} (ha : a ∈ marks h h')
    (e : Fin (2*m-1) ≃ (Controls a ⊕ Fin m)) :
    let F := ((shuffle e).trans (brokenPerm ha)).trans (shuffle e).symm
    Dirty F (fun x _ => dataBit (shuffle e x) 0 : Cube (2*m-1) → Cube 1) (m+2*(t-2)) ∧
    2*m-2*t-gap m t ≤ MC F.symm ∧ MC F.symm ≤ Tclean F ∧
    Reach (withAux id 0 (t-2))
      (withAux F (fun x _ => dataBit (shuffle e x) 0 : Cube (2*m-1) → Cube 1) (t-2))
      (m+2*(t-2)) := by
  let F := ((shuffle e).trans (brokenPerm ha)).trans (shuffle e).symm
  let r := t-2
  have hc := breaker_cost ha
  rw [marks_size] at hc
  have mv := saved_move (I := Fin (2*m-1) ⊕ Fin 1 ⊕ Fin r) (by simp [r,Controls,Fintype.card_subtype_compl]; omega) (shuffle e) hc
  have hh : cycleMap (breaker (marks h h') a) ∘ shuffle e = shuffle e ∘ F := by
    funext x
    exact ((shuffle e).apply_symm_apply (brokenPerm ha (shuffle e x))).symm
  rw [hh,shuffle_span,← Function.comp_id (⇑(shuffle e)),shuffle_span] at mv
  let G : Cube (2*m-1) → Cube 1 := fun x _ => dataBit (shuffle e x) 0
  have reach : Reach (withAux id 0 r) (withAux F G r) (m+2*(t-2)) :=
    mv _ _ (aux_start ..) (aux_span ..)
  exact ⟨⟨r,reach⟩,(broken_bounds h h' ha).2.2.2.2 _
    (shuffle_cost e (brokenPerm ha).symm _ (MC_spec F.symm)),
    (le_max_right _ _).trans (bennett F).1,reach⟩

end RhoFloor.Track84
