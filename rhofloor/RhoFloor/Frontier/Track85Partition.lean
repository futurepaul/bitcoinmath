module

public import RhoFloor.Frontier.Track85Masks

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Board
open Track76 Module Fintype LinearMap

variable {P : Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : (P.ports B M).LinearND A F)

theorem total (m : ℕ)
    (ok : (∀ e : P.Wire, P.hasE m e) ∧ (∀ i : P.Item, P.hasD m i)) :
    score C m = finrank F (Trace C) := by
  have h : quiet C m = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    apply Subtype.ext
    funext j
    exact Sum.casesOn j (fun e => hx.1 e (ok.1 e.1)) (fun i => hx.2 i (ok.2 i.1))
  unfold score
  rw [h,finrank_bot,Nat.sub_zero]

variable {k : ℕ} (g : ℕ → Fin k)

def between (P : Board) (g : ℕ → Fin k) (e : P.Wire) :=
  g (P.edges.get e).1 != g (P.edges.get e).2

theorem boundary_card :
    card (Boundary (P.ports B M) g) = card {e : P.Wire // P.between g e} * M := by
  let f : Boundary (P.ports B M) g ≃ {e : P.Wire // P.between g e} × Fin M :=
    { toFun := fun x => (⟨x.val.1,bne_iff_ne.mpr x.property⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),bne_iff_ne.mp x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_congr f,card_prod,card_fin]

def fits (P : Board) (g : ℕ → Fin k) (j : Fin k) (a z : ℕ) : Prop :=
  (∀ e : P.Wire, P.hasE a e → P.hasE z e ∧ (g (P.edges.get e).1 = j ∨ g (P.edges.get e).2 = j)) ∧
  (∀ i : P.Item, P.hasD a i = false)

instance (P : Board) (g : ℕ → Fin k) (j : Fin k) (a z : ℕ) :
    Decidable (P.fits g j a z) := by unfold fits; infer_instance

def keep (P : Board) (M z : ℕ) (e : P.Wire × Fin M) : Prop := P.hasE z e.1

theorem local_bound (j : Fin k) (a z : ℕ) (ok : P.fits g j a z) :
    score C a ≤ finrank F (LocalView C g (P.keep M z) j) := by
  let f := view C (touch (P.ports B M) g (P.keep M z) j)
  have hk : LinearMap.ker f ≤ quiet C a := by
    intro x hx
    have zero (e) (he : touch (P.ports B M) g (P.keep M z) j e) : x.val (.inl e) = 0 :=
      (view_at C x he).symm.trans (congrFun (LinearMap.mem_ker.mp hx) e)
    refine ⟨fun e h => zero e (ok.1 _ h), ?_⟩
    intro i h
    simp [ok.2] at h
  have h := f.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hk
  unfold score
  change _ ≤ finrank F f.range
  omega

theorem partition (a : Fin k → ℕ) (z cost : ℕ)
    (ok : (∀ j, P.fits g j (a j) z) ∧ card {e : P.Wire // P.between g e} = cost ∧
      (∀ e : P.Wire, P.between g e → P.hasE z e)) :
    (∑ j, score C (a j)) ≤ score C z + cost * M := by
  classical
  have hv := selected_vgrn C g (P.keep M z) (fun e h => ok.2.2 e.1 (bne_iff_ne.mpr h))
  rw [boundary_card, ok.2.1] at hv
  have hk : quiet C z ≤ LinearMap.ker (pack C g (P.keep M z)) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext j
    apply Subtype.ext
    funext e
    change view C (touch (P.ports B M) g (P.keep M z) j) x e = 0
    by_cases h : touch (P.ports B M) g (P.keep M z) j e
    · rw [view_at _ _ h,hx.1 e h.1]
    simp [view,h]
  have h := (pack C g (P.keep M z)).finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hk
  refine (Finset.sum_le_sum fun j _ => local_bound C g j (a j) z (ok.1 j)).trans (hv.trans ?_)
  unfold score
  omega

end RhoFloor.Track85.Board
