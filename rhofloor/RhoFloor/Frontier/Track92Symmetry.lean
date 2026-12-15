module
public import RhoFloor.Frontier.Track92History

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype
variable {P : Board} {B M : ℝ} {h : Table P}

def Compatible (v : ℕ → ℕ) (x y : ℕ × ℕ) : Prop :=
  (v x.1 = y.1 ∧ v x.2 = y.2) ∨ (v x.1 = y.2 ∧ v x.2 = y.1)

structure Symmetry (P : Board) where
  v : ℕ → ℕ
  e : Equiv.Perm P.Wire
  d : Equiv.Perm P.Item
  wire : ∀ i, Compatible v (P.edges.get i) (P.edges.get (e i))
  demand : ∀ i, Compatible v (P.pairs.get i) (P.pairs.get (d i))

def relabel (σ : Symmetry P) (s : Set (Site P)) :=
  (Equiv.sumCongr σ.e σ.d) ⁻¹' s

private theorem compat_near (v : ℕ → ℕ) (x y) (h : Compatible v x y) (s : ℕ → Bool) :
    near s y = near (s ∘ v) x := by
  unfold near
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,Bool.or_comm]

theorem transport (H : History P B M h) (σ : Symmetry P) :
    History P B M (h ∘ relabel σ) := by
  have zn (s) : relabel σ (zone P s) = zone P (s ∘ σ.v) := by
    ext j
    cases j with
    | inl e => exact iff_of_eq (congrArg (· = true) (compat_near _ _ _ (σ.wire e) s))
    | inr i => exact iff_of_eq (congrArg (· = true) (compat_near _ _ _ (σ.demand i) s))
  have edge {α : Type} (g : ℕ → α) (e) :
      g (P.edges.get (σ.e e)).1 ≠ g (P.edges.get (σ.e e)).2 ↔
      (g ∘ σ.v) (P.edges.get e).1 ≠ (g ∘ σ.v) (P.edges.get e).2 := by
    simp only [Function.comp_apply]
    rcases σ.wire e with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    exact ne_comm
  refine ⟨⟨H.zero,fun {_ _} sub => H.mono (Set.preimage_mono sub),
    fun a b => H.sub (relabel σ a) (relabel σ b)⟩,H.total,?_,?_,?_,?_⟩
  · intro p _
    have eq : relabel σ (msgs P p) = msgs P (fun i => p (σ.d i)) := by
      ext j; cases j <;> rfl
    rw [Function.comp_apply,eq,H.independent]
    rw [Fintype.card_congr (Equiv.subtypeEquiv σ.d (fun _ => Iff.rfl) :
      {i // p (σ.d i)} ≃ {i // p i})]
  · intro e
    have eq : relabel σ {Sum.inl e} = {Sum.inl (σ.e.symm e)} := by
      ext j; cases j <;> simp [relabel]
      exact (σ.e.eq_symm_apply).symm
    rw [Function.comp_apply,eq]
    exact H.capacity _
  · intro s
    have eq : relabel σ (border P s) = border P (s ∘ σ.v) := by
      ext j; cases j with
      | inl i => exact edge s i
      | inr => rfl
    simp only [Function.comp_apply,zn,eq]
    exact H.binary (s ∘ σ.v)
  · intro n g
    have eq : price P (h ∘ relabel σ) g = price P h (g ∘ σ.v) := by
      unfold price
      rw [← Equiv.sum_comp σ.e]
      apply Finset.sum_congr rfl
      intro e _
      have one : relabel σ {Sum.inl (σ.e e)} = {Sum.inl e} := by
        ext j; cases j <;> simp [relabel]
      rw [Function.comp_apply,one]; exact if_congr (edge g e) rfl rfl
    rw [eq]
    simp only [block,Function.comp_apply,zn]
    exact H.partition (g ∘ σ.v)

def Invariant (P : Board) (h : Table P) : Prop := ∀ σ : Symmetry P, ∀ a, h (relabel σ a) = h a

/-- Sum all distinct relabelled tables that obey the same laws. Precomposition
by each board symmetry permutes this finite nonempty family. -/
theorem symmetrize (H : History P B M h) :
    ∃ (c : ℝ) (q : Table P), 0 < c ∧ History P (c*B) (c*M) q ∧ Invariant P q := by
  classical
  let s := {f : Table P | History P B M f ∧ ∃ w : Set (Site P) → Set (Site P), f = h ∘ w}
  have fin : s.Finite := (Set.finite_range (fun w : Set (Site P) → Set (Site P) =>
    h ∘ w)).subset fun _ hf => by obtain ⟨w,hw⟩ := hf.2; exact ⟨w,hw.symm⟩
  let _ := fin.fintype
  let _ : Nonempty s := ⟨⟨h,H,id,rfl⟩⟩
  let q : Table P := fun a => ∑ f : s, f.val a
  have law (f : s) : History P B M f.val := f.property.1
  refine ⟨card s,q,by exact_mod_cast card_pos,?_,?_⟩
  · refine ⟨⟨by simp [q,fun f => (law f).zero],
        fun {_ _} sub => Finset.sum_le_sum fun f _ => (law f).mono sub,?_⟩,?_,?_,?_,?_,?_⟩
    · intro a b; unfold q; rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun f _ => (law f).sub _ _
    · simp [q,fun f => (law f).total]; ring
    · intro p _; simp [q,fun f => (law f).independent p]; ring
    · intro e
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun f _ => (law f).capacity e)
    · intro t; unfold q; rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun f _ => (law f).binary _
    intro n g
    have pr : price P q g = ∑ f : s, price P f.val g := by
      unfold price q
      rw [Finset.sum_comm (s := (Finset.univ : Finset s))]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp
    rw [pr]
    unfold q
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun f _ => (law f).partition g
  intro σ a
  let T : s → s := fun f => ⟨f.val ∘ relabel σ, transport (law f) σ, by
    obtain ⟨w,hw⟩ := f.property.2
    exact ⟨w ∘ relabel σ, by rw [hw]; rfl⟩⟩
  have inj : Function.Injective T := by
    intro f g eq
    apply Subtype.ext
    funext b
    let w := Equiv.sumCongr σ.e σ.d
    have e := congrFun (congrArg Subtype.val eq) (w '' b)
    change f.val (w ⁻¹' (w '' b)) = g.val (w ⁻¹' (w '' b)) at e
    rwa [Set.preimage_image_eq _ w.injective] at e
  exact Equiv.sum_comp (Equiv.ofBijective T (Finite.injective_iff_bijective.mp inj))
    (fun f => f.val a)

end RhoFloor.Track92
