module

public import RhoFloor.Frontier.Track87Inverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule

variable {n s : ℕ} {P : Space (Cube n)}

def onCell (P : Space (Cube n)) (w : Word (Cube n)) :=
  ∀ f ∈ P, ∃ a ∈ inputs n, ∀ x, w x = 1 → f x = a x

/-- Elimination principle for the depth-s binary tree. A branch mask is the product
of all its affine tests. Every wire is affine on every final cell. -/
theorem affine_tree (p : Program (inputs n) s P) (Q : ℕ → Word (Cube n) → Prop)
    (fork : ∀ j w a, a ∈ inputs n → Q (j+1) (w*a) → Q (j+1) (w*(1+a)) → Q j w)
    (leaf : ∀ w, onCell P w → Q s w) : Q 0 1 := by
  induction p with
  | start => exact leaf _ (fun f hf => ⟨f,hf,fun _ _ => rfl⟩)
  | @gate j P u v _ hu hv ih =>
    apply ih
    intro w hw
    obtain ⟨a,ha,e⟩ := hw u hu
    obtain ⟨b,hb,d⟩ := hw v hv
    have branch (z : Word (Cube n)) (c : B) (h : ∀ x, z x = 1 → w x = 1 ∧ a x = c) :
        Q (j+1) z := by
      apply leaf
      intro f hf
      rcases cases_plus hf with h₁|⟨g,hg,rfl⟩
      · obtain ⟨f',hf',he⟩ := hw f h₁
        exact ⟨f',hf',fun x hx => he _ (h x hx).1⟩
      obtain ⟨g',hg',he⟩ := hw g hg
      refine ⟨g'+c • b,add_mem hg' (smul_mem _ _ hb),fun x hx => ?_⟩
      obtain ⟨h₁,h₂⟩ := h x hx
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he x h₁,e x h₁,d x h₁,h₂]
    apply fork j w a ha
    · exact branch _ 1 (fun x => (show ∀ u v : B, u*v = 1 → u = 1 ∧ v = 1 by decide) (w x) (a x))
    exact branch _ 0 (fun x =>
      (show ∀ u v : B, u*(1+v) = 1 → u = 1 ∧ v = 0 by decide) (w x) (a x))

theorem cell_push (F : Equiv.Perm (Cube n)) (w g : Word (Cube n)) (hg : g ∈ inputs n)
    (hw : w ∈ inputs n ^ s) (h : onCell (aff (coords F)) w) :
    (w*g) ∘ F.symm ∈ inputs n ^ (s+1) := by
  rw [expansion ((w*g) ∘ F.symm)]
  apply sum_mem
  intro t _
  by_cases ht : t.card ≤ s+1
  · exact smul_mem _ _ (mon_mem _ ht)
  choose a ha e using fun j => h _ (aff_mem (coords F) j)
  let v (j : Fin n) := (1 : Word (Cube n))+a j
  have hv : aff v ≤ inputs n := aff_le (aff_one _) (fun j => add_mem (one_le.mp (aff_one _)) (ha j))
  have hd : s+1+tᶜ.card < Fintype.card (Fin n) := by
    have := t.card_le_univ; rw [card_compl]; omega
  have hm := low_moment (k := s+1) (a := w*g) (by rw [pow_succ]; exact mul_mem_mul hw hg)
    (pow_mono hv _ (mon_mem v (s := tᶜ) le_rfl)) hd
  have z : (∑ x, ((w*g) ∘ F.symm) x * ∏ j ∈ tᶜ, (1+x j)) = 0 := by
    rw [← Equiv.sum_comp F (fun x => ((w*g) ∘ F.symm) x * ∏ j ∈ tᶜ, (1+x j))]
    refine Eq.trans (Finset.sum_congr rfl ?_) hm
    intro x _
    rcases bit (w x) with hx|hx
    · simp [hx]
    have eq (j) : F x j = a j x := e j x hx
    simp [v,eq]
  rw [z,zero_smul]
  exact zero_mem _

theorem tree_push (F : Equiv.Perm (Cube n)) (p : Program (inputs n) s P)
    (h : aff (coords F) ≤ P) (g : Word (Cube n)) (hg : g ∈ inputs n) :
    g ∘ F.symm ∈ inputs n ^ (s+1) := by
  let Q (j : ℕ) (w : Word (Cube n)) := w ∈ inputs n ^ j → (w*g) ∘ F.symm ∈ inputs n ^ (s+1)
  have step (j w a) (ha : a ∈ inputs n) (hl : Q (j+1) (w*a)) (hr : Q (j+1) (w*(1+a))) :
      Q j w := by
    intro hw
    have left := hl (by rw [pow_succ]; exact mul_mem_mul hw ha)
    have right := hr (by rw [pow_succ]; exact mul_mem_mul hw (add_mem (one_le.mp (aff_one _)) ha))
    convert add_mem left right using 1
    funext x
    rw [mul_add,mul_one,add_mul]
    simp only [Pi.add_apply,Function.comp_apply]
    exact (show ∀ x y : B, x = y+(x+y) by decide) _ _
  have root := affine_tree p Q step (fun w hw hmem =>
    cell_push F w g hg hmem (fun f hf => hw f (h hf)))
  simpa using root (by rw [pow_zero]; exact one_le.mp le_rfl)

end RhoFloor.Track87
