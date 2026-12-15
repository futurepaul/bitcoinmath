module

public import RhoFloor.Frontier.Track80Projection

/-! Plane parity, local gluing, and the flag condition in a quadratic level set. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule Module

variable {n : ℕ} {f g : Signal n} {a b : Cube n}

def diff (f : Signal n) (a : Cube n) : Signal n := fun x => f (x+a) + f x
def stable (f : Signal n) (a : Cube n) := ∀ x y, diff f a x = diff f a y

theorem diff_add (f g : Signal n) (a : Cube n) : diff (f+g) a = diff f a + diff g a := by
  ext x; simp [diff,add_add_add_comm]

theorem stable_add (ha : stable f a) (hb : stable f b) : stable f (a+b) := by
  have e (x : Cube n) : diff f (a+b) x = diff f b (x+a) + diff f a x := by
    simp [diff,add_assoc,← add_assoc (f (x+a)) (f (x+a))]
  intro x y
  rw [e,e,ha x y,hb (x+a) (y+a)]

theorem affine_stable : f ∈ A n ↔ ∀ a, stable f a := by
  constructor
  · intro hf
    obtain ⟨L,c,e⟩ := affine_parts hf
    intro a x y
    have eq (z : Cube n) : diff f a z = L a := by
      rw [diff,e,e,map_add,add_right_comm (L z),add_comm _ (L a),add_assoc,twice,add_zero]
    exact (eq _).trans (eq _).symm
  intro h
  let L : Cube n →ₗ[B] B :=
    { toFun := fun x => f x + f 0
      map_add' := by
        intro x y
        have e := h y x 0
        simp only [diff,zero_add] at e
        rw [← e,← add_assoc,add_comm _ (f (x+y)),add_assoc,add_comm (f x) (f 0),
          add_assoc,twice,add_zero]
      map_smul' := by intro c x; rcases bit c with rfl|rfl <;> simp }
  have hL : (⇑L : Signal n) ∈ A n := mem_sup_right (linear_coord L)
  have eq : f = (⇑L : Signal n) + fun _ => f 0 := by
    ext x; simp [L,add_assoc]
  rw [eq]
  exact add_mem hL (const_mem _ unitA)

theorem quadratic_diff (hf : f ∈ Q n) (a : Cube n) : diff f a ∈ A n := by
  rw [Q,sq] at hf
  refine Submodule.mul_induction_on (C := fun p => diff p a ∈ A n) hf ?_ ?_
  · intro p hp q hq
    let u := diff p a 0
    let v := diff q a 0
    have eq : diff (p*q) a = (fun _ => u : Signal n)*q + (fun _ => v : Signal n)*p +
        (fun _ => u*v) := by
      ext x
      have ep : p (x+a) = u+p x := by
        rw [show u = diff p a x from affine_stable.mp hp a 0 x]; simp [diff,add_assoc]
      have eq : q (x+a) = v+q x := by
        rw [show v = diff q a x from affine_stable.mp hq a 0 x]; simp [diff,add_assoc]
      simp only [diff,Pi.mul_apply,Pi.add_apply,ep,eq,add_mul,mul_add]
      rw [add_assoc,add_assoc,add_assoc,twice,add_zero,mul_comm (p x),add_comm (u*v)]
      ring
    rw [eq]
    have cm (r : Signal n) (hr : r ∈ A n) (t : B) : (fun _ => t : Signal n)*r ∈ A n := by
      rcases bit t with rfl|rfl
      · exact (show (0 : Signal n)*r ∈ A n by simp)
      · exact (show (1 : Signal n)*r ∈ A n by simpa using hr)
    exact add_mem (add_mem (cm q hq u) (cm p hp v)) (const_mem _ unitA)
  intro p q hp hq
  rw [diff_add]; exact add_mem hp hq

theorem zero_link (hf : f ∈ Q n) (x a b c : Cube n) (t : B)
    (h0 : f x = t) (ha : f (x+a) = t) (hb : f (x+b) = t) (hc : f (x+c) = t)
    (hab : f (x+a+b) = t) (hac : f (x+a+c) = t) (hbc : f (x+b+c) = t) :
    f (x+a+b+c) = t := by
  have h := affine_stable.mp (quadratic_diff hf c) b (x+a) x
  simp only [diff,h0,ha,hb,hc,hab,hac,hbc,twice,add_zero] at h
  exact add_right_cancel (h.trans (twice t).symm)

/-- Flat affine planes are parallel edges with equal first differences.
Degenerate parallelograms impose only identities. -/
def sections (f : Signal n) : Bank n where
  carrier := {g | ∀ a x y, diff f a x = diff f a y → diff g a x = diff g a y}
  zero_mem' := by intro a x y _; simp [diff]
  add_mem' := by
    intro g q hg hq a x y e
    simp [diff_add,hg a x y e,hq a x y e]
  smul_mem' := by
    intro c g hg
    rcases bit c with rfl|rfl
    · intro a x y _; simp [diff]
    · rw [one_smul]; exact hg

private theorem dichotomy (h : g ∈ sections f) (a : Cube n) :
    stable g a ∨ stable (f+g) a := by
  by_cases hs : stable f a
  · exact .inl (fun x y => h a x y (hs x y))
  unfold stable at hs
  push Not at hs
  obtain ⟨x,y,e⟩ := hs
  have pair (z : Cube n) : diff f a z = diff f a x ∨ diff f a z = diff f a y := by
    have q : ∀ r s t : B, s ≠ t → r = s ∨ r = t := by decide
    exact q _ _ _ e
  by_cases he : diff g a x = diff g a y
  · have eq (z : Cube n) : diff g a z = diff g a y :=
      (pair z).elim (fun hz => (h a z x hz).trans he) (h a z y)
    exact .inl (fun u v => (eq u).trans (eq v).symm)
  have same : diff f a x + diff g a x = diff f a y + diff g a y := by
    have q : ∀ r s t u : B, r ≠ s → t ≠ u → r+t = s+u := by decide
    exact q _ _ _ _ e he
  have eq (z : Cube n) : diff (f+g) a z = diff (f+g) a y := by
    rw [diff_add,Pi.add_apply,Pi.add_apply]
    rcases pair z with hz|hz
    · rw [hz,h a z x hz,same]
    · rw [hz,h a z y hz]
  exact .inr (fun u v => (eq u).trans (eq v).symm)

theorem sections_eq (f : Signal n) : sections f = plus (A n) f := by
  refine le_antisymm (fun g hg => ?_) (plus_le (fun _ ha a x y _ =>
    affine_stable.mp ha a x y) (fun _ _ _ h => h))
  by_cases h : g ∈ A n
  · exact mem_sup_left h
  have hf : f+g ∈ A n := by
    rw [affine_stable] at h ⊢
    push Not at h
    obtain ⟨a,ha⟩ := h
    have h1 := (dichotomy hg a).resolve_left ha
    intro b
    by_contra hb
    have h2 := (dichotomy hg b).resolve_right hb
    rcases dichotomy hg (a+b) with h|h
    · exact ha (by simpa [add_assoc] using stable_add h h2)
    · exact hb (by simpa [← add_assoc] using stable_add h1 h)
  have e := add_mem (mem_sup_left hf) (new_mem (A n) f)
  simpa [plus,add_comm f g,add_assoc] using e

abbrev Glue (f : Signal n) := sections f ⧸ (A n).comap (sections f).subtype

theorem glue_dimension (f : Signal n) [Decidable (f ∈ A n)] :
    finrank B (Glue f) = if f ∈ A n then 0 else 1 := by
  have le : A n ≤ sections f := by rw [sections_eq]; exact le_sup_left
  have h : finrank B (Glue f) + dim (A n) = dim (sections f) :=
    (congrArg (_ + ·) (comapSubtypeEquivOfLe le).finrank_eq.symm).trans
      (finrank_quotient_add_finrank _)
  conv_rhs at h => rw [sections_eq]
  split
  · next hf =>
      rw [show plus (A n) f = A n from le_antisymm (plus_le le_rfl hf) le_sup_left] at h
      omega
  · next hf => rw [dim_new hf] at h; omega

theorem glue_nonaffine (hf : f ∉ A n) : finrank B (Glue f) = 1 := by
  classical
  rw [glue_dimension,ite_eq_right hf]

end RhoFloor.Track80
