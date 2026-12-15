module

public import RhoFloor.Frontier.Track80Projection

/-! Whole-cube plane parity, restriction, and the flag condition in a quadratic level set. -/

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

/-- Whole-cube signals respecting parity on every flat affine plane of `f`.
Degenerate parallelograms impose only identities. Values outside the union of
the nondegenerate flat planes are retained. -/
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

/-- Whole-cube flat-plane-compatible parity quotient by global affine signals.
Restriction to the union of the flat planes can kill a nonzero class. -/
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

def pointMass (x₀ : Cube n) : Signal n := fun x => if x = x₀ then 1 else 0

/-- A genuine plane has odd point-mass parity exactly when it contains the point. -/
theorem pointMass_flat_iff (x₀ x a b : Cube n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    diff (pointMass x₀) a x = diff (pointMass x₀) a (x+b) ↔
      x₀ ∉ ({x, x+a, x+b, x+a+b} : Set (Cube n)) := by
  have hsum : a+b ≠ 0 := fun h => hab (add_right_cancel (h.trans (double b).symm))
  have h01 : x+a ≠ x := by simpa using ha
  have h02 : x+b ≠ x := by simpa using hb
  have h03 : x+a+b ≠ x := by simpa [add_assoc] using hsum
  have h12 : x+a ≠ x+b := fun h => hab (add_left_cancel h)
  have h13 : x+a+b ≠ x+a := by simpa using hb
  have h23 : x+a+b ≠ x+b := by simpa [add_right_comm x a b] using ha
  simp only [diff, pointMass, add_right_comm x b a, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h10 : (1 : B) ≠ 0 := one_ne_zero
  grind

theorem pointMass_nonaffine (hn : 2 ≤ n) (x₀ : Cube n) : pointMass x₀ ∉ A n := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let u : Cube n := Pi.single i 1
  let v : Cube n := Pi.single j 1
  have hu : u ≠ 0 := fun h => by simpa [u] using congrFun h i
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h j
  have huv : u ≠ v := fun h => by
    have hij : i ≠ j := by simp [i,j]
    simpa [u,v,Pi.single_apply,hij,hij.symm] using congrFun h i
  intro h
  exact (pointMass_flat_iff x₀ x₀ u v hu hv huv).mp
    (affine_stable.mp h u x₀ (x₀+v)) (by simp)

theorem pointMass_glue (hn : 2 ≤ n) (x₀ : Cube n) : finrank B (Glue (pointMass x₀)) = 1 :=
  glue_nonaffine (pointMass_nonaffine hn x₀)

/-- The union can be a proper subset of the cube, or even empty. -/
def flatCover (f : Signal n) : Set (Cube n) :=
  {z | ∃ x a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ diff f a x = diff f a (x+b) ∧
    z ∈ ({x, x+a, x+b, x+a+b} : Set (Cube n))}

theorem pointMass_vanishes (x₀ : Cube n) : Set.EqOn (pointMass x₀) 0 (flatCover (pointMass x₀)) := by
  rintro z ⟨x,a,b,ha,hb,hab,he,hz⟩
  have h : z ≠ x₀ := fun e => (pointMass_flat_iff x₀ x a b ha hb hab).mp he (e ▸ hz)
  simp [pointMass,h]

/-- After restriction, a single global affine signal represents each compatible section. -/
theorem pointMass_restriction (x₀ : Cube n) (hg : g ∈ sections (pointMass x₀)) :
    ∃ l ∈ A n, Set.EqOn g l (flatCover (pointMass x₀)) := by
  rw [sections_eq] at hg
  rcases cases_plus hg with hl | ⟨l,hl,rfl⟩
  · exact ⟨g,hl,fun _ _ => rfl⟩
  refine ⟨l,hl,fun z hz => ?_⟩
  rw [Pi.add_apply,pointMass_vanishes x₀ hz,Pi.zero_apply,add_zero]

theorem pointMass_three :
    finrank B (Glue (pointMass (0 : Cube 3))) = 1 ∧
      (flatCover (pointMass (0 : Cube 3))).Nonempty ∧
      Set.EqOn (pointMass (0 : Cube 3)) 0 (flatCover (pointMass (0 : Cube 3))) := by
  refine ⟨pointMass_glue (by decide) _, ?_, pointMass_vanishes _⟩
  refine ⟨![0,0,1], ![0,0,1], ![1,0,0], ![0,1,0], ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

end RhoFloor.Track80
