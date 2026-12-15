module

public import RhoFloor.Frontier.Track83Tags

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

abbrev Triple := Bool × Bool × Bool
abbrev Quad := Bool × Bool × Bool × Bool

def gadget (x : Quad) : Triple :=
  ((x.2.1 && x.2.2.1) ^^ x.1, ((!x.2.1) && x.2.2.2) ^^ x.1,
    ((!x.2.1) && (!x.2.2.2)) ^^ x.1)

theorem gadget_uniform : ∀ t : Triple, (univ.filter (fun x => gadget x = t)).card = 2 := by
  decide +kernel

def triangle (x : Quad) : Triple :=
  ((x.2.1 && x.2.2.1) ^^ x.1, (x.2.2.1 && x.2.2.2) ^^ x.1,
    (x.2.2.2 && x.2.1) ^^ x.1)

def square (p a b c d : Bool) : Quad :=
  ((a && b) ^^ p, (b && c) ^^ p, (c && d) ^^ p, (d && a) ^^ p)

theorem triangle_surjective : Function.Surjective triangle := by
  unfold Function.Surjective; decide +kernel

theorem square_missing (y : Quad) :
    (¬∃ p a b c d, square p a b c d = y) ↔
      y = (true,false,true,false) ∨ y = (false,true,false,true) := by
  revert y; decide +kernel

theorem cancellation (p a b c d : ℚ) :
    -(p*(1+a+b)) + p*(1+b+c) - p*(1+c+d) + p*(1+d+a) = 0 := by ring

def fixing (a b y s t : Bool) := ((a ^^ s) && (b ^^ t)) ^^ y

theorem collapse_test (s t y : Bool) :
    (∀ a b c d : Bool, a ≤ c → b ≤ d → fixing a b y s t ≤ fixing c d y s t) ↔
    s = y ∧ t = y := by
  revert s t y; decide +kernel

theorem merge_test (y : Bool) :
    (∀ b, ∃ c, ((true && b) ^^ c) = y) ∧
    (∀ c, ∃ b, ((true && b) ^^ c) = y) ∧
    (∀ b c, ((false && b) ^^ c) = y → c = y) ∧
    (∀ a b c, ((a && b) ^^ c) = y → c ≠ y → a = true ∧ b = true) := by
  revert y; decide +kernel

/-- The only repeated pin is zero. The second tag has a repeated negative
input. It is disjoint from the positive first tag, even with five outputs. -/
def repetition (x : Cube (Fin 4)) (i : Fin 5) : Bool :=
  if i = 0 then x 0 ^^ (x 1 && x 2)
  else if i = 1 then x 0 ^^ ((!x 1) && (!x 1) && x 3)
  else if i = 2 then x 1 ^^ (x 2 && x 3)
  else if i = 3 then x 2 ^^ (x 1 && x 3)
  else x 3 ^^ (x 1 && x 2)

theorem repeated_pair_fails : bias repetition {0,1} = 0 := by
  have h : ∑ x, sign (repetition x 0) * sign (repetition x 1) = 0 := by
    have e : (∑ x, (repetition x 0 ^^ repetition x 1).toNat) = 8 := by decide +kernel
    have he (a b) : sign a * sign b = 1-2*((a ^^ b).toNat:ℚ) := by
      cases a <;> cases b <;> norm_num [sign]
    simp_rw [he]
    rw [sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,show (∑ x,
      (repetition x 0 ^^ repetition x 1).toNat) = 8 from e]
    norm_num [Cube]
  unfold bias
  simp only [prod_pair (by decide : (0:Fin 5) ≠ 1)]
  suffices hh : _ = (0 : ℚ) from (congrArg (fun r : ℚ => |r| / mass (Fin 4)) hh).trans (by simp)
  refine Eq.trans ?_ h
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

theorem repeated_mixture {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]
    (p : J → ι) (b : J → Bool) (l : J → List (ι × Bool)) (v : Cube ι)
    (hl : ∀ i, l i ≠ [])
    (hv : ∀ i, (wires (l i)).card = 2 → (∃ x, term (l i) x = true) → term (l i) v = true)
    (hn : Fintype.card ι < Fintype.card J) :
    ∃ S : Finset J, S.Nonempty ∧ 1/4 ≤
      bias (fun x i => x (p i) ^^ b i ^^ term (l i) x) S :=
  forest_tag _ v (fun i => normalize v _ _ _ (hl i) (hv i)) hn
