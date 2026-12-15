module

public import RhoFloor.Frontier.Track73Duality

@[expose] public section
namespace RhoFloor.Track73.Atlas
noncomputable section

abbrev Four := Cube (Fin 4)

def encode (x : Four) := (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat

def table (t : ℕ) (x : Four) := t.testBit (encode x)

def slots (c : ℕ) : Option (Fin 4) × Option (Fin 4) :=
  if c == character 1 then (none,some 0)
  else if c == character 2 then (none,some 1)
  else if c == character 4 then (none,some 2)
  else if c == character 8 then (none,some 3)
  else if c == character 3 then (some 0,some 1)
  else if c == character 5 then (some 0,some 2)
  else if c == character 9 then (some 0,some 3)
  else if c == character 6 then (some 1,some 2)
  else if c == character 10 then (some 1,some 3)
  else if c == character 12 then (some 2,some 3)
  else (none,none)

def bit (x : Four) (j : Option (Fin 4)) := j.elim false x

theorem signed_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem column (x : Four) {c : ℕ} (h : c ∈ quadratic) :
    sign (table c x) = liftSign x (slots c).1 * liftSign x (slots c).2 := by
  have e : quadratic.all (fun a => decide (∀ y : Four,
      table a y = (bit y (slots a).1 ^^ bit y (slots a).2))) = true := by decide +kernel
  have e' (i) : sign (bit x i) = liftSign x i := by cases i <;> rfl
  have he := of_decide_eq_true (List.all_eq_true.mp e c h)
  rw [he x,signed_xor,e',e']

theorem threshold_to_ptf {t L : ℕ} (h : Threshold t quadratic L) : PTF L (table t) := by
  obtain ⟨p,hp,hc,hm⟩ := h
  let term (z : ℕ × ℚ) := (z.2,slots z.1)
  refine ⟨p.map term,by simpa only [cost,List.map_map,Function.comp_def,term] using hc,?_⟩
  intro x
  have hx : ∀ y : Four, encode y ∈ points := by decide +kernel
  apply (hm _ (hx x)).trans_eq
  simp only [margin,value,List.map_map,Function.comp_def,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have he := column x (hp z hz)
  unfold table at *
  rw [Nat.testBit_xor,signed_xor,he]
  unfold term
  ring

theorem certified_ptf (r : Row) (hr : r ∈ rows) (hq : r.quad = true) :
    PTF (if bent r.rep then 9 else 19) (table r.rep) := by
  have good : rows.all (fun a => !a.quad || (a.rep != 0x6996)) = true := by decide +kernel
  have he : r.rep ≠ 0x6996 := by simpa [hq] using List.all_eq_true.mp good r hr
  have ht := List.all_eq_true.mp checks.1 r hr
  simp only [valid,Bool.and_eq_true] at ht
  have hc : primal r = true := by simpa [he] using ht.1.1.1.2
  have hh : r.hard = false := by simp [Row.hard,Row.covered,hq]
  apply threshold_to_ptf
  simpa [hq,hh] using primal_sound hc

theorem parity_obstruction (L : ℕ) : ¬Threshold 0x6996 cubic L :=
  dual_sound (mu := List.replicate 16 1) (by decide +kernel)
