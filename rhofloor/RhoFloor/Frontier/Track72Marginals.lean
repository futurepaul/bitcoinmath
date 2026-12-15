module

public import RhoFloor.Frontier.Track72Flattening
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Sparse partial trace. For real coefficients conjugation is trivial. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Equiv Finset Matrix
open scoped Classical

variable {m : ℕ}

theorem support_tie (u : Tuple m) :
    coefficient 1 u ≠ 0 ↔ coefficient Perm.sign u ≠ 0 := by rw [coeff_support,coeff_support]

theorem flatten_tie (s : Finset (Fin m)) :
    (flatten 1 s).rank = m.choose s.card ∧
    (flatten Perm.sign s).rank = m.choose s.card :=
  ⟨flatten_rank ..,flatten_rank ..⟩

theorem one_cut (χ : Character m) (a : Fin m) : (flatten χ {a}).rank = m := by
  simp [flatten_rank]

theorem tight_support (χ : Character m) (u : Tuple m) (h : coefficient χ u ≠ 0) :
    ∑ i, (u i).val = ∑ i : Fin m, i.val :=
  Equiv.sum_comp (Equiv.ofBijective u ((coeff_support _ _).mp h)) Fin.val

def mass (χ : Character m) := ∑ p, weight χ p * weight χ p

theorem mass_eq (χ : Character m) : mass χ = (m.factorial : ℚ) := by
  simp [mass,weight_sq,Sym,Fintype.card_perm]

def partialTrace (χ : Character m) (a i j : Fin m) : ℚ :=
  ∑ p : Sym m, ∑ q : Sym m,
    if p a = i ∧ q a = j ∧ (∀ b, b ≠ a → p b = q b)
    then weight χ p * weight χ q else 0

def rho (χ : Character m) (a : Fin m) : Matrix (Fin m) (Fin m) ℚ :=
  of fun i j => partialTrace χ a i j / mass χ

theorem agree_away (p q : Sym m) (a : Fin m) (h : ∀ b, b ≠ a → p b = q b) : p = q := by
  have e : q.symm (p a) = a := by
    by_contra hn
    have hh := h _ hn
    rw [q.apply_symm_apply] at hh
    exact hn (p.injective hh)
  ext i : 1
  by_cases hi : i = a
  · subst i
    exact (q.symm_apply_eq.mp e)
  exact h i hi

def frequency (a i : Fin m) : ℚ := ∑ p : Sym m, if p a = i then (1 : ℚ) else 0

theorem trace_eq (χ : Character m) (a i j : Fin m) :
    partialTrace χ a i j = if i = j then frequency a i else 0 := by
  unfold partialTrace frequency
  conv_rhs => arg 3; rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Sym m))) (M := ℚ)]
  rw [← Finset.sum_ite_irrel]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_eq_single p (fun q hq => ite_eq_right (fun h => hq (agree_away _ _ _ h.2.2).symm))]
  rw [weight_sq]
  split_ifs <;> grind

theorem frequency_eq (a i j : Fin m) : frequency a i = frequency a j := by
  unfold frequency
  apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j : Sym m))
  intro p
  have eq : Equiv.swap i j (p a) = j ↔ p a = i := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := p a) (b := i),Equiv.swap_apply_left]
  change (if p a = i then (1 : ℚ) else 0) = if Equiv.swap i j (p a) = j then 1 else 0
  simp only [eq]

theorem flat_mass (a i : Fin m) : m * frequency a i = (m.factorial : ℚ) := by
  calc
    _ = ∑ j : Fin m, frequency a i := by simp
    _ = ∑ j : Fin m, frequency a j := sum_congr rfl (fun j _ => frequency_eq a i j)
    _ = _ := by
      unfold frequency
      rw [sum_comm]
      simp [Sym,Fintype.card_perm]

theorem maximally_mixed (χ : Character m) (a : Fin m) :
    rho χ a = (1/(m : ℚ)) • (1 : Matrix (Fin m) (Fin m) ℚ) := by
  ext i j
  rw [rho,of_apply,trace_eq,mass_eq,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · rw [mul_one,div_eq_div_iff (by positivity) (by exact_mod_cast (show m ≠ 0 by omega)),
      mul_comm,one_mul,flat_mass]
  simp

theorem marginal_tie (a : Fin m) : rho 1 a = rho Perm.sign a := by
  rw [maximally_mixed,maximally_mixed]

theorem spectral_blindness {Y : Type}
    (measure : (Tuple m → Prop) → (Finset (Fin m) → ℕ) →
      (Fin m → Matrix (Fin m) (Fin m) ℚ) → Y) :
    measure (fun u => coefficient 1 u ≠ 0) (fun s => (flatten 1 s).rank) (rho 1) =
    measure (fun u => coefficient Perm.sign u ≠ 0)
      (fun s => (flatten Perm.sign s).rank) (rho Perm.sign) := by
  congr 1
  · exact funext fun u => propext (support_tie u)
  · exact funext fun s => (flatten_tie s).1.trans (flatten_tie s).2.symm
  exact funext marginal_tie

end RhoFloor.Track72
