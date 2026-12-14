module

public import RhoFloor.Frontier.Track70Product

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable {W : Type} [AddCommGroup W] [Module Bit W] [Fintype V] [Fintype W]

def overlap (f : BoolFn (V × W)) (x y : V) :=
  avg fun z => phase (f (x,z) + f (y,z))

def rho (f : BoolFn (V × W)) (x y : V) := overlap f x y / Fintype.card V

def purity (f : BoolFn (V × W)) := ∑ x, ∑ y, rho f x y * rho f y x

open Classical in
def twisted (f : BoolFn (V × W)) (a u v : V × W) :=
  if v = u+a then phase (f u + f v) else 0

/-- Normalized trace over the bath. The omitted identity tensor factor
has normalized Hilbert–Schmidt norm one. -/
def conditional (T : V × W → V × W → ℚ) (x y : V) :=
  avg fun z => T (x,z) (y,z)

def hs (T : V → V → ℚ) := avg fun x => ∑ y, T x y ^ 2

def popa (f : BoolFn (V × W)) := avg fun a => hs (conditional (twisted f a))

omit [Module Bit V] [Module Bit W] [AddCommGroup V] [AddCommGroup W] in
theorem purity_avg (f : BoolFn (V × W)) :
    purity f = avg fun x => avg fun y => overlap f x y ^ 2 := by
  have he (x y : V) : rho f x y * rho f y x = (overlap f x y ^ 2 / Fintype.card V) /
      Fintype.card V := by
    have ht : overlap f y x = overlap f x y := by
      simp only [overlap,add_comm (f (y,_))]
    rw [rho,rho,ht,← sq,div_pow,sq (Fintype.card V : ℚ),div_div]
  simp only [purity,he,avg,← sum_div]

open Classical in
omit [Module Bit V] [Module Bit W] in
theorem hs_conditional (f : BoolFn (V × W)) (a : V) (t : W) :
    hs (conditional (twisted f (a,t))) =
      if t = 0 then avg (fun x => overlap f x (x+a) ^ 2) else 0 := by
  classical
  have he (x y : V) : conditional (twisted f (a,t)) x y =
      if t = 0 ∧ y = x+a then overlap f x y else 0 := by
    unfold conditional twisted
    by_cases ht : t = 0 <;> by_cases hy : y = x+a <;>
      simp [ht,hy,overlap,avg_const]
  simp only [hs,he]
  by_cases ht : t = 0 <;> simp [ht,ite_pow,avg_const]

omit [Module Bit V] [Module Bit W] in
theorem popa_purity (f : BoolFn (V × W)) :
    Fintype.card W * popa f = purity f := by
  classical
  rw [popa,mean_prod,purity_avg]
  have he (x : V) : avg (fun a => overlap f x (x+a) ^ 2) =
      avg (fun y => overlap f x y ^ 2) :=
    mean_eq (Equiv.addLeft x) _ _ fun _ => rfl
  have hw : (Fintype.card W : ℚ) ≠ 0 := by positivity
  simp only [hs_conditional,avg,sum_ite_eq',mem_univ,↓reduceIte,← sum_div]
  rw [div_right_comm,mul_div_cancel₀ _ hw]
  simp only [avg] at he
  rw [sum_comm]
  rw [sum_div]
  conv_rhs => rw [sum_div]
  exact congrArg (· / (Fintype.card V : ℚ)) (sum_congr rfl fun x _ => he x)

theorem local_xi (f : BoolFn (V × W)) (a : V) (b : D V) :
    Xi f (join (a,b) 0) = walsh (fun x => overlap f x (x+a)) b := by
  rw [Xi,corr,mean_prod,walsh]
  apply congrArg avg
  funext x
  simp only [test,join,diff_val,LinearMap.coprod_apply,LinearMap.zero_apply,Prod.fst_zero,
    Prod.snd_zero,Prod.mk_add_mk,add_zero,
    phase_add,avg_mul,overlap]
  simp only [mul_comm (phase (f (x+a,_))) (phase (f (x,_)))]

theorem pauli_purity (f : BoolFn (V × W)) :
    purity f = (∑ p : P V, mass f (join p 0)) / Fintype.card V := by
  rw [purity_avg,Fintype.sum_prod_type]
  simp only [mass,local_xi,parseval]
  change _ = avg fun a => avg fun x => overlap f x (x+a) ^ 2
  rw [avg_swap (fun a x => overlap f x (x+a) ^ 2)]
  apply congrArg avg
  funext x
  exact mean_eq (Equiv.addLeft x).symm _ _ fun y => by simp

theorem popa_entanglement (f : BoolFn (V × W)) :
    Fintype.card W * popa f = purity f ∧
    purity f = (∑ p : P V, mass f (join p 0)) / Fintype.card V :=
  ⟨popa_purity f,pauli_purity f⟩

omit [Module Bit V] [Module Bit W] [AddCommGroup V] [AddCommGroup W] in
theorem purity_flip (f : BoolFn (V × W)) : purity f = purity (f ∘ Prod.swap) := by
  have he {X Y : Type} [Fintype X] [Fintype Y] (g : BoolFn (X × Y)) (x y : X) :
      overlap g x y ^ 2 = avg fun u => avg fun v =>
        phase (g (x,u) + g (y,u)) * phase (g (x,v) + g (y,v)) := by
    rw [overlap,sq,avg_prod]
  rw [purity_avg,purity_avg]
  simp only [he,Function.comp_apply,Prod.swap_prod_mk,← phase_add]
  have shuffle {X Y : Type} [Fintype X] [Fintype Y] (F : X → X → Y → Y → ℚ) :
      avg (fun x => avg fun y => avg fun u => avg fun v => F x y u v) =
      avg (fun u => avg fun v => avg fun x => avg fun y => F x y u v) := by
    have hh := avg_swap (fun p : X × X => fun q : Y × Y => F p.1 p.2 q.1 q.2)
    simpa only [mean_prod] using hh
  rw [shuffle]
  repeat
    first | apply congrArg avg; funext | apply congrArg phase
  exact add_add_add_comm _ _ _ _

omit [Module Bit V] [Module Bit W] in
theorem purity_diag (f : BoolFn (V × W)) : 1 / Fintype.card V ≤ purity f := by
  classical
  rw [purity_avg,← avg_const (X := V) (1 / (Fintype.card V : ℚ))]
  apply avg_mono
  intro x
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : overlap f x x ^ 2 = 1 := by simp [overlap,phase_zero,avg_const]
  exact he.ge.trans (single_le_sum (f := fun y => overlap f x y ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ x))

omit [Module Bit V] [Module Bit W] in
theorem purity_ceiling (f : BoolFn (V × W)) :
    1 / (min (Fintype.card V) (Fintype.card W) : ℕ) ≤ purity f := by
  rcases le_total (Fintype.card V) (Fintype.card W) with h|h
  · rw [min_eq_left h]; exact purity_diag f
  · rw [min_eq_right h,purity_flip]; exact purity_diag _

end
end RhoFloor.Track70
