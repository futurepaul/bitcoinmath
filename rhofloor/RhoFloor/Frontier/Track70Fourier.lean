module

public import RhoFloor.Frontier.Track58HybridDegDAndUnrestrictedMC

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

/-- The second component is a covector. No choice of dot product is needed. -/
abbrev D (V : Type) [AddCommGroup V] [Module Bit V] := Dual Bit V
abbrev P (V : Type) [AddCommGroup V] [Module Bit V] := V × D V

theorem cancel₂ (x y : V) : x + y + y = x := by rw [add_assoc, ZModModule.add_self, add_zero]

theorem swap₂ (x y : V) : x + y + x = y := by rw [add_comm x, cancel₂]

theorem bit_sq (x : Bit) : x*x = x := by rcases bit_cases x with rfl|rfl <;> simp

theorem bit_sub (x y : Bit) : x - y = x + y := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

@[simp] theorem sign_sq (x : Bit) : phase x ^ 2 = 1 := by simp [phase]

@[simp] theorem sign_mul (x : Bit) : phase x * phase x = 1 := by rw [← phase_add, twice]; rfl

theorem sign_inj {a b : Bit} (h : phase a = phase b) : a = b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> norm_num [phase] at *

theorem sign_le (a : Bit) : phase a ≤ 1 := by unfold phase; split <;> norm_num

theorem phase_zero : phase 0 = 1 := rfl
theorem phase_one : phase 1 = -1 := by simp [phase]

section Average
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mean_eq (e : X ≃ Y) (f : X → ℚ) (g : Y → ℚ) (h : ∀ x, f x = g (e x)) :
    avg f = avg g := by rw [avg, avg, Fintype.sum_equiv e f g h, Fintype.card_congr e]

theorem mean_add (f g : X → ℚ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

theorem mean_left (c : ℚ) (f : X → ℚ) :
    avg (fun x => c * f x) = c * avg f := by simp [avg, ← mul_sum, mul_div_assoc]

theorem mean_prod (f : X × Y → ℚ) :
    avg f = avg (fun x => avg fun y => f (x,y)) := by
  simp only [avg, Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, Nat.cast_mul]
  rw [div_div, mul_comm (Fintype.card Y : ℚ)]

theorem mean_sum (f : X → Y → ℚ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg fun x => f x y := by
  simp only [avg, ← sum_div, sum_comm (s := univ) (t := univ) (f := f)]

theorem mean_strict {f g : X → ℚ} (h : ∀ x, f x ≤ g x) (x : X) (hx : f x < g x) :
    avg f < avg g := by
  let : Nonempty X := ⟨x⟩
  exact div_lt_div_of_pos_right (sum_lt_sum (fun i _ => h i) ⟨x,mem_univ _,hx⟩) (by positivity)

theorem corr_one [Nonempty X] {h : X → Bit} :
    corr h = 1 ↔ ∀ x, h x = 0 := by
  constructor
  · intro hh x
    by_contra hn
    have ht := mean_strict (fun y => sign_le (h y)) x (by simp [phase,hn])
    rw [avg_const] at ht
    exact ht.ne hh
  · intro hz
    simp [corr,hz,phase_zero,avg_const]

theorem corr_sq_one [Nonempty X] (h : X → Bit) :
    corr h ^ 2 = 1 ↔ ∀ x y, h x = h y := by
  constructor
  · intro he
    have h' : corr h = 1 ∨ corr h = -1 := by
      exact (sq_eq_one_iff.mp he)
    rcases h' with h'|h'
    · exact fun x y => (corr_one.mp h' x).trans (corr_one.mp h' y).symm
    · have hn : corr (fun x => h x + 1) = 1 := by
        simp only [corr,phase_add,avg_mul,phase_one] at *
        linarith
      exact fun x y => add_right_cancel ((corr_one.mp hn x).trans (corr_one.mp hn y).symm)
  · intro he
    obtain ⟨y⟩ := ‹Nonempty X›
    have hc : h = fun _ => h y := funext fun x => he x y
    rw [hc,corr,avg_const,sign_sq]

theorem corr_sq_le [Nonempty X] (h : X → Bit) : corr h ^ 2 ≤ 1 := by
  exact (avg_sq fun x => phase (h x)).trans (by simp [avg_const])

end Average

omit [Module Bit V] in
theorem diff_val (f : BoolFn V) (a x : V) : diff a f x = f (x+a) + f x := bit_sub _ _

omit [Module Bit V] in
theorem diff_sym (f : BoolFn V) (a b : V) : diff a (diff b f) = diff b (diff a f) := by
  funext x
  simp only [diff_val, add_right_comm x a b]
  ac_rfl

def area (p q : P V) : Bit := p.2 q.1 + q.2 p.1

theorem area_sym (p q : P V) : area p q = area q p := add_comm _ _
@[simp] theorem area_self (p : P V) : area p p = 0 := twice _
@[simp] theorem area_zero (p : P V) : area p 0 = 0 := by simp [area]
theorem area_add (p q r : P V) : area p (q+r) = area p q + area p r := by
  simp only [area, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  ac_rfl

variable [Fintype V]

open Classical in
scoped instance dualFintype : Fintype (D V) :=
  Fintype.ofInjective (fun b : D V => (b : V → Bit)) (fun _ _ h => LinearMap.ext (congrFun h))

theorem dual_card : Fintype.card (D V) = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := Bit), Module.card_eq_pow_finrank (K := Bit) (V := V),
    Subspace.dual_finrank_eq]

omit [Module Bit V] in
theorem shift_mean (a : V) (g : V → ℚ) : avg (fun x => g (x+a)) = avg g :=
  mean_eq (Equiv.addRight a) _ _ fun _ => rfl

open Classical in
theorem orth (x : V) :
    ∑ b : D V, phase (b x) = if x = 0 then (Fintype.card V : ℚ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx,phase_zero,dual_card]
  obtain ⟨c,hc⟩ := Projective.exists_dual_eq_one Bit hx
  have he := Equiv.sum_comp (Equiv.addRight c) (fun b : D V => phase (b x))
  simp only [Equiv.coe_addRight,LinearMap.add_apply,hc,phase_add,phase_one, ← sum_mul] at he
  simp only [hx, ↓reduceIte]
  linarith

def walsh (g : V → ℚ) (b : D V) := avg fun x => g x * phase (b x)

theorem fourier_inv (g : V → ℚ) (x : V) :
    ∑ b : D V, walsh g b * phase (b x) = g x := by
  classical
  have h (y : V) : y+x = 0 ↔ y = x := by
    constructor
    · intro he; simpa only [cancel₂,zero_add] using congrArg (· + x) he
    · rintro rfl; exact ZModModule.add_self _
  simp only [walsh, ← avg_mul, ← mean_sum, mul_assoc, ← phase_add, ← map_add, ← mul_sum,
    orth,h,mul_ite,mul_zero]
  simp [avg,Fintype.card_ne_zero]

theorem correlation (g : V → ℚ) (a : V) :
    ∑ b : D V, walsh g b ^ 2 * phase (b a) = avg fun x => g x * g (x+a) := by
  have h (x : V) : g x * g (x+a) = ∑ b : D V, g x * phase (b x) * (walsh g b * phase (b a)) := by
    rw [← fourier_inv g (x+a), mul_sum]
    apply sum_congr rfl
    intro b _
    rw [map_add,phase_add]
    ring
  simp only [h,mean_sum,avg_mul]
  simp only [walsh,sq,mul_assoc]

theorem parseval (g : V → ℚ) :
    ∑ b : D V, walsh g b ^ 2 = avg fun x => g x ^ 2 := by
  simpa only [map_zero,phase_zero,mul_one,add_zero,sq] using correlation g 0

/-- The sign exponent for a translated and modulated phase. -/
def test (f : BoolFn V) (p : P V) (x : V) := diff p.1 f x + p.2 x

def Xi (f : BoolFn V) (p : P V) := corr (test f p)
def mass (f : BoolFn V) (p : P V) := Xi f p ^ 2

theorem mass_range (f : BoolFn V) (p : P V) : 0 ≤ mass f p ∧ mass f p ≤ 1 :=
  ⟨sq_nonneg _, corr_sq_le _⟩

@[simp] theorem mass_zero (f : BoolFn V) : mass f 0 = 1 := by
  simp [mass,Xi,corr,test,phase_zero,avg_const]

theorem xi_walsh (f : BoolFn V) (a : V) (b : D V) :
    Xi f (a,b) = walsh (fun x => phase (diff a f x)) b := by
  simp only [Xi,test,corr,phase_add,walsh]

theorem row_sum (f : BoolFn V) (a : V) : ∑ b : D V, mass f (a,b) = 1 := by
  simp only [mass,xi_walsh,parseval,sign_sq,avg_const]

/-- The signed row sum is the autocorrelation of the test for p. -/
theorem row_twist (f : BoolFn V) (p : P V) (y : V) :
    ∑ b : D V, mass f (y,b) * phase (area p (y,b)) = corr (diff y (test f p)) := by
  simp only [area,phase_add,mul_left_comm (mass f _) (phase (p.2 y)), ← mul_sum]
  simp only [mass,xi_walsh,correlation, ← mean_left,corr]
  apply congrArg avg
  funext x
  rw [show diff y (test f p) x = p.2 y + (diff y f x + diff y f (x+p.1)) by
    rw [diff_val]
    simp only [test,map_add]
    rw [show ∀ u v w z : Bit, u + (v+w) + (z+v) = w + (u+z) by
          intro u v w z; rw [show u + (v+w) + (z+v) = w + (u+z) + (v+v) by ac_rfl,twice,add_zero],
        ← diff_val, diff_sym, diff_val, add_comm (diff y f (x+p.1))]]
  rw [phase_add,phase_add]

theorem self_dual (f : BoolFn V) (p : P V) :
    avg (fun y => ∑ b : D V, mass f (y,b) * phase (area p (y,b))) = mass f p := by
  simp only [row_twist]
  simp only [mass,Xi,gowersSum_step_sq_le]

end
end RhoFloor.Track70
