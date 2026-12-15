module

public import RhoFloor.Frontier.Track81Parity
public import RhoFloor.Frontier.Track81Glue

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {X J V : Type}

def uniformLaw (X : Type) [Fintype X] [Nonempty X] : Law X where
  e f := (∑ x, f x) / Fintype.card X
  const c := by simp [mul_comm,mul_div_cancel_right₀,Fintype.card_ne_zero]
  add f g := by rw [sum_add_distrib,add_div]
  mul c f := by rw [← Finset.mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

theorem Law.sum (d : Law X) (S : Finset J) (f : J → X → ℚ) :
    d.e (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, d.e (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [d.const]
  | insert i S hi ih => simp only [sum_insert hi,d.add,ih]

variable [Fintype V] [DecidableEq V]

def rad (S : Finset V) (a : Vec V) (s : Cube V) := ∑ i ∈ S, sign (s i) * a i

private theorem zero_odd (S : Finset V) {i : V} (hi : i ∉ S) (a : Vec V) (k : ℕ) :
    (uniformLaw (Cube V)).e (fun s => sign (s i) * rad S a s ^ k) = 0 := by
  let f (s : Cube V) := sign (s i) * rad S a s ^ k
  have eq (s) : f (reflectBit i s) = -f s := by
    have e : rad S a (reflectBit i s) = rad S a s := by
      apply sum_congr rfl
      intro j hj
      have h : j ≠ i := fun h => hi (h ▸ hj)
      rw [show reflectBit i s j = s j from ite_eq_right h]
    have es : sign (reflectBit i s i) = -sign (s i) := by
      change sign (if i = i then !s i else s i) = _
      cases s i <;> norm_num [sign]
    unfold f; rw [e,es,neg_mul]
  have hh := Equiv.sum_comp (reflectBit i) f
  simp only [eq,sum_neg_distrib] at hh
  change (∑ s, f s) / _ = 0
  rw [show ∑ s, f s = 0 by linarith,zero_div]

theorem rad_pair (a b : Vec V) :
    (uniformLaw (Cube V)).e (fun s => rad univ a s * rad univ b s) = ∑ i, a i * b i := by
  classical
  let d := uniformLaw (Cube V)
  have hz (i j : V) (h : j ≠ i) : d.e (fun s => sign (s i) * sign (s j)) = 0 := by
    simpa [rad,d] using zero_odd {j} (i := i) (by simp [Ne.symm h]) (fun _ => 1) 1
  have eq (s) : rad univ a s * rad univ b s =
      ∑ i, ∑ j, a i*b j*(sign (s i)*sign (s j)) := by
    unfold rad
    rw [Finset.sum_mul]; apply sum_congr rfl
    intro i _; rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
  simp_rw [eq]
  rw [d.sum univ (fun i s => ∑ j, a i*b j*(sign (s i)*sign (s j)))]
  apply sum_congr rfl
  intro i _
  rw [d.sum univ (fun j s => a i*b j*(sign (s i)*sign (s j))),sum_eq_single i]
  · simp only [← sq,sign_square,mul_one,d.const]
  · intro j _ h; rw [d.mul,hz _ _ h,mul_zero]
  simp

theorem rad_fourth (a : Vec V) :
    (uniformLaw (Cube V)).e (fun s => rad univ a s ^ 4) ≤ 3 * (∑ i, a i^2)^2 := by
  classical
  let d := uniformLaw (Cube V)
  suffices hs : ∀ S : Finset V,
      d.e (fun s => rad S a s ^ 2) = ∑ i ∈ S, a i^2 ∧
      d.e (fun s => rad S a s ^ 4) ≤ 3 * (∑ i ∈ S, a i^2)^2 from (hs univ).2
  intro S
  induction S using Finset.induction_on with
  | empty => simp [rad,d.const]
  | insert i S hi ih =>
    have hz (k) : d.e (fun s => sign (s i)*rad S a s ^ k) = 0 := zero_odd _ hi _ _
    have e (s) : rad (insert i S) a s = sign (s i)*a i + rad S a s := sum_insert hi
    have sqr (s) : rad (insert i S) a s ^ 2 =
        a i^2 + (2*a i)*(sign (s i)*rad S a s^1) + rad S a s^2 := by
      rw [e]; cases s i <;> norm_num [sign] <;> ring
    have fourth (s) : rad (insert i S) a s ^ 4 =
        a i^4 + (4*a i^3)*(sign (s i)*rad S a s^1) + (6*a i^2)*rad S a s^2 +
        (4*a i)*(sign (s i)*rad S a s^3) + rad S a s^4 := by
      rw [e]; cases s i <;> norm_num [sign] <;> ring
    constructor
    · simp only [sqr,d.add,d.const,d.mul,hz,ih.1,mul_zero,add_zero,sum_insert hi]
    simp only [fourth,d.add,d.const,d.mul,hz,ih.1,mul_zero,add_zero,sum_insert hi]
    linarith only [ih.2,sq_nonneg (a i ^ 2)]

def clip (x : ℚ) := if |x| ≤ 128 then x else 0

theorem clip_bound (x : ℚ) : |clip x| ≤ 128 := by
  unfold clip; split <;> first | assumption | norm_num

theorem clip_error (x y : ℚ) :
    16384 * |x*y - clip x * clip y| ≤ x^4 + y^4 := by
  have h (a b : ℚ) (ha : 128 ≤ |a|) (hb : |b| ≤ |a|) :
      16384 * |a*b| ≤ a^4 + b^4 := by
    have he := pow_le_pow_left₀ (by norm_num) ha 2
    rw [sq_abs] at he
    have hl := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    rw [← sq,sq_abs] at hl
    rw [abs_mul]
    linarith only [hl,mul_le_mul_of_nonneg_right he (sq_nonneg a),sq_nonneg (b^2)]
  by_cases hx : |x| ≤ 128 ∧ |y| ≤ 128
  · simp only [clip,ite_eq_left hx.1,ite_eq_left hx.2,sub_self,abs_zero,mul_zero]
    positivity
  have he : clip x * clip y = 0 := by unfold clip; split_ifs <;> simp_all
  rw [he,sub_zero]
  rcases le_total |x| |y| with ht|ht
  · rw [mul_comm x y,add_comm]; exact h y x (by by_contra! hn; exact hx ⟨ht.trans hn.le,hn.le⟩) ht
  exact h x y (by by_contra! hn; exact hx ⟨hn.le,ht.trans hn.le⟩) ht

private theorem uniform_center (i j : Option V) (h : i ≠ j) :
    (uniformLaw (Cube V)).e (prodSpin i j) = 0 := by
  have hz (a : V) : (uniformLaw (Cube V)).e (spins a) = 0 := by
    unfold spins; simpa using zero_odd ∅ (i := a) (by simp) (fun _ => 1) 0
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => rw [show prodSpin none (some j) = spins j by funext x; exact one_mul _]; exact hz j
  | some i =>
    cases j with
    | none => rw [show prodSpin (some i) none = spins i by funext x; exact mul_one _]; exact hz i
    | some j =>
      have hn : i ≠ j := fun e => h (congrArg some e)
      unfold prodSpin; simpa [liftSign,rad] using zero_odd {j} (i := i) (by simp [hn]) (fun _ => 1) 1

theorem centered_mean (p : Poly V) (h : Centered p) :
    (uniformLaw (Cube V)).e (evalQ p) = 0 := by
  let d := uniformLaw (Cube V)
  induction p with
  | nil => exact d.const 0
  | cons z p ih =>
    have e : evalQ (z::p) = fun x => z.1 * prodSpin z.2.1 z.2.2 x + evalQ p x := by
      funext x; simp [evalQ,value,prodSpin,mul_assoc]
    rw [e,d.add,d.mul,uniform_center _ _ (h z (by simp)),ih (fun t ht => h t (by simp [ht]))]
    simp
