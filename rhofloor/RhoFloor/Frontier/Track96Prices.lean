module

public import RhoFloor.Frontier.Track73Schedule
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

@[expose] public section
namespace RhoFloor.Track96

def p₀ : ℚ := 55/100
def t₀ : ℚ := 174/1000
def rate : ℚ := 9513/1000
def fee : ℚ := 25691/10000
def eps : ℚ := 1/100000
def offset (g q : ℚ) :=
  if q ≤ 17/100 ∨ g ≤ 735/1000*q then (804/1000 : ℚ)
  else if q ≤ 24/100 then 68/100 else 545/1000
def tail (t : ℚ) := p₀*((1+t₀)*t-2*t₀)/(t*(1-t))
def cross (t : ℚ) := 2*(p₀+tail t)/(2-t)
def loss (t : ℚ) := 1+p₀*t₀^2+tail t*t^2-2*cross t*t
def pin (g f b r : ℚ) :=
  let x := r^2*f/(1+b*f)
  let y := if g = 0 then x else max x (r^2/b-1/g)
  (⌈100000*y⌉ : ℤ) / (100000 : ℚ)

def Region (q t X Y : ℚ) :=
  let b := tail t
  let r := cross t
  let d := -fee-loss t
  0 < b ∧ 0 < r ∧ 0 < rate*q+d ∧
  0 < X*rate*q^2+X*(d-r^2/b)*q+1 ∧
  0 < rate*b*Y*q^2+(rate*p₀+Y*(b*d-r^2))*q+d*p₀

theorem region_one (q : ℚ) (lo : 0 ≤ q) (hi : q ≤ 17/100) :
    Region q (804/1000) 1 1 := by
  norm_num [Region,loss,cross,tail,p₀,t₀,fee,rate]
  refine ⟨by linarith,?_,?_⟩ <;> linarith only [hi,sq_nonneg (q-17/100)]

theorem region_two (q : ℚ) (lo : 0 ≤ q) :
    Region q (804/1000) (735/1000) 1 := by
  norm_num [Region,loss,cross,tail,p₀,t₀,fee,rate]
  refine ⟨by linarith,?_,?_⟩
  · linarith only [sq_nonneg (q-3968889291929/10550189706000)]
  · linarith only [sq_nonneg (q-2573896629929/10550189706000)]

theorem region_three (q : ℚ) (lo : 17/100 ≤ q) (hi : q ≤ 24/100) :
    Region q (68/100) 1 (265/1000) := by
  norm_num [Region,loss,cross,tail,p₀,t₀,fee,rate]
  refine ⟨by linarith,?_,?_⟩
  · linarith only [hi,sq_nonneg (q-24/100)]
  · linarith only [lo,sq_nonneg (q-17/100)]

theorem region_four (q : ℚ) (lo : 24/100 ≤ q) :
    Region q (545/1000) 1 (265/1000) := by
  norm_num [Region,loss,cross,tail,p₀,t₀,fee,rate]
  refine ⟨by linarith,?_,?_⟩
  · linarith only [sq_nonneg (q-11042598688493/34059267060000)]
  · linarith only [lo,sq_nonneg (q-24/100)]

theorem covered {g f : ℚ} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    let q := g+p₀*f
    ∃ X Y, g ≤ X*q ∧ p₀*f ≤ Y*q ∧ Region q (offset g q) X Y := by
  intro q
  have h : 0 ≤ p₀*f := mul_nonneg (by norm_num [p₀]) hf
  have hq : 0 ≤ q := add_nonneg hg h
  have eq : q = g+p₀*f := rfl
  unfold offset
  split
  · rename_i hh
    rcases hh with h₁|h₂
    · exact ⟨1,1,by linarith,by linarith,region_one q hq h₁⟩
    exact ⟨735/1000,1,h₂,by linarith,region_two q hq⟩
  rename_i hh
  push Not at hh
  refine ⟨1,265/1000,by linarith,by linarith,?_⟩
  split
  · exact region_three q hh.1.le (by assumption)
  exact region_four q (by linarith)

private theorem round_price {g f b r z : ℚ} (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hb : 0 < b) (_hz : 0 < z) (h₁ : (r^2/b-z)*g < 1) (h₂ : r^2*f < z*(1+b*f)) :
    let a := pin g f b r
    0 ≤ a ∧ (r^2-a*b)*g ≤ b ∧ (r^2-a*b)*f ≤ a ∧ a < z+eps := by
  let x := r^2*f/(1+b*f)
  let y := if g = 0 then x else max x (r^2/b-1/g)
  intro a
  have hd : 0 < 1+b*f := by positivity
  have hx : x < z := (div_lt_iff₀ hd).mpr h₂
  have h : y ≤ a ∧ a < y+eps := by
    change y ≤ (⌈100000*y⌉ : ℤ)/(100000 : ℚ) ∧ (⌈100000*y⌉ : ℤ)/(100000 : ℚ) < y+1/100000
    constructor
    · linarith only [Int.le_ceil (100000*y)]
    · linarith only [Int.ceil_lt_add_one (100000*y)]
  have hy : x ≤ y := by unfold y; split; exact le_rfl; exact le_max_left ..
  have hxy := hy.trans h.1
  refine ⟨le_trans (by unfold x; positivity) hxy,?_,?_,?_⟩
  · rcases hg.eq_or_lt with h₀|h₀
    · rw [← h₀,mul_zero]; exact hb.le
    have hh := h.1
    rw [show y = max x (r^2/b-1/g) by simp [y,h₀.ne']] at hh
    have ht := (div_le_iff₀ hb).mp (sub_le_iff_le_add.mp (max_le_iff.mp hh).2)
    have hm := mul_le_mul_of_nonneg_right ht hg
    rw [add_mul,add_mul,mul_right_comm (1/g),one_div,inv_mul_cancel₀ h₀.ne'] at hm
    linarith only [hm]
  · linarith only [(div_le_iff₀ hd).mp hxy]
  apply h.2.trans_le
  apply add_le_add_left
  unfold y
  split
  · exact hx.le
  rename_i ne
  refine max_le hx.le ?_
  rw [sub_le_comm,le_div_iff₀ (lt_of_le_of_ne hg (Ne.symm ne))]
  exact h₁.le

theorem prices {g f : ℚ} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    let q := g+p₀*f
    let t := offset g q
    let b := tail t
    let r := cross t
    let a := pin g f b r
    0 < b ∧ 0 < r ∧ 0 ≤ a ∧ (r^2-a*b)*g ≤ b ∧ (r^2-a*b)*f ≤ a ∧
    loss t + a < rate*q-fee+eps := by
  intro q t b r a
  obtain ⟨X,Y,hX,hY,h⟩ := covered hg hf
  let d := -fee-loss t
  change Region q t X Y at h
  obtain ⟨hb,hr,hz,h₁,h₂⟩ := h
  let z := rate*q+d
  have hp : 0 < p₀ := by norm_num [p₀]
  have hx : (r^2/b-z)*g < 1 := by
    rcases le_total (r^2/b-z) 0 with he|he
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg he hg) zero_lt_one
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show g ≤ X*q from hX) he)
    unfold z d r b
    linarith only [h₁]
  have hy : r^2*f < z*(1+b*f) := by
    rcases le_total (r^2-b*z) 0 with he|he
    · linarith only [mul_nonpos_of_nonpos_of_nonneg he hf,show 0 < z from hz]
    apply lt_of_mul_lt_mul_left _ hp.le
    have e := mul_le_mul_of_nonneg_left (show p₀*f ≤ Y*q from hY) he
    unfold z d r b at e ⊢
    linarith only [e,h₂]
  obtain ⟨ha,hu,hv,hc⟩ := round_price hg hf hb hz hx hy
  refine ⟨hb,hr,ha,hu,hv,?_⟩
  change a < rate*q+(-fee-loss t)+eps at hc
  linarith only [hc]

theorem equal_loss (g q w σ : ℚ)
    (h : (w = -2 ∧ σ = -1) ∨ (w = 0 ∧ σ = 1) ∨ (w = 2 ∧ σ = 1)) :
    let t := offset g q
    1+p₀*(w+t₀)^2+tail t*(w+t)^2-2*cross t*σ*(w+t) = loss t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [offset] <;> split_ifs <;> norm_num [loss,cross,tail,p₀,t₀]
