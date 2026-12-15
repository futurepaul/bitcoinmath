module

public import RhoFloor.Frontier.Track89Dual
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
namespace RhoFloor.Track89
open scoped RealInnerProductSpace
noncomputable section

/-- Index none denotes the constant. Multiplying two singletons by the same
spin preserves their inner product by Boolean reduction. -/
structure SpinGram (W V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  pair : Option W → Option W → V
  sym : ∀ a b, pair a b = pair b a
  cancel : ∀ a b c, inner ℝ (pair a b) (pair a c) = inner ℝ (pair none b) (pair none c)
  unit : ∀ a b, ‖pair a b‖ = 1

variable {W V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SpinGram W V)

def singleSpin (a : W) := G.pair none (some a)

def twoSpin (a b : W) := G.pair (some a) (some b)

theorem gram_sign (a b c d : Option W) (s : ℝ) :
    ‖G.pair a b - s • G.pair a c‖ ^ 2 = ‖G.pair d b - s • G.pair d c‖ ^ 2 := by
  simp only [norm_sub_sq_real,norm_smul,G.unit,real_inner_smul_right,G.cancel]

theorem gram_force (a b c d : Option W) (s : ℝ)
    (h : G.pair a b = s • G.pair a c) : G.pair d b = s • G.pair d c := by
  have ht := gram_sign G a b c d s
  rw [h,sub_self,norm_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (G.pair d b - s • G.pair d c)]))

def muxRows (a x y z : W) (t : ℝ) :=
  singleSpin G x + twoSpin G a x = t • (singleSpin G z + twoSpin G a z) ∧
  singleSpin G y - twoSpin G a y = t • (singleSpin G z - twoSpin G a z) ∧
  twoSpin G x z + twoSpin G y z = t • (G.pair none none + twoSpin G x y)

def andRows (a x y z : W) (t : ℝ) :=
  singleSpin G y + twoSpin G a y = t • (singleSpin G z + twoSpin G a z) ∧
  singleSpin G y + twoSpin G x y = t • (singleSpin G z + twoSpin G x z) ∧
  (2:ℝ) • twoSpin G y z = t • (G.pair none none + singleSpin G a + singleSpin G x - twoSpin G a x)

private theorem vanish (v w : V) (s : ℝ) (hs : s^2 = 1)
    (h : v = s • w) (g : v = (-s) • w) : v = 0 := by
  have hw : w = 0 := by
    apply (smul_eq_zero.mp (show (s- -s) • w = 0 by rw [sub_smul,← h,← g,sub_self])).resolve_left
    intro e
    have hz : s = 0 := by linarith
    norm_num [hz] at hs
  rw [h,hw,smul_zero]

private theorem twice_cancel {x y : V} (h : (2:ℝ) • x = (2:ℝ) • (y : V)) : x = y := by
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (2:ℝ) • (x-y) = 0 by
    rw [smul_sub,h,sub_self])).resolve_left (by norm_num))

theorem mux_force {a b x y z : W} {s : ℝ} (hs : s^2 = 1)
    (h : muxRows G a x y z s) (g : muxRows G b x y z (-s)) :
    ∀ i t, muxRows G i x y z t → twoSpin G x i = t • singleSpin G z := by
  have hv := vanish _ _ _ hs h.2.2 g.2.2
  unfold twoSpin at hv
  rw [G.sym (some x) (some z),G.sym (some y) (some z)] at hv
  have eq : G.pair (some z) (some y) = (-1:ℝ) • G.pair (some z) (some x) := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hv)
  have hr (c) := gram_force G _ _ _ c _ eq
  intro i t hi
  have h₁ := hi.1
  have h₂ := hi.2.1
  unfold twoSpin singleSpin at h₁ h₂ ⊢
  rw [G.sym]
  rw [hr none,hr (some i),neg_one_smul,neg_one_smul] at h₂
  apply twice_cancel
  linear_combination (norm := module) h₁ + h₂

theorem and_force {a b x y z : W} {s : ℝ} (hs : s^2 = 1)
    (h : andRows G a x y z s) (g : andRows G b x y z (-s)) :
    ∀ i t, andRows G i x y z t → t^2 = 1 → singleSpin G i = t • twoSpin G y z := by
  have hv := vanish _ _ _ hs h.2.1 g.2.1
  have hz : singleSpin G z + twoSpin G x z = 0 := by
    exact (smul_eq_zero.mp (h.2.1.symm.trans hv)).resolve_left (by rintro rfl; norm_num at hs)
  unfold singleSpin twoSpin at hz
  rw [G.sym none (some z),G.sym (some x) (some z)] at hz
  have hr (c) : G.pair c (some x) = -G.pair c none := by
    rw [← neg_one_smul ℝ]
    apply gram_force G (some z)
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  intro i t hi ht
  have he := hi.2.2
  unfold twoSpin singleSpin at he ⊢
  rw [hr none,hr (some i),G.sym (some i) none] at he
  have eq : G.pair (some y) (some z) = t • G.pair none (some i) := by
    apply twice_cancel
    linear_combination (norm := module) he
  rw [eq,smul_smul,← pow_two,ht,one_smul]

def matchedRows (mux : Bool) := if mux then muxRows G else andRows G

theorem matched_link {a b i j x y z : W} {s t u : ℝ} (mux : Bool)
    (hs : s^2 = 1) (ht : t^2 = 1) (hu : u^2 = 1)
    (h : matchedRows G mux a x y z s) (g : matchedRows G mux b x y z (-s))
    (hi : matchedRows G mux i x y z t) (hj : matchedRows G mux j x y z u) :
    singleSpin G i = (t*u) • singleSpin G j := by
  cases mux
  · rw [and_force G hs h g i t hi ht,and_force G hs h g j u hj hu,smul_smul,
      mul_assoc,← pow_two,hu,mul_one]
  apply gram_force G (some x)
  change twoSpin G x i = (t*u) • twoSpin G x j
  rw [mux_force G hs h g i t hi,mux_force G hs h g j u hj,smul_smul,
    mul_assoc,← pow_two,hu,mul_one]

theorem matched_cycle {l : ℕ} (v : ℕ → W) (s : ℕ → ℝ)
    (close : v l = v 0) (odd : (∏ i ∈ Finset.range l, s i) = -1)
    (h : ∀ i < l, singleSpin G (v i) = s i • singleSpin G (v (i+1))) : False := by
  have step (j : ℕ) (hj : j ≤ l) :
      singleSpin G (v 0) = (∏ i ∈ Finset.range j, s i) • singleSpin G (v j) := by
    induction j with
    | zero => simp
    | succ k ih => rw [ih (by omega),h k (by omega),smul_smul,Finset.prod_range_succ]
  have he := step l le_rfl
  rw [close,odd,neg_one_smul] at he
  have hz : singleSpin G (v 0) = 0 := by
    apply twice_cancel
    rw [smul_zero,two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  have hn : ‖singleSpin G (v 0)‖ = 1 := G.unit _ _
  rw [hz,norm_zero] at hn
  norm_num at hn
