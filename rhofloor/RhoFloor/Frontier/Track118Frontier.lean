module
public import RhoFloor.Frontier.Track118Bootstrap

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Real

theorem thinning (D m : ℕ) (pos : 0 < m) :
    m*(D/m) ≤ D ∧ D < m*(D/m)+m ∧ ∀ i < D/m, ∀ j < m,
      (m*i+j)%m = j ∧ m*i+j < m*(D/m) := by
  have e := Nat.mod_add_div D m
  have r := Nat.mod_lt D pos
  refine ⟨by omega,by omega,fun i hi j hj => ⟨by simp [Nat.mod_eq_of_lt hj],?_⟩⟩
  have h := Nat.mul_le_mul_left m (show i+1 ≤ D/m by omega)
  rw [Nat.mul_succ] at h
  omega

theorem forced_levels (r : ℕ) :
    ∑ j ∈ range (r+1), 2^j*(1+(r-j)) ≤ 4*2^r := by
  have e (k : ℕ) : ∑ j ∈ range (k+1), (2:ℕ)^j + 1 = 2^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ _ (k+1)]; omega
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    have h (j) (hj : j ∈ range (r+1)) :
        (2:ℕ)^j*(1+(r+1-j)) = 2^j*(1+(r-j))+2^j := by
      rw [show 1+(r+1-j) = 1+(r-j)+1 by have := mem_range.mp hj; omega,Nat.mul_succ]
    rw [sum_congr rfl h,sum_add_distrib,Nat.sub_self,add_zero,mul_one]
    have := e r
    rw [pow_succ] at this ⊢
    omega

theorem forced_interval (u S K used : ℕ) (room : 8*K ≤ S) (kpos : 0 < K)
    (fewer : used < u) :
    u*S ≤ 8*K*(u*S/(4*K)-used) := by
  have h := Nat.lt_mul_div_succ (u*S) (show 0 < 4*K by omega)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith [Nat.mul_le_mul_left u room,Nat.mul_le_mul_left K (show used+1 ≤ u by omega)]

theorem controlling_zero :
    essential (fun x y => x && y) = 2 ∧ ∀ b : Bool, (false && b) = false := by decide

theorem collision_drift (u p μ hit : ℝ) (up : 0 ≤ μ) (cap : μ ≤ 3/2)
    (nn : 0 ≤ hit) (union : hit ≤ u*p) (bonferroni : u*p-u^2*p^2/2 ≤ hit) :
    (1+(μ-1)*p)*u-3/4*u^2*p^2 ≤ u-u*p+hit*μ ∧
    u-u*p+hit*μ ≤ (1+p/2)*u := by
  have pos : 0 ≤ u^2*p^2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right bonferroni up,mul_le_mul_of_nonneg_right cap pos]
  have prod := nn.trans union
  nlinarith [mul_le_mul_of_nonneg_right union up,mul_le_mul_of_nonneg_left cap prod]

theorem collision_square (B J : ℤ) (hits : 0 ≤ B) (code : 0 ≤ J) (binary : J ≤ 2) :
    let δ := -B + if B > 0 then J else 0
    δ ≤ 1 ∧ δ^2 ≤ B^2 := by
  intro δ
  unfold δ
  split <;> constructor <;> nlinarith

theorem second_drift (u p mean jumpSq : ℝ) (pos : 0 ≤ u)
    (first : mean ≤ (1+p/2)*u) (sq : jumpSq ≤ u*p+u^2*p^2) :
    u^2 + 2*u*(mean-u)+jumpSq ≤ (1+p+p^2)*u^2+p*u := by
  nlinarith [mul_le_mul_of_nonneg_left first pos]

theorem second_scale (m u v v' : ℝ) (pos : 0 < m) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (step : v' ≤ (1+1/(m+1)+(1/(m+1))^2)*v+u/(m+1)) :
    m*v' ≤ (m+1)*v+u := by
  apply (mul_le_mul_of_nonneg_left step pos.le).trans
  field_simp
  nlinarith

theorem second_envelope (u v : ℕ → ℝ) (h S : ℕ) (fit : h ≤ S)
    (K : ℝ) (init : v S = K^2)
    (step : ∀ m, h ≤ m → m < S →
      (m:ℝ)*v m ≤ (m+1:ℝ)*v (m+1)+u (m+1))
    (mean : ∀ m, h ≤ m → m < S →
      u (m+1) ≤ 2*K*√S*(√(m+1:ℝ)-√m)) :
    (h:ℝ)*v h ≤ S*K^2+2*K*√S*(√S-√h) := by
  induction fit using Nat.decreasingInduction with
  | self => rw [init]; simp
  | of_succ m lt ih =>
    have q := ih (fun i hi => step i (by omega)) (fun i hi => mean i (by omega))
    push_cast at q
    linarith [step m le_rfl lt,mean m le_rfl lt]

theorem scaled_factor (m ε : ℝ) (pos : 0 < m) (lo : 0 ≤ ε) :
    (1-ε)*√(m+1) ≤ (1+1/(2*m)-ε)*√m := by
  have h : √(m+1) ≤ (1+1/(2*m))*√m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt pos.le]
    field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show m ≤ m+1 by linarith)) lo]

-- A normalized first moment. The reciprocal differences telescope even
-- when the frontier contains many coincident pending targets.
theorem first_envelope (w : ℕ → ℝ) (h S : ℕ) (fit : h ≤ S)
    (ε A B : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1) (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (init : A ≤ w S)
    (step : ∀ m, h ≤ m → m < S → (1-ε)*w (m+1) - (B/m-B/(m+1:ℝ)) ≤ w m) :
    (1-(S-h:ℝ)*ε)*A-B/h ≤ w h := by
  induction fit using Nat.decreasingInduction with
  | self => simp; exact init.trans (le_add_of_nonneg_right (by positivity))
  | of_succ m lt ih =>
    have q := ih (fun i hi => step i (by omega))
    push_cast at q
    have k := mul_le_mul_of_nonneg_left q (show 0 ≤ 1-ε by linarith)
    have u : (m:ℝ)+1 ≤ S := by exact_mod_cast lt
    have rem : 0 ≤ ((S:ℝ)-(m+1))*ε^2*A :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr u) (sq_nonneg ε)) a0
    nlinarith [step m le_rfl lt,show 0 ≤ ε*(B/(m+1:ℝ)) by positivity]

theorem visit_probability (μ second H C p : ℝ) (positive : 0 < H)
    (mean : 4*H ≤ μ) (variance : second ≤ C*H^2) (non : 0 ≤ p)
    (cs : (μ-2*H)^2 ≤ second*p) : 4 ≤ C*p := by
  apply le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right variance non]

theorem forced_visits (K U H visits : ℕ) (small : K ≤ H) (many : 2*H < U)
    (increment : U ≤ K+visits) : H < visits := by omega

end RhoFloor.Track118
