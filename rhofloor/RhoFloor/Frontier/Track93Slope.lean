module

public import RhoFloor.Frontier.Track93Table

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Filter Real

def Slope (f : ℕ → ℝ) (p : ℝ) := ∃ c : ℝ, ∀ n : ℕ, |f n - n*p| ≤ c

variable {f g : ℕ → ℝ} {p q : ℝ}

theorem slope_add (h : Slope f p) (k : Slope g q) :
    Slope (fun n => f n + g n) (p+q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b,fun n => ?_⟩
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (ha n) (hb n))

theorem slope_mul (h : Slope f p) (v : ℝ) : Slope (fun n => f n * v) (p*v) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a*|v|,fun n => ?_⟩
  rw [← mul_assoc,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)

theorem slope_const (a : ℝ) : Slope (fun _ => a) 0 := ⟨|a|,by simp⟩

theorem slope_floor (a b : ℕ) (h : 0 < b) :
    Slope (fun n => ((a*n/b:ℕ):ℝ)) ((a:ℝ)/b) := by
  refine ⟨1,fun n => ?_⟩
  have e : ((a*n%b:ℕ):ℝ) + b*((a*n/b:ℕ):ℝ) = a*(n:ℝ) := by exact_mod_cast Nat.mod_add_div (a*n) b
  have le : ((a*n%b:ℕ):ℝ) < b := by exact_mod_cast Nat.mod_lt _ h
  have pos : (0:ℝ) < b := by exact_mod_cast h
  have nz : (0:ℝ) ≤ ((a*n%b:ℕ):ℝ) := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem slope_compare (hf : Slope f p) (hg : Slope g q) (h : p < q) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  obtain ⟨M,hm⟩ := exists_nat_gt ((a+b)/(q-p))
  filter_upwards [eventually_ge_atTop M] with n hn
  have m := (div_lt_iff₀ (sub_pos.mpr h)).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith [abs_le.mp (ha n),abs_le.mp (hb n)]

theorem slope_blocks {l : ℕ} (hl : 0 < l) :
    Slope (fun n => ((n/l:ℕ):ℝ)) (1/l) ∧ Slope (fun n => ((n%l:ℕ):ℝ)) 0 := by
  refine ⟨by simpa using slope_floor 1 l hl, (l:ℝ),fun n => ?_⟩
  simpa using (show ((n%l:ℕ):ℝ) ≤ l by exact_mod_cast (Nat.mod_lt n hl).le)

theorem volume_growth {l G t : ℕ} {τ : ℕ → ℕ} (hl : 0 < l) (hg : 0 < G)
    (rate : Slope (fun n => (τ n:ℝ)) p)
    (gap : (p+1/(l:ℝ)*t+0)*log 2 + 1/l*log (l+1) < 1/l*log G) :
    ∀ᶠ n in atTop, 2^(τ n+(n/l)*t+n%l)*(l+1)^(n/l) ≤ G^(n/l) := by
  obtain ⟨blocks,tail⟩ := slope_blocks hl
  have a := slope_add (slope_mul (slope_add (slope_add rate (slope_mul blocks t)) tail) (log 2))
    (slope_mul blocks (log (l+1)))
  filter_upwards [slope_compare a (slope_mul blocks (log G)) gap] with n hn
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply le_of_lt
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  exact hn

theorem sample_growth {l M count : ℕ} {k : ℕ → ℕ} (hl : 0 < l) (hc : 0 < count) (hm : 0 < M)
    (rate : Slope (fun n => (k n:ℝ)) p)
    (gap : 0 + (p+0)*log 2 < 1/(l:ℝ)*log count) :
    ∀ᶠ n in atTop, M*2^(k n+1) < count^(n/l) := by
  have a := slope_add (slope_const (log M)) (slope_mul (slope_add rate (slope_const 1)) (log 2))
  filter_upwards [slope_compare a (slope_mul (slope_blocks hl).1 (log count)) gap] with n hn
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  exact hn

end RhoFloor.Track93
