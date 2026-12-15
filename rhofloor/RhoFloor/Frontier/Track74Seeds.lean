module

public import RhoFloor.Frontier.Track74Powering
public import RhoFloor.Frontier.Track74Williams

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

def fieldBits (n d M : ℕ) := n.log2 + 1 + (M+4)*2^(2^d-1)
def tolerance (d M : ℕ) : ℝ := (1/(2:ℝ)^(M+4))^(2^(2^d-1) : ℕ)

theorem bias_budget (n d M : ℕ) : (n:ℝ) / 2^fieldBits n d M ≤ tolerance d M := by
  have h : (n:ℝ) ≤ 2^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := n)).le
  unfold fieldBits tolerance
  rw [pow_add,pow_mul, div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem root_tolerance (d M : ℕ) :
    rootError (tolerance d M) (2^d-1) = 1/2^(M+4) := by
  unfold rootError tolerance
  rw [one_div (2 ^ (2^d - 1) : ℝ)]
  have he : (2:ℝ)^(2^d-1) = ((2^(2^d-1) : ℕ) : ℝ) := by norm_cast
  rw [he]
  exact Real.pow_rpow_inv_natCast (by positivity) (by positivity)

theorem source_exists (n d M : ℕ) :
    ∃ X : Source n d M, X.bits = 2 * fieldBits n d M := by
  obtain ⟨X,hX⟩ := small_bias n (fieldBits n d M) (by unfold fieldBits; omega)
  have h1 : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have h : (1:ℝ)/2^(M+4) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ (by norm_num)
  refine ⟨⟨_,X,tolerance d M,by unfold tolerance; positivity,?_,?_,?_⟩, rfl⟩
  · exact pow_le_one₀ (by positivity) h
  · exact fun p hp hn => (hX p hp hn).trans (bias_budget ..)
  · rw [root_tolerance,pow_add]
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr h1)
    field_simp
    linarith

def powerSources (d : ℕ) : Sources d :=
  fun n => Classical.choose (source_exists n d (3 * widthDeep d n))

theorem power_bits (n d : ℕ) :
    (powerSources d n).bits * 2^d =
      2 * (n.log2+1) * 2^d + (3 * widthDeep d n + 4) * scale d := by
  have he : 2 * 2^(2^d-1) = 2^(2^d) := by
    rw [← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  rw [powerSources, Classical.choose_spec (source_exists n d (3 * widthDeep d n))]
  unfold fieldBits scale
  rw [← he]; ring

theorem seed_saving (n d : ℕ) :
    4 * ((powerSources d n).bits * 2^d) ≤
      3*n + 4 * (2*(n.log2+1)*2^d + 4 * scale d) := by
  rw [power_bits]
  linarith [deep_saving d n]

theorem seed_count (n d : ℕ) :
    Fintype.card (Fin (2^d) → Cube (powerSources d n).bits) =
      2^((powerSources d n).bits * 2^d) := by
  rw [Fintype.card_fun,cube_size,Fintype.card_fin,pow_mul]

theorem nexp_powering (d : ℕ) (NEXP fast : Set Language) (L : Language)
    (V : Verifier d (widthDeep d)) (hierarchy : L ∉ fast)
    (easy : NEXP ⊆ PolynomialMC d (widthDeep d) → Complete V L) (no : Sound V L)
    (clock : V.simulate (sampleTest (powerSources d)) ∈ fast) :
    ¬ NEXP ⊆ PolynomialMC d (widthDeep d) :=
  nexp_bridge NEXP fast L V (powerSources d) hierarchy easy no clock

end RhoFloor.Track74
