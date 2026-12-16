module

public import RhoFloor.Frontier.Track100Existence
public import RhoFloor.Frontier.Track100Restricted
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

/-- The arithmetic choices, including maximality at 509 and minimality at
65537. Width 510 still satisfies the size inequality but is composite. -/
theorem finite_parameters :
    2^24 < (33358410 : ℕ) ∧ (33358410 : ℕ) ≤ 2^25 ∧ 3*25 = (75 : ℕ) ∧
    33358410 - 75 - 2 = (33358333 : ℕ) ∧ Nat.Prime 509 ∧ Nat.Prime 65537 ∧
    (2*509)^5 ≤ (33358333 : ℕ)^2 ∧
    (∀ R : ℕ, R.Prime → (2*R)^5 ≤ 33358333^2 → R ≤ 509) ∧
    509*65537 = (33358333 : ℕ) ∧
    (33358333+509-1)/509 = (65537 : ℕ) ∧ Odd (65537 : ℕ) ∧
    31^2 < (2*509 : ℕ) ∧ (2*509 : ℕ) ≤ 32^2 ∧ 2 ≤ (32 : ℕ) ∧
    32+(509-1+32-1)/32 = (48 : ℕ) ∧ (48 : ℕ) < 509 ∧
    509-1 ≤ (32 : ℕ)*(48-32) ∧ (65537+32-1)/32 + 4*509 = (4085 : ℕ) ∧
    (4085 : ℕ) < 65537 ∧ 48*65537+(509-48)*4085+1 = (5028962 : ℕ) ∧
    (5028962 : ℕ) < 33358333 ∧
    (48-1)*65537+(509-48)*4085 < (5028962 : ℕ)-65537 ∧
    (65537+32-1)/32 + 1 ≤ (4085 : ℕ)-(4*509-2)+1 ∧
    (65537 : ℕ) ≤ 32*((65537+32-1)/32+1)-(32-1) := by
  refine ⟨by decide,by decide,rfl,rfl,by norm_num,by norm_num,by decide,?_,by decide,
    by decide,⟨32768,rfl⟩,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  intro R hp hr
  by_contra! gt
  have lo : 511 ≤ R := by
    have ne : R ≠ 510 := by rintro rfl; norm_num at hp
    omega
  exact (show (33358333 : ℕ)^2 < (2*511)^5 by decide).not_ge
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 lo) 5).trans hr)

theorem finite_arithmetic :
    33358333-5028962+(33358333+1)/2 = (45008538 : ℕ) ∧
    33358410-1+45008538 = (78366947 : ℕ) ∧
    3*78366947-7*33358410 = (1591971 : ℕ) ∧
    78366947-7*33358410/3 = (530657 : ℕ) := by decide

/-- Coefficient modulo 509. The three independent residues are the factorial,
the Vandermonde product and the product of the individual factorials. -/
theorem finite_coefficient :
    let e := exponent 509 32
    Nat.factorial 508 % 509 = 508 ∧
    (∏ j ∈ Finset.range 32, ∏ i ∈ Finset.range j, (e j-e i)) % 509 = 50 ∧
    (∏ i ∈ Finset.range 32, Nat.factorial (e i)) % 509 = 440 ∧
    508*50 % 509 = (104*440 : ℕ) % 509 ∧ Nat.Coprime 440 509 := by
  decide +kernel

private theorem lift_count (m k : ℕ) (hk : k ≤ m) (h : 51 ≤ k-1)
    (sz : m*m+m+m+1 < 2^51) : ∃ f : Word (Cube m), directional k f :=
  directional_exists m k hk (sz.trans_le (Nat.pow_le_pow_right (by decide) h))

theorem finite_directional : ∃ f : Word (Cube 33358333), directional 5028962 f :=
  lift_count _ _ (by decide) (by decide) (by decide)

/-- An actual permutation and a clean implementation exist at this width.
The predicate for this existence theorem is obtained by counting. -/
theorem finite_clean :
    ∃ P : Equiv.Perm (Cube 33358410), Function.Involutive P ∧ Equiv.Perm.sign P = 1 ∧
      78366947 ≤ MC P ∧ MC P ≤ Tclean P ∧
      1591971 ≤ 3*Tclean P - 7*33358410 ∧
      530657 ≤ Tclean P - 7*33358410/3 ∧
      ∃ C : CleanToffoliCircuit 33358410, C.computes P ∧ C.toffolis = Tclean P := by
  obtain ⟨f,hf⟩ := finite_directional
  obtain ⟨P,inv,sign,_,mc,tc⟩ := uniform_bound f (by decide : 33358410 ≤ 2^25)
    (by decide) (by decide) (by decide) hf
  change 78366947 ≤ MC P at mc
  exact ⟨P,inv,sign,mc,tc,by omega,by omega,Tclean_spec P⟩

theorem loss_bound (N r m k T : ℕ) (size : N = r+m+2)
    (lb : N-1+(m-k+(m+1)/2) ≤ T) :
    5*N ≤ 2*T + 2*k + 3*r + 8 := by omega

theorem fifths (x R H p B₀ k : ℕ) (hx : 1 ≤ x) (hr : R ≤ x^2)
    (hh : H ≤ 4*x) (hp : p ≤ 8*x^3) (hb : B₀ ≤ 12*x^2)
    (hk : k = H*p+(R-H)*B₀+1) : k ≤ 45*x^4 := by
  have a := Nat.mul_le_mul hh hp
  have b := Nat.mul_le_mul ((Nat.sub_le R H).trans hr) hb
  have c : 1 ≤ x^4 := by simpa using Nat.pow_le_pow_left hx 4
  nlinarith

end RhoFloor.Track100
