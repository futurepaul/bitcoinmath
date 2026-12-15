module

public import RhoFloor.Frontier.Track74Viola
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open scoped BigOperators Polynomial
open Polynomial
variable {n : ℕ} {K : Type} [Field K]

theorem coordinates {p : Cube n → F} (hp : ∀ x y, p (x+y) = p x + p y) (hn : p ≠ 0) :
    ∃ t : Finset (Fin n), t.Nonempty ∧ ∀ x, p x = ∑ i ∈ t, x i := by
  let f := AddMonoidHom.mk' p hp
  let t := univ.filter (fun i => f (Pi.single i 1) = 1)
  have he (x : Cube n) : p x = ∑ i ∈ t, x i := by
    change f x = _
    calc
      _ = f (∑ i, Pi.single i (x i) : Cube n) := by rw [univ_sum_single]
      _ = _ := by
        rw [map_sum,sum_filter]
        apply sum_congr rfl
        intro i _
        rcases bit (x i) with h|h
        · simp [h]
        · rcases bit (f (Pi.single i 1)) with h'|h' <;> simp [h,h']
  refine ⟨t,?_,he⟩
  by_contra! ht
  exact hn (funext fun x => by simpa [ht] using he x)

def testPoly (K : Type) [Field K] (t : Finset (Fin n)) : K[X] := ∑ i ∈ t, X^i.val

theorem test_roots [Fintype K] [DecidableEq K] {t : Finset (Fin n)} (ht : t.Nonempty) :
    (univ.filter fun x : K => (testPoly K t).eval x = 0).card ≤ n := by
  obtain ⟨i,hi⟩ := ht
  have hn : testPoly K t ≠ 0 := by
    intro hz
    have he := congrArg (fun f : K[X] => f.coeff i.val) hz
    simp [testPoly,coeff_X_pow,Fin.val_inj,hi] at he
  have hs : (univ.filter fun x : K => (testPoly K t).eval x = 0) ⊆
      (testPoly K t).roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (mem_filter.mp hx).2)
  refine (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ?_))
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [natDegree_X_pow]; exact j.isLt.le

def powering (n : ℕ) (φ : K →+ F) (s : K × K) : Cube n :=
  fun i => φ (s.2 * s.1^i.val)

theorem powering_mean [Fintype K] [DecidableEq K] (φ : K →+ F) {b : K} (hb : φ b = 1)
    (t : Finset (Fin n)) (x : K) :
    (𝔼 y, sign (∑ i ∈ t, powering n φ (x,y) i)) =
      if (testPoly K t).eval x = 0 then 1 else 0 := by
  have e (y) : ∑ i ∈ t, powering n φ (x,y) i = φ (y * (testPoly K t).eval x) := by
    simp [testPoly,eval_finsetSum,mul_sum,powering,map_sum]
  simp_rw [e]
  generalize (testPoly K t).eval x = a
  split
  next h => simp [h]
  next h =>
    have he : (𝔼 y, sign (φ ((y+b/a)*a))) = 𝔼 y, sign (φ (y*a)) :=
      Fintype.expect_equiv (Equiv.addRight (b/a)) _ _ fun _ => rfl
    simp only [add_mul,div_mul_cancel₀ _ h,map_add,hb,sign_add,sign_one,← expect_mul] at he
    linarith

theorem powering_biased [Fintype K] (φ : K →+ F) {b : K} (hb : φ b = 1) (n : ℕ) :
    Biased (powering n φ) (n / (Fintype.card K : ℝ)) := by
  classical
  intro p hp hn
  obtain ⟨t,ht,h⟩ := coordinates hp hn
  rw [product_mean]
  simp_rw [h, powering_mean φ hb t]
  rw [expect_eq_sum_div_card, sum_boole,card_univ,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast test_roots (K := K) ht) (by positivity)

/-- Two k-bit strings index the two field elements. -/
theorem small_bias (n k : ℕ) (hk : 0 < k) :
    ∃ X : Cube (2*k) → Cube n, Biased X (n / (2:ℝ)^k) := by
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk.ne'
  let e : Cube (2*k) ≃ K × K := Fintype.equivOfCardEq (by
    rw [cube_size,Fintype.card_prod,hcard,two_mul,pow_add])
  let B := Module.finBasis F K
  let i : Fin (Module.finrank F K) := ⟨0, by rw [GaloisField.finrank 2 hk.ne']; exact hk⟩
  let φ := (B.coord i).toAddMonoidHom
  have hb : φ (B i) = 1 := by simp [φ,Module.Basis.coord_apply]
  refine ⟨powering n φ ∘ e, ?_⟩
  intro p hp hn
  have h := powering_biased φ hb n p hp hn
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
  simp only [Function.comp_apply]
  rw [Fintype.expect_equiv e _ (fun s => sign (p (powering n φ s))) (fun _ => rfl)]
  exact h

end RhoFloor.Track74
