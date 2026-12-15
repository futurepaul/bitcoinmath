module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Recursive binary coordinates in power-of-two extension degrees

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Polynomial
variable {m : ℕ}

/-- The seed has no Artin–Schreier preimage. In the next quadratic
extension the new seed is the old seed times the new generator. -/
structure Stage (m : ℕ) where
  bits : GaloisField 2 m ≃ₗ[B] Cube m
  seed : GaloisField 2 m
  missing : ∀ x, x^2+x ≠ seed

def stageOne : Stage 1 where
  bits := (GaloisField.equivZmodP 2).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) B B).symm
  seed := 1
  missing x h := by
    have he := congrArg (GaloisField.equivZmodP 2) h
    rw [map_add,map_pow,map_one] at he
    exact (show ∀ z : B, z^2+z ≠ 1 by decide) _ he

theorem quadratic_pair (hm : 0 < m) (s : Stage m) :
    ∃ p : (GaloisField 2 m →+* GaloisField 2 (m+m)) × GaloisField 2 (m+m),
      p.2^2+p.2 = p.1 s.seed := by
  classical
  let K := GaloisField 2 m
  let L := GaloisField 2 (m+m)
  let f : K[X] := X^2+X+C s.seed
  have hd : f.natDegree = 2 := by
    rw [show f = _ from rfl,natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt
      (by simp),natDegree_X_pow]
  have hi : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro x hx
    have he : x^2+x+s.seed = 0 := by simpa [IsRoot,f] using hx
    exact s.missing x (CharTwo.add_eq_zero.mp he)
  let : Fact (Irreducible f) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let : Finite (AdjoinRoot f) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  have hc : Fintype.card (AdjoinRoot f) = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hi.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,hd,GaloisField.card 2 m hm.ne',
      GaloisField.card 2 (m+m) (by omega),sq,pow_add]
  let e := FiniteField.ringEquivOfCardEq hc
  refine ⟨(e.toRingHom.comp (AdjoinRoot.of f),e (AdjoinRoot.root f)),?_⟩
  have he := AdjoinRoot.eval₂_root f
  have he' : (AdjoinRoot.root f)^2 + AdjoinRoot.root f + AdjoinRoot.of f s.seed = 0 := by
    simpa [f] using he
  have hz := congrArg e he'
  rw [map_add,map_add,map_pow,map_zero] at hz
  exact CharTwo.add_eq_zero.mp hz

section
variable {K L : Type} [Field K] [Field L] [CharP L 2]
    [Algebra B K] [Algebra B L] (e : K →+* L) (z a : L)

def joinPair : K × K →ₗ[B] L where
  toFun p := e p.1 + e p.2 * z
  map_add' := by intro p q; simp [add_mul]; abel
  map_smul' := by intro b p; rcases bit b with rfl|rfl <;> simp

theorem join_inj {s : K} (hs : ∀ x, x^2+x ≠ s) (hz : z^2+z = e s) :
    Function.Injective (joinPair e z) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨x,y⟩ h
  change e x + e y*z = 0 at h
  by_cases hy : y = 0
  · subst y
    have hx : e x = 0 := by simpa using h
    exact Prod.ext (e.injective (hx.trans (map_zero e).symm)) rfl
  have he : e (x/y) = z := by
    rw [map_div₀,div_eq_iff (show e y ≠ 0 from fun h => hy (e.injective (h.trans (map_zero e).symm))),
      mul_comm z]
    exact CharTwo.add_eq_zero.mp h
  exact (hs (x/y) (e.injective (by rw [map_add,map_pow,he,hz]))).elim

/-- The bit-level multiplication rule depends only on the preceding
stage and its seed, independently of the representative root. -/
theorem join_mul {s : K} (hz : z^2+z = e s) (p q : K × K) :
    joinPair e z p * joinPair e z q =
      joinPair e z (p.1*q.1+p.2*q.2*s,p.1*q.2+p.2*q.1+p.2*q.2) := by
  have he : z^2 = e s + z := by rw [← hz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [joinPair,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul]
  calc
    _ = e p.1 * e q.1 + (e p.1*e q.2 + e p.2*e q.1)*z + e p.2*e q.2*z^2 := by ring
    _ = _ := by rw [he]; ring

theorem join_seed {s : K} (hz : z^2+z = e s) (p : K × K) :
    (joinPair e z p)^2 + joinPair e z p =
      joinPair e z (p.1^2+p.2^2*s+p.1,p.2^2+p.2) := by
  have he : z^2 = e s + z := by rw [← hz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [joinPair,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul,map_pow]
  rw [add_sq,show (2:L) = 0 by simpa using CharP.cast_eq_zero L 2,
    zero_mul,zero_mul,add_zero,mul_pow,he]
  ring

end

def Stage.next (s : Stage m) (hm : 0 < m) : Stage (m+m) := by
  let e := (quadratic_pair hm s).choose.1
  let z := (quadratic_pair hm s).choose.2
  have hz : z^2+z = e s.seed := (quadratic_pair hm s).choose_spec
  let h : (GaloisField 2 m × GaloisField 2 m) ≃ₗ[B] GaloisField 2 (m+m) :=
    LinearEquiv.ofInjectiveOfFinrankEq (joinPair e z) (join_inj _ _ s.missing hz)
      (by rw [Module.finrank_prod,GaloisField.finrank 2 hm.ne',GaloisField.finrank 2 (by omega)])
  let pair := (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) B B).symm.trans
    (LinearEquiv.funCongrLeft B B finSumFinEquiv.symm)
  refine ⟨(h.symm.trans (s.bits.prodCongr s.bits)).trans pair,h (0,s.seed),?_⟩
  intro x hx
  obtain ⟨p,rfl⟩ := h.surjective x
  have he := (join_seed e z hz p).symm.trans hx
  exact s.missing p.2 (congrArg Prod.snd (h.injective he))

def tower : (l : ℕ) → Stage (2^l)
  | 0 => stageOne
  | l+1 => by
    rw [pow_succ,mul_two]
    exact (tower l).next (by positivity)

end RhoFloor.Track67
