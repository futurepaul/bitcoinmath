module

public import RhoFloor.Frontier.Track100Polynomial
public import RhoFloor.Frontier.Track100Finite

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
variable {m k R H t : ℕ} {K : Type} [Field K] [Algebra B K] [FiniteDimensional B K]



theorem pack_blocks (room : m ≤ R*finrank B K) :
    ∃ E : Cube m →ₗ[B] (Fin R → K), Function.Injective E := by
  let e := finBasis B (Fin R → K)
  have n : m ≤ finrank B (Fin R → K) := by simpa [Module.finrank_pi_fintype] using room
  let v := e ∘ Fin.castLEEmb n
  have hi : LinearIndependent B v := e.linearIndependent.comp _ (Fin.castLEEmb n).injective
  let U := span B (Set.range v)
  have d : finrank B (Cube m) = finrank B U := by
    rw [finrank_span_eq_card hi,Fintype.card_fin]
    simp [Cube,Word]
  let L := LinearEquiv.ofFinrankEq _ _ d
  exact ⟨U.subtype.comp L.toLinearMap,U.subtype_injective.comp L.injective⟩

theorem uniform_polynomial [Fact R.Prime] {p n l : ℕ}
    (prime : p.Prime) (odd : Odd p) (fit : m ≤ R*p)
    (cost : (p+t-1)/t+4*R ≤ p) (ht : 0 < t) (htH : t ≤ H) (hH : H < R)
    (room : R-1 ≤ t*(H-t)) (hk : k = H*p+(R-H)*((p+t-1)/t+4*R)+1)
    (bits : n ≤ 2^l) (space : 3*l+m+2 ≤ n) (hm : 0 < m) (small : k ≤ m) :
    let L := GaloisField 2 p
    ∃ E : Cube m →ₗ[B] (Fin R → L), Function.Injective E ∧
    let f := fun x => Algebra.trace B L (directionalPolynomial t (E x))
    directional k f ∧
    ∃ P : Equiv.Perm (Cube n), Function.Involutive P ∧ Equiv.Perm.sign P = 1 ∧
      sections P f ∧ n-1+(m-k+(m+1)/2) ≤ MC P ∧ MC P ≤ Tclean P := by
  intro L
  have dim : finrank B L = p := GaloisField.finrank _ prime.ne_zero
  have one : Algebra.trace B L 1 = 1 := by
    have e := Algebra.trace_algebraMap (R := B) (S := L) 1
    rw [map_one,dim] at e
    apply e.trans
    obtain ⟨d,hd⟩ := odd
    rw [hd,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,show (↑(2:ℕ) : B) = 0 by decide]
    simp
  obtain ⟨E,inj⟩ := pack_blocks (K := L) (R := R) (m := m) (by rwa [dim])
  have hard := explicit_directional E inj dim prime cost ht htH hH room hk (Algebra.trace B L) one
  exact ⟨E,inj,hard,uniform_bound _ bits space hm small hard⟩

theorem finite_polynomial :
    let L := GaloisField 2 65537
    ∃ E : Cube 33358333 →ₗ[B] (Fin 509 → L), Function.Injective E ∧
    let f := fun x => Algebra.trace B L (directionalPolynomial 32 (E x))
    directional 5028962 f ∧
    ∃ P : Equiv.Perm (Cube 33358410), Function.Involutive P ∧ Equiv.Perm.sign P = 1 ∧
      sections P f ∧ 78366947 ≤ MC P ∧ MC P ≤ Tclean P ∧
      1591971 ≤ 3*Tclean P - 7*33358410 ∧ 530657 ≤ Tclean P - 7*33358410/3 := by
  let _ : Fact (Nat.Prime 509) := ⟨by norm_num⟩
  obtain ⟨E,inj,hard,P,inv,sign,sec,mc,tc⟩ := uniform_polynomial
    (R := 509) (p := 65537) (t := 32) (H := 48) (k := 5028962) (m := 33358333)
    (n := 33358410) (l := 25) (by norm_num) ⟨32768,rfl⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change 78366947 ≤ MC P at mc
  exact ⟨E,inj,hard,P,inv,sign,sec,mc,tc,by omega,by omega⟩

end RhoFloor.Track100
