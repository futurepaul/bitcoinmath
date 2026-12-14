module

public import RhoFloor.Frontier.Track68Fourier

/-! Interpolation on regular cyclic orbits when 2 generates the units. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {p : ℕ} [NeZero p]

def regular (p : ℕ) [NeZero p] : Action (Cyc p) p where
  toFun g := (ZMod.finEquiv p).symm.toEquiv.permCongr (Equiv.addLeft g.toAdd)
  map_one' := by ext; simp [Equiv.permCongr_apply]
  map_mul' g h := by ext; simp [Equiv.permCongr_apply]

def atZ (x : Input p) (j : ZMod p) := x ((ZMod.finEquiv p).symm j)

theorem rotation (x : Input p) (a j : ZMod p) :
    atZ (turn (regular p) a x) j = atZ x (j-a) := by
  unfold turn move atZ
  apply congrArg x
  apply ((regular p) (Multiplicative.ofAdd a)).symm_apply_eq.mpr
  simp [regular, Equiv.permCongr_apply, sub_eq_neg_add]

def Normal (x : Input p) := (∑ k, x k) = 1 ∧ ∃ k, x k = 0

def rotations (x : Input p) : Matrix (Fin p) (ZMod p) Bit :=
  of fun i g => turn (regular p) g x i

section Convolution
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem double_sum (a : ι → ι → Bit) (h : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = ∑ i, a i i := by
  let b := fun z : ι × ι => if z.1 = z.2 then 0 else a z.1 z.2
  have hz : ∑ z, b z = 0 := by
    apply Finset.sum_involution (fun z _ => z.swap)
    · rintro ⟨i,j⟩ _
      change b (i,j) + b (j,i) = 0
      by_cases e : i = j
      · simp [b,e]
      simp [b,e,Ne.symm e,h i j,CharTwo.add_self_eq_zero]
    · rintro ⟨i,j⟩ _ hb eq
      exact hb (by simp [b, show j = i from congrArg Prod.fst eq])
    · simp
    · simp
  rw [Fintype.sum_prod_type] at hz
  have he : ∀ i j, a i j = b (i,j) + if j = i then a i i else 0 := by
    intro i j
    by_cases e : i = j
    · simp [e,b]
    · simp [e,Ne.symm e,b]
  calc
    _ = ∑ i, ∑ j, (b (i,j) + if j = i then a i i else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (fun j _ => he i j)
    _ = _ := by simp [Finset.sum_add_distrib,hz]

end Convolution

def Kills (x v : ZMod p → Bit) (a : ZMod p) :=
  ∀ k, ∑ j, x j * v (k - a*j) = 0

theorem double_kills {x v : ZMod p → Bit} {a : ZMod p} (h : Kills x v a) :
    Kills x v (a*2) := by
  intro k
  let b := fun i j => x i * (x j * v (k - a*i - a*j))
  have sym : ∀ i j, b i j = b j i := by
    intro i j
    unfold b
    rw [sub_right_comm, mul_left_comm]
  have he := double_sum b sym
  have hd : ∀ i, b i i = x i * v (k - a*2*i) := by
    intro i
    unfold b
    rw [show k - a*i - a*i = k - a*2*i by ring]
    rcases bit_cases (x i) with e | e <;> simp [e]
  simp only [hd] at he
  rw [← he]
  apply Finset.sum_eq_zero
  intro i _
  unfold b
  rw [← Finset.mul_sum, h, mul_zero]

variable [Fact p.Prime]

theorem no_kernel (gen : IsPrimitiveRoot (2 : ZMod p) (p-1))
    {x v : ZMod p → Bit} (ho : ∑ i, x i = 1) (hz : ∃ i, x i = 0)
    (h : Kills x v 1) : v = 0 := by
  have all : ∀ a : ZMod p, a ≠ 0 → Kills x v a := by
    intro a ha
    have : NeZero (p-1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
    obtain ⟨d,hd,rfl⟩ := gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    clear hd ha
    induction d with
    | zero => simpa
    | succ d ih =>
      rw [pow_succ]
      exact double_kills ih
  obtain ⟨j,hj⟩ := hz
  have const : ∀ k, v k = ∑ i, v i := by
    intro k
    let b := fun a : ZMod p => ∑ i, x i * v (k + a*j - a*i)
    have first : ∑ a, b a = v k := by
      rw [Fintype.sum_eq_single 0 (fun a ha => all a ha (k+a*j))]
      simp [← Finset.sum_mul, ho]
    rw [← first]
    unfold b
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, x i * ∑ l, v l := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : j = i
        · simp [← e,hj]
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv ((Equiv.mulRight₀ (j-i) (sub_ne_zero.mpr e)).trans
          (Equiv.addLeft k)) _ _ fun a => by simp; congr 1; ring
      _ = _ := by rw [← Finset.sum_mul, ho, one_mul]
  have e := h 0
  have hh : ∀ i, v (0-i) = ∑ j, v j := fun i => const _
  simp only [hh, ← Finset.sum_mul, ho, one_mul] at e
  funext k
  exact (const k).trans e

theorem rotations_bijective (gen : IsPrimitiveRoot (2 : ZMod p) (p-1)) (x : Input p)
    (hx : Normal x) : Function.Bijective (rotations x).mulVecLin := by
  have inj : Function.Injective (rotations x).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have odd : ∑ j, atZ x j = 1 := (Equiv.sum_comp (ZMod.finEquiv p).symm.toEquiv x).trans hx.1
    obtain ⟨i,hi⟩ := hx.2
    apply no_kernel gen odd ⟨ZMod.finEquiv p i, by simp [atZ,hi]⟩
    intro k
    have e := congrFun hv ((ZMod.finEquiv p).symm k)
    refine Eq.trans ?_ e
    apply Fintype.sum_equiv (Equiv.subLeft k)
    intro a
    change atZ x a * v (k - 1*a) = atZ (turn (regular p) (k-a) x) k * v (k-a)
    rw [rotation, one_mul, sub_sub_cancel]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [ZMod.card])).mp inj⟩

theorem generator101 : IsPrimitiveRoot (2 : ZMod 101) (101-1) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro q hq hdiv
  have hd : q ∣ 2^2 * 5^2 := hdiv
  rcases hq.dvd_mul.mp hd with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide

end RhoFloor.Track68
