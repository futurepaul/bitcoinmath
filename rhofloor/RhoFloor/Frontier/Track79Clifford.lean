module

public import RhoFloor.Frontier.Track79Magic
public import RhoFloor.Frontier.Track79Pauli

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Jump
open Games
abbrev X := Q × Q
abbrev Six := X × Q
def prod (x : Q) := x.1*x.2
def liftPair (x : X) : Q := (prod x.1,prod x.2)
def f3 (p : Six) := prod (liftPair p.1 + p.2)
def doubleCCZ (p : Six) := pairing (liftPair p.1) p.2

theorem hadamard (x y : Q) :
    phase (prod y) * (∑ z : Q, phase (prod (x+z)) * phase (pairing z y)) / 2 =
      phase (pairing x y) := by
  revert x y
  decide +kernel

def czHH (v : Six → ℝ) (p : Six) :=
  (phase (prod p.2) : ℝ) * (∑ z : Q, v (p.1,z) * phase (pairing z p.2)) / 2

theorem clifford_jump : czHH (phaseState f3) = phaseState doubleCCZ := by
  funext p
  have h := congrArg (Rat.cast (K := ℝ)) (hadamard (liftPair p.1) p.2)
  push_cast at h
  unfold czHH phaseState f3 doubleCCZ
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [← h]
  ring

def dot (b : Q) : D Q where
  toFun := pairing b
  map_add' x y := by simp [pairing,mul_add]; ring
  map_smul' c x := by simp [pairing]; ring

def dotEquiv : Q ≃ D Q := Equiv.ofBijective dot (by
  apply (Fintype.bijective_iff_injective_and_card dot).mpr
  refine ⟨?_,dual_card.symm⟩
  intro a b e
  have h (x : Q) : pairing a x = pairing b x := DFunLike.congr_fun e x
  exact Prod.ext (by simpa [pairing] using h (1,0)) (by simpa [pairing] using h (0,1)))

def twist (p : Q × Q) : Q × Q := (p.2,p.1+p.2.swap)
def permute : Q × Q ≃ Q × Q where
  toFun := twist
  invFun p := (p.2+p.1.swap,p.1)
  left_inv _ := by simp [twist,cancel₂]
  right_inv _ := by simp [twist,cancel₂]

def linearAvg (v : Q) := avg fun z => phase (pairing v z)
theorem linear_eq (v : Q) : linearAvg v = linearAvg v.swap := by revert v; decide +kernel

theorem zero_or (u v : Q) (h : u ≠ v) : linearAvg (u+v) = 0 := by
  revert u v
  decide +kernel

theorem local_fourier (x y a b : Q) :
    (avg fun z => phase (prod (y+(z+a)) + prod (x+z) + pairing b z)) =
    phase (pairing a b + prod b) *
      (avg fun z => phase (pairing y (z+b) + pairing x z + pairing (a+b.swap) z)) := by
  have e (z : Q) : prod (y+(z+a)) + prod (x+z) + pairing b z =
      prod (y+a)+prod x + pairing ((y+x+a).swap+b) z := by
    simp [prod,pairing]
    ring_nf
    simp [show (2 : Bit) = 0 by decide]
  have e' (z : Q) : pairing y (z+b) + pairing x z + pairing (a+b.swap) z =
      pairing y b + pairing (y+x+a+b.swap) z := by simp [pairing]; ring
  simp only [e,e',phase_add,mean_left]
  change _ * linearAvg _ = _ * (_ * linearAvg _)
  rw [linear_eq ((y+x+a).swap+b)]
  by_cases h : y+x+a = b.swap
  · have hy : y = b.swap+a+x := by rw [← h,cancel₂,cancel₂]
    have he : prod (y+a)+prod x = pairing a b + prod b + pairing y b := by
      rw [hy]; simp [prod,pairing]; ring_nf; simp [show (2 : Bit) = 0 by decide,show (3 : Bit) = 1 by decide,show (4 : Bit) = 0 by decide]
    rw [← phase_add,he,phase_add,phase_add,← mul_assoc]
    rfl
  · simp [zero_or _ _ h]

def freq (m : D X) (b : Q) := m.coprod (dot b)

theorem signed_permutation (s : X) (m : D X) (a b : Q) :
    Xi f3 ((s,a),freq m b) =
      phase (pairing a b + prod b) * Xi doubleCCZ ((s,b),freq m (a+b.swap)) := by
  unfold Xi corr
  rw [mean_prod,mean_prod (X := X) (Y := Q) (fun x =>
    phase (test doubleCCZ ((s,b),freq m (a+b.swap)) x)),← mean_left]
  apply congrArg avg
  funext x
  have e (p q r v : Bit) : phase (p+q+(r+v)) = phase (p+q+v)*phase r := by
    rw [← phase_add]; congr 1; ac_rfl
  simp only [test,diff_val,f3,doubleCCZ,freq,LinearMap.coprod_apply,Prod.fst_add,
    Prod.snd_add,show ∀ b x, dot b x = pairing b x from fun _ _ => rfl,e,avg_mul]
  rw [local_fourier,mul_assoc]

def coordinates : ((X × D X) × (Q × Q)) ≃ P Six :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) dotEquiv)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Module.dualProdDualEquivDual Bit X Q).toEquiv))

theorem fourth_perm : fourth f3 = fourth doubleCCZ := by
  have h (f : BoolFn Six) : fourth f = (∑ p : P Six, Xi f p ^ 4) / Fintype.card Six := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h,h]
  congr 1
  rw [← Equiv.sum_comp coordinates,← Equiv.sum_comp coordinates (fun p => Xi doubleCCZ p ^ 4)]
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) permute)
  rintro ⟨⟨s,m⟩,a,b⟩
  change Xi f3 ((s,a),freq m b) ^ 4 = Xi doubleCCZ ((s,b),freq m (a+b.swap)) ^ 4
  rw [signed_permutation,mul_pow,show 4 = 2*2 by decide,pow_mul,sign_sq,one_pow,one_mul,pow_mul]

end Jump

end
end RhoFloor.Track79
