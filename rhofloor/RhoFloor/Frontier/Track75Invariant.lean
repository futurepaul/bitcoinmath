import RhoFloor.Frontier.Track75Contraction

/-! Determinant weight of each mode and the four explicit graphs. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open Equiv Matrix Finset
variable {R S : Type} [CommRing R]

def act (g : Matrix V V R) (U : Family S R) : Family S R :=
  fun s => g.mulVec (U s)

theorem act_brackets (B : Blocks) (U : Family S R) (c : E → S) (g : Matrix V V R) :
    brackets B (act g U) c = g.det^5 * brackets B U c := by
  have h (i : Fin 5) : blockMatrix B (act g U) c i = g * blockMatrix B U c i := by
    ext j k
    rfl
  simp only [brackets,h,det_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem invariant_family [Fintype S] (H : Graph) (U W Z : Family S R)
    (g h k : Matrix V V R) :
    contract H (assemble (act g U) (act h W) (act k Z)) =
    (g.det*h.det*k.det)^5 * contract H (assemble U W Z) := by
  rw [coloring,coloring,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [act_brackets]
  ring

def transform (g h k : Matrix V V R) (T : Tensor R) : Tensor R :=
  fun x => ∑ y : Index, T y * g x.1 y.1 * h x.2.1 y.2.1 * k x.2.2 y.2.2

private def fst (T : Tensor R) : Family Index R := fun i => Pi.single i.1 (T i)
private def snd : Family Index R := fun i => Pi.single i.2.1 1
private def thd : Family Index R := fun i => Pi.single i.2.2 1

theorem transform_eq (g h k : Matrix V V R) (T : Tensor R) :
    transform g h k T = assemble (act g (fst T)) (act h snd) (act k thd) := by
  funext x
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [act,fst,snd,thd,Matrix.mulVec_single,mul_comm (T _)]

theorem transform_one (T : Tensor R) : transform 1 1 1 T = T := by
  funext ⟨a,b,c⟩
  simp [transform,Fintype.sum_prod_type,Matrix.one_apply]

theorem sl_invariant (H : Graph) (g h k : Matrix V V R)
    (hg : g.det = 1) (hh : h.det = 1) (hk : k.det = 1) (T : Tensor R) :
    contract H (transform g h k T) = contract H T := by
  have e := transform_one T
  rw [transform_eq] at e
  have act_one (U : Family Index R) : act 1 U = U := by funext s; exact Matrix.one_mulVec _
  rw [act_one,act_one,act_one] at e
  rw [transform_eq,invariant_family,hg,hh,hk,one_mul,one_mul,one_pow,one_mul]
  exact congrArg _ e

def p23 : Perm (Fin 5) :=
  ⟨![1,0,3,4,2],![1,0,4,2,3],by intro i; revert i; decide,by intro i; revert i; decide⟩

def p5 : Perm (Fin 5) :=
  ⟨![1,2,3,4,0],![4,0,1,2,3],by intro i; revert i; decide,by intro i; revert i; decide⟩

def p32 : Perm (Fin 5) :=
  ⟨![1,2,0,4,3],![2,0,1,4,3],by intro i; revert i; decide,by intro i; revert i; decide⟩

def shift (p : Perm (Fin 5)) : Blocks where
  toFun e := (if e.2.val < 2 then e.1 else p e.1,e.2)
  invFun e := (if e.2.val < 2 then e.1 else p.symm e.1,e.2)
  left_inv := by rintro ⟨i,j⟩; by_cases h : j.val < 2 <;> simp [h]
  right_inv := by rintro ⟨i,j⟩; by_cases h : j.val < 2 <;> simp [h]

def ladder (p q : Perm (Fin 5)) : Graph :=
  ⟨1,shift p, (shift q).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 1 2))⟩

def H₁ := ladder p23 p23
def H₂ := ladder p5 p5
def H₃ := ladder p23 p5
def H₄ := ladder p23 p32

def combine (a b c d : R) := -175*a - 1440*b + 3540*c + 228*d

def p20 (T : Tensor R) :=
  combine (contract H₁ T) (contract H₂ T) (contract H₃ T) (contract H₄ T)

theorem p20_invariant (g h k : Matrix V V R) (hg : g.det = 1)
    (hh : h.det = 1) (hk : k.det = 1) (T : Tensor R) :
    p20 (transform g h k T) = p20 T := by
  simp only [p20,sl_invariant _ g h k hg hh hk]

theorem primitive : Nat.gcd (Nat.gcd (Nat.gcd 175 1440) 3540) 228 = 1 := by decide

theorem p20_polynomial (T : Tensor R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) T
      (p20 (MvPolynomial.X : Tensor (MvPolynomial Index ℤ))) = p20 T := by
  have e (H : Graph) : MvPolynomial.eval₂Hom (Int.castRingHom R) T
      (contract H (MvPolynomial.X : Tensor (MvPolynomial Index ℤ))) = contract H T :=
    eval_polynomial H T
  simp only [p20,combine,map_add,map_sub,map_mul,map_neg,map_ofNat,e]

theorem p20_degree : (p20 (MvPolynomial.X : Tensor (MvPolynomial Index ℤ))).IsHomogeneous 20 := by
  have h (H : Graph) (x : ℤ) : (MvPolynomial.C x * polynomial H).IsHomogeneous 20 :=
    (degree_twenty H).C_mul x
  simpa [polynomial,p20,combine] using
    (((h H₁ (-175)).sub (h H₂ 1440)).add (h H₃ 3540)).add (h H₄ 228)

end RhoFloor.Track75.Hyper
