module

public import RhoFloor.Frontier.Track89Radius

@[expose] public section
namespace RhoFloor.Track89
open Matrix
open scoped Matrix
noncomputable section

abbrev Rect (n r : ℕ) := Matrix (Fin n) (Fin r) Bit
abbrev Input (n r : ℕ) := Rect n r × Rect r n

variable {n r : ℕ}

def beta (x y : Input n r) := x.1 * y.2 + y.1 * x.2

def Adjoints (A B : Input n r → Input n r) := ∀ x y, beta (A x) y = beta x (B y)

theorem beta_comm (x y : Input n r) : beta x y = beta y x := add_comm _ _

theorem beta_radical (hn : 0 < n) (x : Input n r) (h : ∀ y, beta x y = 0) : x = 0 := by
  let l : Fin n := ⟨0,hn⟩
  apply Prod.ext
  · ext i k
    have e := congrArg (fun M : Rect n n => M i l) (h (0,single k l 1))
    simpa only [Prod.fst_zero,beta,Matrix.zero_mul,add_zero,mul_single_apply_same,mul_one,Matrix.zero_apply] using e
  · ext k j
    have e := congrArg (fun M : Rect n n => M l j) (h (single l k 1,0))
    simpa only [Prod.snd_zero,beta,Matrix.mul_zero,zero_add,single_mul_apply_same,one_mul,Matrix.zero_apply] using e

private theorem no_cross (hn : 2 ≤ n) {A B : Input n r → Input n r} (h : Adjoints A B) :
    (∀ Q, (B (0,Q)).1 = 0) ∧ (∀ P, (B (P,0)).2 = 0) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · have e (P Q : Rect r n) : (A (0,P)).1 * Q = (B (0,Q)).1 * P := by
      simpa only [beta,Matrix.zero_mul,add_zero,zero_add] using h (0,P) (0,Q)
    have hh (k : Fin r) (j : Fin n) : (A (0,single k j 1)).1 = 0 := by
      ext i d
      obtain ⟨l,hl⟩ := exists_ne j
      have w := congrArg (fun M : Rect n n => M i l) (e (single k j 1) (single d l 1))
      simpa only [mul_single_apply_same,mul_one,mul_single_apply_of_ne _ _ _ _ _ hl,Matrix.zero_apply] using w
    intro Q
    ext i k
    have w := congrArg (fun M : Rect n n => M i i) (e (single k i 1) Q)
    simpa only [hh,Matrix.zero_mul,Matrix.zero_apply,mul_single_apply_same,mul_one] using w.symm
  have e (P Q : Rect n r) : Q * (A (P,0)).2 = P * (B (Q,0)).2 := by
    simpa only [beta,Matrix.mul_zero,zero_add,add_zero] using h (P,0) (Q,0)
  have hh (k : Fin r) (j : Fin n) : (A (single j k 1,0)).2 = 0 := by
    ext d i
    obtain ⟨l,hl⟩ := exists_ne j
    have w := congrArg (fun M : Rect n n => M l i) (e (single j k 1) (single l d 1))
    simpa only [single_mul_apply_same,one_mul,single_mul_apply_of_ne _ _ _ _ _ hl,Matrix.zero_apply] using w
  intro Q
  ext k i
  have w := congrArg (fun M : Rect n n => M i i) (e (single i k 1) Q)
  simpa only [hh,Matrix.mul_zero,Matrix.zero_apply,single_mul_apply_same,one_mul] using w.symm

private theorem multiplier (hn : 2 ≤ n) {A B : Input n r → Input n r} (h : Adjoints A B)
    (h' : Adjoints B A) :
    ∃ H : Rect r r, (∀ x, (A x).1 = x.1 * H) ∧ (∀ y, (B y).2 = H * y.2) := by
  let l : Fin n := ⟨0,by omega⟩
  let H : Rect r r := of fun k d => (B (0,single d l 1)).2 k l
  have ha (x : Input n r) : (A x).1 = x.1 * H := by
    ext i d
    have e := congrArg (fun M : Rect n n => M i l) (h x (0,single d l 1))
    simp only [beta,(no_cross hn h).1,Matrix.zero_mul,add_zero,mul_single_apply_same,mul_one] at e
    rw [e,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  refine ⟨H,ha,fun y => ?_⟩
  ext k j
  have e := congrArg (fun M : Rect n n => M l j) (h (single l k 1,0) y)
  simpa only [beta,ha,(no_cross hn h').2,Matrix.mul_zero,add_zero,Matrix.mul_assoc,
    single_mul_apply_same,one_mul] using e.symm

theorem adjoint_iff (hn : 2 ≤ n) (A B : Input n r → Input n r) :
    Adjoints A B ↔ ∃ H K : Rect r r,
      (∀ x, A x = (x.1*H,K*x.2)) ∧ (∀ y, B y = (y.1*K,H*y.2)) := by
  constructor
  · intro h
    have h' : Adjoints B A := fun x y => by rw [beta_comm,← h y x, beta_comm]
    obtain ⟨H,h₁,h₂⟩ := multiplier hn h h'
    obtain ⟨K,h₃,h₄⟩ := multiplier hn h' h
    exact ⟨H,K,fun x => Prod.ext (h₁ x) (h₄ x),fun y => Prod.ext (h₃ y) (h₂ y)⟩
  rintro ⟨H,K,ha,hb⟩ x y
  simp only [ha,hb,beta,Matrix.mul_assoc]

def polar {X Y : Type} [Add X] [AddCommGroup Y] (q : X → Y) (x y : X) :=
  q (x+y) - q x - q y

def scrambled (L : Input n r ≃ₗ[Bit] Input n r) (T : Rect n n ≃ₗ[Bit] Rect n n)
    (x : Input n r) := T ((L x).1 * (L x).2)

theorem polar_scramble (L : Input n r ≃ₗ[Bit] Input n r) (T : Rect n n ≃ₗ[Bit] Rect n n)
    (x y : Input n r) : polar (scrambled L T) x y = T (beta (L x) (L y)) := by
  simp only [polar,scrambled,map_add,Prod.fst_add,Prod.snd_add,Matrix.add_mul,Matrix.mul_add,beta]
  abel

theorem scramble_adjoints (hn : 2 ≤ n) (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (A B : Input n r → Input n r) :
    (∀ x y, polar (scrambled L T) (A x) y = polar (scrambled L T) x (B y)) ↔
    ∃ H K : Rect r r, (∀ x, L (A x) = ((L x).1*H,K*(L x).2)) ∧
      (∀ y, L (B y) = ((L y).1*K,H*(L y).2)) := by
  simp only [polar_scramble,T.injective.eq_iff]
  have hh := adjoint_iff hn (fun x => L (A (L.symm x))) (fun x => L (B (L.symm x)))
  unfold Adjoints at hh
  constructor
  · intro h
    obtain ⟨H,K,ha,hb⟩ := hh.mp (fun x y => by simpa using h (L.symm x) (L.symm y))
    exact ⟨H,K,fun x => by simpa using ha (L x),fun y => by simpa using hb (L y)⟩
  rintro ⟨H,K,ha,hb⟩ x y
  simp only [ha,hb,beta,Matrix.mul_assoc]
