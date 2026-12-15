module

public import RhoFloor.Frontier.Track86Pass

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {ι X J : Type} [Fintype ι]

def dom (a : ℚ) (u v : Vec ι) : Mat ι :=
  (a/2) • vecMulVec u u + (1/(2*a)) • vecMulVec v v

def cross (u v : Vec ι) : Mat ι :=
  (1/2 : ℚ) • (vecMulVec u v + vecMulVec v u)

def energyAt (a t : ℚ) := a/2 + t^2/(2*a)

private theorem outer (u v x y : Vec ι) :
    x ⬝ᵥ vecMulVec u v *ᵥ y = (u ⬝ᵥ x)*(v ⬝ᵥ y) := by
  rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm x,mul_comm]

theorem pair_eval (a : ℚ) (u v x : Vec ι) :
    x ⬝ᵥ dom a u v *ᵥ x = a/2*(u ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2/(2*a) ∧
    x ⬝ᵥ cross u v *ᵥ x = (u ⬝ᵥ x)*(v ⬝ᵥ x) := by
  simp only [cross,dom,smul_mulVec,add_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,outer]
  constructor <;> ring

theorem pair_major {a : ℚ} (ha : 0 < a) (u v : Vec ι) :
    Major (dom a u v) (cross u v) := by
  have hp (x : Vec ι) : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  have he : (vecMulVec u v + vecMulVec v u).IsHermitian := by
    simp [IsHermitian,conjTranspose_eq_transpose_of_trivial,add_comm]
  refine ⟨((hp u).smul (by positivity : 0 ≤ a/2)).add
    ((hp v).smul (by positivity : 0 ≤ 1/(2*a))), he.smul (star_trivial _), fun x y => ?_⟩
  rw [(pair_eval a u v x).1,(pair_eval a u v y).1]
  simp only [cross,smul_mulVec,add_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,outer]
  field_simp
  linarith only [sq_nonneg (a*(u ⬝ᵥ x) - v ⬝ᵥ y),sq_nonneg (a*(u ⬝ᵥ y) - v ⬝ᵥ x)]

def Covers (w : Rate) (a T : ℚ) :=
  0 < a ∧ 0 < w.u ∧ 1 < T ∧ Envelope w (energyAt a 1) 1 ∧ Envelope w (energyAt a T) T

theorem convex_pair {w : Rate} {a T t : ℚ} (h : Covers w a T) (ht : 1 ≤ t) (ht' : t ≤ T) :
    Envelope w (energyAt a t) t := by
  obtain ⟨ha,hu,hT,h1,h2⟩ := h
  intro P q hq hp
  have hc := (rounded hq hp).1
  have h3 : (T-1)*energyAt a t ≤ (T-t)*energyAt a 1 + (t-1)*energyAt a T := by
    unfold energyAt
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hT.le)
      (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'))]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hT)
  linarith only [mul_le_mul_of_nonneg_left (h1 P q hq hp) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (h2 P q hq hp) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left h3 (add_nonneg hu.le hc)]

def Signal (z : X → Vec ι) (G : X → Bool → Prop) (T : ℚ) :=
  ∃ u v : Vec ι, ∀ x b, G x b → (u ⬝ᵥ z x)^2 = 1 ∧
    1 ≤ sign b * ((u ⬝ᵥ z x)*(v ⬝ᵥ z x)) ∧ sign b * ((u ⬝ᵥ z x)*(v ⬝ᵥ z x)) ≤ T

theorem signals [Fintype J] (z : X → Vec ι) (hz : ∀ x, z x ⬝ᵥ z x = Fintype.card ι)
    (G : X → J → Bool → Prop) (w : Rate) (hu : 0 < w.u) (hm : 0 ≤ w.m)
    (hn : w.m * (Fintype.card ι / w.u) < Fintype.card J * w.h)
    (hg : ∀ i, ∃ a T, Covers w a T ∧ Signal z (fun x => G x i) T) :
    ∃ y : J → Bool, ∀ x, ¬∀ i, G x i (y i) := by
  classical
  choose a T hc hs using hg
  unfold Signal at hs
  choose u v hv using hs
  refine blocks _ _ w (fun i => pair_major (hc i).1 (u i) (v i)) hu hm hn z hz G ?_
  intro x i b h
  obtain ⟨hx,h1,h2⟩ := hv i x b h
  unfold Valid
  rw [(pair_eval _ _ _ _).1,(pair_eval (a i) (u i) (v i) _).2,hx,mul_one]
  have he := convex_pair (hc i) h1 h2
  unfold energyAt at he
  rwa [mul_pow,sign_square,mul_pow,hx,one_mul,one_mul] at he

def rate3 : Rate := ⟨13/50,27/50,231/500⟩
def rate4 : Rate := ⟨1/4,21/20,107/200⟩
def rate5 : Rate := ⟨231/1000,77/50,1389/2500⟩
def rate6 : Rate := ⟨19/100,19/10,29/50⟩

private theorem from_cubic (w : Rate) (a T r s : ℚ) (h : 0 < a ∧ 0 < w.u ∧ 1 < T ∧
    Cubic w (energyAt a 1) 1 r ∧ Cubic w (energyAt a T) T s) : Covers w a T :=
  ⟨h.1,h.2.1,h.2.2.1,cubic_bound h.2.2.2.1,cubic_bound h.2.2.2.2⟩

theorem covers3 : Covers rate3 (9/5) 3 :=
  from_cubic _ _ _ (99/200) (143/200) (by norm_num [Cubic,energyAt,mesh,rate3])

theorem covers4 : Covers rate4 (127/50) 5 :=
  from_cubic _ _ _ (33/100) (141/200) (by norm_num [Cubic,energyAt,mesh,rate4])

theorem covers_mix : Covers rate4 (9/5) 3 :=
  from_cubic _ _ _ (1/10) (3/5) (by norm_num [Cubic,energyAt,mesh,rate4])

theorem covers5 : Covers rate5 (81/25) 7 :=
  from_cubic _ _ _ (433/2000) (1413/2000) (by norm_num [Cubic,energyAt,mesh,rate5])

theorem covers6 : Covers rate6 (39/10) 9 :=
  from_cubic _ _ _ (9/50) (18/25) (by norm_num [Cubic,energyAt,mesh,rate6])

theorem budget3 {m n : ℕ} (hn : 9*(m+1) ≤ 2*n) :
    rate3.m * (((m+1:ℕ):ℚ)/rate3.u) < n*rate3.h := by
  have h : 9*((m:ℚ)+1) ≤ 2*n := by exact_mod_cast hn
  norm_num [rate3]
  linarith only [h,Nat.cast_nonneg (α := ℚ) m]
