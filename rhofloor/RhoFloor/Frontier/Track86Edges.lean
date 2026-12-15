module

public import RhoFloor.Frontier.Track86Gates
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
theorem cross_rank (u v : K → Vec I) :
    (∑ i, cross (u i) (v i)).rank ≤ 2*Fintype.card K := by
  let A : Matrix I (K × Bool) ℚ := Matrix.of fun a j =>
    if j.2 then u j.1 a else v j.1 a
  let B : Matrix (K × Bool) I ℚ := Matrix.of fun j a =>
    if j.2 then v j.1 a/2 else u j.1 a/2
  have e : ∑ i, cross (u i) (v i) = A * B := by
    ext a b
    rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp [A,B,cross,vecMulVec]; ring
  rw [e]
  exact (rank_mul_le_left A B).trans (by simpa [mul_comm] using rank_le_card_width A)

omit [DecidableEq I] in
theorem cycle_major {a : ℚ} (ha : 0 < a) (u v : K → Vec I) :
    Major (∑ i, dom a (u i) (v i)) (∑ i, cross (u i) (v i)) := by
  classical
  generalize (univ : Finset K) = s
  induction s using Finset.induction_on with
  | empty => simpa using (major_zero (ι := I))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]; exact (pair_major ha _ _).add ih

def mux (s b c d : Bool) := (if s then c else b) ^^ d

theorem mux_identity : ∀ s b c d : Bool,
    sign (mux s b c d)*(sign d*(sign b + sign c)) = 1 + sign b*sign c ∧
    (sign b + sign c)^2 = 2*(1+sign b*sign c) := by decide +kernel

def reward (x : Cube I) (b c : I) := 1 + sign (x b)*sign (x c)

omit [Fintype I] [DecidableEq I] in
theorem odd_reward (b : K → I) (p : Equiv.Perm K) (h : Odd (Fintype.card K)) (x : Cube I) :
    2 ≤ ∑ i, reward x (b i) (b (p i)) ∧
    ∑ i, reward x (b i) (b (p i)) ≤ 2*(Fintype.card K:ℚ) := by
  have hp : ∃ i, x (b i) = x (b (p i)) := by
    by_contra! hn
    have he (i) : sign (x (b i))*sign (x (b (p i))) = -1 := by
      specialize hn i
      cases h1 : x (b i) <;> cases h2 : x (b (p i)) <;> simp_all [sign]
    have ht : (∏ i, sign (x (b i))*sign (x (b (p i)))) = 1 := by
      rw [prod_mul_distrib,Equiv.prod_comp p (fun i => sign (x (b i))),← sq,← prod_pow]
      simp [sign_square]
    simp only [he,prod_const,card_univ,h.neg_one_pow] at ht
    norm_num at ht
  have bounds (i) : 0 ≤ reward x (b i) (b (p i)) ∧ reward x (b i) (b (p i)) ≤ 2 := by
    unfold reward
    cases x (b i) <;> cases x (b (p i)) <;> norm_num [sign]
  obtain ⟨i,hi⟩ := hp
  constructor
  · apply le_trans _ (single_le_sum (fun j _ => (bounds j).1) (mem_univ i))
    rw [reward,hi,← sq,sign_square]; norm_num
  simpa [mul_comm] using sum_le_sum (s := univ) fun i _ => (bounds i).2

def spin (x : Cube I) : Vec I := sign ∘ x

omit [DecidableEq I] in
theorem spin_norm (x : Cube I) : spin x ⬝ᵥ spin x = Fintype.card I := by
  simp [dotProduct,spin,← sq,sign_square]

theorem edge_eval (a : ℚ) (s b c d : I) (x : Cube I) :
    let u := unitV d
    let v := unitV b + unitV c
    spin x ⬝ᵥ dom a u v *ᵥ spin x = a/2 + reward x b c/a ∧
    sign (mux (x s) (x b) (x c) (x d)) * (spin x ⬝ᵥ cross u v *ᵥ spin x) = reward x b c := by
  intro u v
  rw [(pair_eval _ _ _ _).1,(pair_eval a _ _ _).2]
  simp only [u,v,unitV,add_dotProduct,single_one_dotProduct,spin,Function.comp_apply,sign_square,
    (mux_identity (x s) (x b) (x c) (x d)).2,reward]
  exact ⟨by ring,(mux_identity ..).1⟩

theorem edge_valid (u P : ℚ) (hu : 0 < u) (hp : 1 ≤ P*u) (s b c d : I) (x : Cube I) :
    Charge ⟨u*9/10,5/2,reward x b c - u*(1/2+reward x b c)⟩ P
      (dom 1 (unitV d) (unitV b + unitV c)) (cross (unitV d) (unitV b + unitV c))
      (spin x) (mux (x s) (x b) (x c) (x d)) := by
  unfold Charge
  rw [(edge_eval 1 s b c d x).1,(edge_eval 1 s b c d x).2]
  intro q hq hP
  obtain ⟨_,_,_,_,_,_,_,_,hk⟩ := rounded hq hP
  have he : u*9/10 + roundUp P q ≤ u + q := by
    have hpos : 0 < P := lt_of_lt_of_le (show (0:ℚ) < 1/u by positivity) ((div_le_iff₀ hu).mpr hp)
    apply le_of_mul_le_mul_right _ hpos
    unfold mesh at hk
    linarith only [hp,hk]
  have ht : reward x b c ≤ 2 := by
    unfold reward; cases x b <;> cases x c <;> norm_num [sign]
  have hn : 0 ≤ 1/2 + reward x b c := by
    unfold reward; cases x b <;> cases x c <;> norm_num [sign]
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left ht hq,mul_le_mul_of_nonneg_right he hn]
