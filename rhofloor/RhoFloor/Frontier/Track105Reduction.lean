module
public import RhoFloor.Frontier.Track105Prediction
public import RhoFloor.Frontier.Track105Slices

@[expose] public section
namespace RhoFloor.Track105
open Finset
variable {n : ℕ} {T K : Type} [Field K] (x : T → Fin n → Bool)

def rationalFit (e : ℕ) (f : T → K) : Prop :=
  ∃ A B : T → K, A ∈ lowSpace x K e ∧ B ∈ lowSpace x K e ∧ (∀ t, B t ≠ 0) ∧ A = B*f

theorem combine_ratios {d e : ℕ} {f g : T → K}
    (hf : rationalFit x d f) (hg : rationalFit x e g)
    (a b c k : K) : rationalFit x (d+e) (fun t => a+b*f t+c*g t+k*f t*g t) := by
  obtain ⟨A,B,ha,hb,u,rfl⟩ := hf
  obtain ⟨C,D,hc,hd,v,rfl⟩ := hg
  have w := multiply_low x hb hd
  let W := lowSpace x K (d+e)
  have z := W.add_mem (W.add_mem (W.add_mem (W.smul_mem a w)
    (W.smul_mem b (multiply_low x ha hd))) (W.smul_mem c (multiply_low x hb hc)))
    (W.smul_mem k (multiply_low x ha hc))
  refine ⟨_,_,z,w,fun t => mul_ne_zero (u t) (v t),?_⟩
  ext t
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem odd_character_fit (d : ℕ) (a b : T → Bool)
    (u : rationalFit x d (fun t => ((a t).toNat:K)))
    (v : rationalFit x d (fun t => ((b t).toNat:K))) :
    rationalFit x (2*d) (fun t => (-1:K)^((a t ^^ b t).toNat)) := by
  rw [two_mul]
  convert combine_ratios x u v 1 (-2) (-2) 4 using 1
  ext t
  rw [← parity_recovery]
  ring

def liftBit (K : Type) [Field K] (b : Bit) : K := if b = 0 then 0 else 1

theorem binary_sum [CharP K 2] (a b : Bit) :
    liftBit K (a+b) = liftBit K a + liftBit K b := by
  have h : ∀ i : Bit, i = 0 ∨ i = 1 := by unfold Bit; decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
    simp [liftBit,CharTwo.add_self_eq_zero]

theorem marker_fit [CharP K 2] (d : ℕ) (g p : T → Bit) (r : T → ZMod 3)
    (fit : ∀ t : Bit, rationalFit x d (fun y => liftBit K (combined (g y) (residueBit (r y)) (p y) t 1))) :
    rationalFit x (2*d) (fun y => if r y = 0 then (1:K) else 0) := by
  rw [two_mul]
  convert combine_ratios x (fit 0) (fit 1) 0 1 1 0 using 1
  ext y
  simp only [one_mul,zero_mul,zero_add,add_zero,← binary_sum,(toggles _ _ _).1]
  unfold residueBit liftBit
  split <;> simp

theorem four_fit [CharP K 2] (d : ℕ) (g p : Bit → T → Bit) (r : T → ZMod 3) (z : K)
    (fit : ∀ b t : Bit, rationalFit x d (fun y =>
      liftBit K (combined (g b y) (residueBit (r y + b.val)) (p b y) t 1))) :
    rationalFit x (4*d) (fun y => z^(r y).val) := by
  have a := marker_fit (K := K) x d (g 0) (p 0) r (by simpa using fit 0)
  have b := marker_fit (K := K) x d (g 1) (p 1) (fun y => r y+1)
    (by simpa [show (1:Bit).val = 1 by decide] using fit 1)
  rw [show 4*d = 2*d+2*d by omega]
  convert combine_ratios x a b z (1-z) (z^2-z) 0 using 1
  ext y
  rw [← trit_phase]
  split_ifs <;> ring

theorem complementary_fit (d : ℕ) (left right y : T → ZMod 3) (width : ZMod 3)
    (z : K) (root : z^3 = 1) (eq : ∀ t, 2*(left t+right t-width) = y t)
    (a : rationalFit x (4*d) (fun t => z^(left t).val))
    (b : rationalFit x (4*d) (fun t => z^(right t).val)) :
    rationalFit x (16*d) (fun t => z^(y t).val) := by
  have h := combine_ratios x a b 0 0 0 (z^(2*width.val))
  rw [show 16*d = (4*d+4*d)+(4*d+4*d) by omega]
  convert combine_ratios x h h 0 0 0 1 using 1
  ext t
  rw [← phase_square z root _ _ _ _ (eq t)]
  ring

theorem weight_character (z : K) (root : z^3 = 1) (t : T) :
    character x z univ t = z^((#{i | x t i} : ZMod 3).val) := by
  simp only [character,← prod_filter,prod_const,ZMod.val_natCast]
  conv_lhs => rhs; rw [← Nat.mod_add_div (#{i | x t i}) 3]
  rw [pow_add,pow_mul,root,one_pow,mul_one]

theorem common_direction_bound [CharP K 2] {I : Type} [Fintype I] [Nonempty I]
    (a d : ℕ) (odd : n = 2*a+1) (N c : ℝ) (pos : 0 < N)
    (slack : Real.log 16 ≤ c*Real.log N) (window : c*Real.log N ≤ n)
    (z : K) (root : z^3 = 1) (nz : z ≠ 0) (diff : z ≠ 1)
    (good : I → Finset (Fin n → Bool)) (width : ZMod 3)
    (point : ∀ y, (#{i | y ∉ good i} : ℝ) ≤ 1/N^c * Fintype.card I)
    (models : ∀ i, ∃ (g p : Bool → Bit → ↥(good i) → Bit) (extra : ↥(good i) → ZMod 3),
      ∀ side : Bool, ∀ b t : Bit, rationalFit (fun y : good i => y.val) d (fun y =>
        liftBit K (combined (g side b y) (residueBit
          ((#{j | y.val j} : ZMod 3) + (if side then extra y else width-extra y) + b.val))
            (p side b y) t 1))) :
    Real.sqrt (c*n*Real.log N)/128 ≤ d := by
  suffices Real.sqrt (c*n*Real.log N)/8 ≤ ((16*d:ℕ):ℝ) by push_cast at this; linarith
  apply randomized_rational n a _ odd N c pos slack window z nz diff good point
  intro i
  obtain ⟨g,p,u,h⟩ := models i
  let rows := fun y : good i => y.val
  let w := fun y : good i => (#{j | y.val j} : ZMod 3)
  have f (s : Bool) := four_fit rows d (g s) (p s)
    (fun y => w y + if s then u y else width-u y) z (h s)
  have e := complementary_fit rows d _ _ w width z root (fun t => by
    change 2*(w t+u t+(w t+(width-u t))-width) = w t
    have e : ∀ l r s : ZMod 3, 2*(l+r+(l+(s-r))-s) = l := by decide
    exact e _ _ _) (f true) (f false)
  have eq : (fun t => z^(w t).val) = character rows z univ :=
    funext fun t => (weight_character rows z root t).symm
  rw [eq] at e
  exact e

theorem parity_character (t : T) :
    character x (-1:K) univ t = (-1:K)^((#{i | x t i})%2) := by
  simp only [character,← prod_filter,prod_const]
  conv_lhs => rhs; rw [← Nat.mod_add_div (#{i | x t i}) 2]
  rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem parity_degree {I : Type} [Fintype I] [Nonempty I]
    (a d : ℕ) (odd : n = 2*a+1) (N c : ℝ) (pos : 0 < N)
    (slack : Real.log 16 ≤ c*Real.log N) (window : c*Real.log N ≤ n)
    (other : (-1:K) ≠ 1) (good : I → Finset (Fin n → Bool))
    (point : ∀ y, (#{i | y ∉ good i} : ℝ) ≤ 1/N^c * Fintype.card I)
    (models : ∀ i, ∃ u v : good i → Bool,
      (∀ t, (u t ^^ v t).toNat = (#{j | t.val j})%2) ∧
      rationalFit (fun y : good i => y.val) d (fun t => ((u t).toNat:K)) ∧
      rationalFit (fun y : good i => y.val) d (fun t => ((v t).toNat:K))) :
    Real.sqrt (c*n*Real.log N)/16 ≤ d := by
  suffices Real.sqrt (c*n*Real.log N)/8 ≤ ((2*d:ℕ):ℝ) by push_cast at this; linarith
  apply randomized_rational n a _ odd N c pos slack window (-1:K) (by simp) other good point
  intro i
  obtain ⟨u,v,read,h,g⟩ := models i
  let rows := fun t : good i => t.val
  have e := odd_character_fit rows d u v h g
  have eq : (fun t => (-1:K)^((u t ^^ v t).toNat)) = character rows (-1) univ := by
    ext t
    rw [parity_character,read]
  rw [eq] at e
  exact e

end RhoFloor.Track105
