module

public import RhoFloor.Frontier.Track67Exterior
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Moore independence and the full signal test

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Polynomial
variable {X : Type} {b n k m d : ℕ} {K : Type} [Field K] [CharP K 2] [Algebra B K]

omit [CharP K 2] [Algebra B K] in
theorem root_bound (p : K[X]) (hp : p ≠ 0) {I : Type} [Fintype I]
    (z : I → K) (hi : Function.Injective z) (hz : ∀ i, p.eval (z i) = 0) :
    Fintype.card I ≤ p.natDegree := by
  classical
  have hs : univ.image z ⊆ p.roots.toFinset := fun y hy => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz i))
  simpa [card_image_of_injective _ hi] using
    (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

theorem moore_square (u : Fin b → K) (hu : LinearIndependent B u) :
    LinearIndependent K (fun i => fun j : Fin b => u i ^ (2^j.val)) := by
  let A : Matrix (Fin b) (Fin b) K := Matrix.of fun i j => u j ^ (2^i.val)
  change LinearIndependent K A.col
  rw [Matrix.linearIndependent_col_iff_isUnit, ← Matrix.linearIndependent_row_iff_isUnit]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p : K[X] := ∑ j, C (c j) * Polynomial.X ^ (2^j.val)
  have zero (z : K) : p.eval z = ∑ j, c j * z ^ (2^j.val) := by simp [p,eval_finsetSum]
  have van (z : K) (hz : z ∈ span B (Set.range u)) : p.eval z = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [zero]; simpa [sum_apply,A,Matrix.row] using congrFun hc j
    | zero => simp [zero]
    | add x y _ _ hx hy =>
      rw [zero] at hx hy ⊢
      simp_rw [add_pow_char_pow _ _ 2, mul_add,sum_add_distrib,hx,hy,add_zero]
    | smul a x _ hx =>
      rcases bit a with rfl|rfl
      · simp [zero]
      · simpa using hx
  have hp : p = 0 := by
    by_contra hn
    have hdeg : p.natDegree ≤ 2^b - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le ..).trans
        (Nat.le_sub_one_of_lt (pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) j.isLt))
    have hl := root_bound p hn _ hu.fintypeLinearCombination_injective (fun w => van _
      (by rw [Fintype.linearCombination_apply]; exact sum_mem fun j _ =>
            smul_mem _ _ (subset_span (Set.mem_range_self j))))
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at hl
    have : 0 < 2^b := by positivity
    omega
  have hcoef := congrArg (fun q : K[X] => q.coeff (2^i.val)) hp
  have he (j : Fin b) : 2^i.val = (2:ℕ)^j.val ↔ i = j :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective.eq_iff.trans Fin.val_inj
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,he] using hcoef

def moore (e : Word X →ₗ[B] K) (m : ℕ) : Lift X K m where
  toFun f i := e f ^ (2^i.val)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_pow_char_pow _ _ 2]

theorem moore_preserves {v : Fin n → Word X} (e : Word X →ₗ[B] K)
    (he : ∀ f ∈ lin v, e f = 0 → f = 0) (m : ℕ) : Preserves v (moore e m) := by
  intro b hb w hw hi
  have hl : LinearIndependent B (e ∘ w) := by
    apply hi.map
    rw [disjoint_def]
    intro x hx hy
    exact he _ (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i) hx) hy
  let restrict : (Fin m → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun x i => x (Fin.castLE hb i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp restrict (moore_square _ hl)

variable {v : Fin n → Word X} {M : Lift X K m} [Fintype X]

/-- Zero measured moments imply zero in each tested exterior block. -/
def Complete (v : Fin n → Word X) (M : Lift X K m) (k : ℕ) (f : Word X) :=
  ∀ d ≤ k, ∃ A : Word X →+ Wedge K m (d+1), Reads v M (d+1) A ∧ A f = 0

theorem exterior_detect (hm : Preserves v M) (hw : 2*k ≤ m) (hm' : 1 ≤ m)
    {f : Word X} (hf : Cheap (aff v) k f) (hz : Complete v M k f) :
    f ∈ (1 : Space X) := by
  obtain ⟨j,hj,P,hp,hf⟩ := hf
  obtain ⟨U,Q,hu,hd,hl,ht⟩ := hp.support
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp (hl hf)
  have hy' : y ∈ (1 ⊔ U)^(j+1) := ht U le_rfl 1 (by rw [pow_one]; exact mem_sup_right hy)
  have reduce (a : ℕ) (ha : a ≤ k) (hy : y ∈ (1 ⊔ U)^(a+1)) : y ∈ 1 ⊔ U := by
    induction a with
    | zero => simpa using hy
    | succ a ih =>
      obtain ⟨A,hA,hz'⟩ := hz (a+1) ha
      have hx' : x ∈ aff v ^ (a+1) := pow_up (aff_one _) (by omega : 1 ≤ a+1)
        (by rw [pow_one]; exact mem_sup_right hx)
      rw [map_add,hA.vanish hx',zero_add] at hz'
      exact ih (by omega) (hA.drop hm hu (by omega) hy hz')
  obtain ⟨c,hc,z,hz',rfl⟩ := mem_sup.mp (reduce j hj hy')
  obtain ⟨A,hA,hzero⟩ := hz 0 (Nat.zero_le _)
  let T := B ∙ (x + z)
  have hdT : dim T ≤ m := by
    by_cases he : x + z = 0
    · simp [T,he]
    exact (finrank_span_singleton he).le.trans hm'
  have hT : T ≤ lin v := (span_singleton_le_iff_mem _ _).mpr (add_mem hx (hu hz'))
  rw [← pow_zero (1 ⊔ T)]
  exact hA.drop hm hT hdT (by
    rw [pow_one,add_left_comm]; exact add_mem (mem_sup_left hc)
      (mem_sup_right (mem_span_singleton_self _))) hzero

end RhoFloor.Track67
