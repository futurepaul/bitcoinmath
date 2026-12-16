module
public import RhoFloor.Frontier.Track107Oracle

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {F X J : Type} [Field F] [Fintype F] [Fintype X] [Fintype J]

-- A vector on the Boolean cube is the coefficient vector in the multilinear
-- point-indicator basis. Each constrained evaluation is one linear equation.
theorem exceptional_cells (eval : (X → F) →ₗ[F] (J → F)) :
    ∃ S : Finset X, #S ≤ Fintype.card J ∧
      ∀ i ∉ S, ∃ v, eval v = 0 ∧ v i = 1 := by
  let S := univ.filter (fun i => ∀ v, eval v = 0 → v i = 0)
  let lift (f : ↥S → F) (i : X) := if h : i ∈ S then f ⟨i,h⟩ else 0
  have inj : Function.Injective (fun f => eval (lift f)) := by
    intro a b h
    change eval (lift a) = eval (lift b) at h
    funext i
    have e := (mem_filter.mp i.property).2 (lift a-lift b) (by rw [map_sub,h,sub_self])
    simpa [lift,i.property,sub_eq_zero] using e
  have card := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_coe,Nat.pow_le_pow_iff_right Fintype.one_lt_card] at card
  refine ⟨S,card,fun i hi => ?_⟩
  simp only [S,mem_filter,mem_univ,true_and] at hi
  push Not at hi
  obtain ⟨v,hv,ne⟩ := hi
  exact ⟨(v i)⁻¹ • v,by simp [hv],by simp [ne]⟩

variable {m : ℕ}

def indicatorPoly (i : Tape m) (p : Fin m → F) :=
  ∏ j, if i j then p j else 1-p j

def boolPoint (i : Tape m) (j : Fin m) : F := if i j then 1 else 0

omit [Fintype F] in
theorem delta_cube (i j : Tape m) :
    indicatorPoly i (boolPoint j : Fin m → F) = if i = j then 1 else 0 := by
  split
  · subst j; apply prod_eq_one; intro k _; cases t : i k <;> simp [boolPoint,t]
  rename_i ne
  obtain ⟨k,h⟩ := Function.ne_iff.mp ne
  apply prod_eq_zero (mem_univ k)
  cases t : i k <;> cases u : j k <;> simp_all [boolPoint]

def multi (v : Tape m → F) (p : Fin m → F) := ∑ i, v i * indicatorPoly i p

omit [Fintype F] in
theorem multi_cube (v : Tape m → F) (x : Tape m) : multi v (boolPoint x) = v x := by
  simp [multi,delta_cube]

theorem simultaneous_toggle (points : J → Fin m → F) :
    ∃ S : Finset (Tape m), #S ≤ Fintype.card J ∧
      ∀ change : Tape m → F, (∀ i ∈ S, change i = 0) →
        ∃ v : Tape m → Tape m → F,
          let correction := fun p => ∑ i, change i * multi (v i) p * indicatorPoly i p
          (∀ j, correction (points j) = 0) ∧ ∀ i, correction (boolPoint i) = change i := by
  let eval : (Tape m → F) →ₗ[F] (J → F) := {
    toFun := fun v j => multi v (points j)
    map_add' := by intros; funext; simp [multi,add_mul,sum_add_distrib]
    map_smul' := by intros; funext; simp [multi,mul_assoc,mul_sum] }
  obtain ⟨S,card,h⟩ := exceptional_cells eval
  refine ⟨S,card,fun change zero => ?_⟩
  have step (i) : ∃ v, eval v = 0 ∧ change i * v i = change i := by
    by_cases e : i ∈ S
    · exact ⟨0,map_zero _,by simp [zero i e]⟩
    obtain ⟨v,hv,t⟩ := h i e
    exact ⟨v,hv,by rw [t,mul_one]⟩
  choose v vanish ok using step
  refine ⟨v,fun j => sum_eq_zero (fun i _ => ?_),fun i => ?_⟩
  · have h₁ : multi (v i) (points j) = 0 := congrFun (vanish i) j
    rw [h₁,mul_zero,zero_mul]
  simp [multi_cube,delta_cube,ok]

omit [Fintype X] in
theorem union_exceptions {I : Type} [Fintype I] (S : I → Finset X) (R : I → ℕ)
    (h : ∀ i, #(S i) ≤ R i) : #(univ.biUnion S) ≤ ∑ i, R i :=
  card_biUnion_le.trans (sum_le_sum fun i _ => h i)

theorem seal_limit {A : ℕ → Type} (stage : ℕ → ∀ m, A m)
    (sealedAt : ∀ n k, n ≤ k → ∀ m ≤ n, stage k m = stage n m) :
    ∃ oracle : ∀ m, A m, ∀ n m, m ≤ n → oracle m = stage n m :=
  ⟨fun m => stage m m,fun n m h => (sealedAt m n h m le_rfl).symm⟩

theorem extension_example :
    let v : Tape 1 → Bit := fun i => if i 0 then 1 else 0
    multi v (boolPoint (fun _ => true)) = 1 ∧
      multi v (boolPoint (fun _ => false)) = 0 := by simp [multi_cube]

end RhoFloor.Track107
