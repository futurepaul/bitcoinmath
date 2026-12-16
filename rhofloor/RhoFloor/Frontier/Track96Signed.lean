module

public import RhoFloor.Frontier.Track96Pass

@[expose] public section
namespace RhoFloor.Track96
open Track73 Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Literal (ι : Type) := Option ι × Bool

def readBit (a : Literal ι) (x : ι → Bool) := a.1.elim false x ^^ a.2
def spins (x : ι → Bool) : Vec ι := fun j => sign (x j)
def direction (a : Literal ι) : Vec ι := a.1.elim 0 (fun j => Pi.single j (sign a.2))
def bias (a : Literal ι) : ℚ := a.1.elim (sign a.2) (fun _ => 0)
def signedQ (a b c : Literal ι) (x : ι → Bool) :=
  (readBit a x && readBit b x) ^^ readBit c x
def block (a b c : Literal ι) : Gate ι :=
  (direction c,direction a+direction b,bias c,bias a+bias b)

omit [DecidableEq ι] in
theorem spin_norm (x : ι → Bool) : spins x ⬝ᵥ spins x = Fintype.card ι := by
  have h (i) : spins x i * spins x i = 1 := by cases e : x i <;> simp [spins,sign,e]
  simp [dotProduct,h]

private theorem literal_eval (a : Literal ι) (x : ι → Bool) :
    direction a ⬝ᵥ spins x + bias a = sign (readBit a x) := by
  rcases a with ⟨_|i,b⟩
  · simp [direction,bias,readBit]
  cases h : x i <;> cases b <;> simp [direction,bias,readBit,single_dotProduct,spins,h,sign]

theorem signed_hit (a b c : Literal ι) (x : ι → Bool) :
    Hit (block a b c) (spins x) (signedQ a b c x) := by
  have h₁ : pinVal (block a b c) (spins x) = sign (readBit c x) := literal_eval c x
  have h₂ : tailVal (block a b c) (spins x) = sign (readBit a x)+sign (readBit b x) := by
    simp only [block,tailVal,add_dotProduct,← literal_eval]
    ring
  simp only [Hit,h₁,h₂,signedQ]
  cases readBit a x <;> cases readBit b x <;> cases readBit c x <;> norm_num [sign]

variable {J K : Type} [Fintype J] (a b c : J → Literal ι)

theorem signed_avoid [Nonempty J] (hn : 951301*Fintype.card ι ≤ 256909*Fintype.card J) :
    Avoid (fun x i => signedQ (a i) (b i) (c i) x) := by
  classical
  let G := fun i => block (a i) (b i) (c i)
  let l := (univ : Finset J).toList
  refine ⟨fun i => ((sweep G l (init G l)).1 i).1,fun x e =>
    pure_avoid G l (nodup_toList _) (by simp [l]) hn _ (spin_norm x) (fun j => ?_)⟩
  rw [← congrFun e j]
  exact signed_hit ..

theorem mixed_avoid [Fintype K] [Nonempty (J ⊕ K)] (L : (ι → Bool) → K → Bool)
    (hn : 1208210*Fintype.card ι ≤ 256909*(Fintype.card J+Fintype.card K)) :
    Avoid (fun x => Sum.elim (fun i => signedQ (a i) (b i) (c i) x) (L x)) := by
  classical
  by_cases hk : Fintype.card K ≤ Fintype.card ι
  · have h : 0 < Fintype.card (J ⊕ K) := Fintype.card_pos
    rw [Fintype.card_sum] at h
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    exact project_avoid _ Sum.inl Sum.inl_injective (signed_avoid a b c (by omega))
  apply project_avoid _ Sum.inr Sum.inr_injective
  change Avoid L
  by_contra h
  have surj : Function.Surjective L := by
    unfold Avoid at h
    push Not at h
    exact h
  have ht := Fintype.card_le_of_surjective L surj
  simp only [Fintype.card_fun,Fintype.card_bool] at ht
  exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (lt_of_not_ge hk)).not_ge ht
