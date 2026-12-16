module
public import RhoFloor.Frontier.Track107Hash

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Z]
abbrev Pairs (l : ℕ) (X : Type) := Fin l × Bool → X

def collisions (f : X → Y) {l : ℕ} (a : Pairs l X) :=
  Function.Injective a ∧ ∀ i, f (a (i,false)) = f (a (i,true))

theorem many_pairs (f : X → Y) (u l : ℕ) (fit : l ≤ u)
    (bad : #(univ.image f) + 4*u ≤ Fintype.card X) :
    (2*(u+1))^l ≤ #{a : Pairs l X | collisions f a} := by
  obtain ⟨J,fin,p,card,inj,_,same⟩ := pack_pairs f univ (2*u) (by rw [card_univ]; omega)
  let domain := (Fin l ↪ J) × (Fin l → Bool)
  let orient (a : domain) : Pairs l X := fun i => p (a.1 i.1,i.2 ^^ a.2 i.1)
  have good (a : domain) : collisions f (orient a) := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ eq
      obtain ⟨e,h⟩ := Prod.mk.inj (inj eq)
      have : i = j := a.1.injective e
      subst j
      suffices b = c by rw [this]
      change (b ^^ a.2 i) = (c ^^ a.2 i) at h
      cases t : a.2 i <;> simp [t] at h <;> exact h
    intro i
    unfold orient
    cases t : a.2 i
    · simpa [t] using same (a.1 i)
    simpa [t] using (same (a.1 i)).symm
  have mono : Function.Injective orient := by
    intro a b e
    have h (i : Fin l) := Prod.mk.inj (inj (congrFun e (i,false)))
    exact Prod.ext (Function.Embedding.ext fun i => (h i).1)
      (funext fun i => by simpa using (h i).2)
  have sub : univ.image orient ⊆ (univ.filter fun a => collisions f (l := l) a) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,good b⟩
  apply le_trans _ (card_le_card sub)
  rw [card_image_of_injective _ mono,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_embedding_eq,card,Fintype.card_fin,mul_pow,mul_comm]
  simpa using Nat.mul_le_mul_right (2^l) (ordered_choices u l fit)

theorem moments (bad : Finset Z) (hit : Z → X → Prop) (a K : ℕ)
    (many : ∀ z ∈ bad, a ≤ #{x | hit z x})
    (few : ∀ x, K * #{z | hit z x} ≤ Fintype.card Z) :
    K*a*#bad ≤ Fintype.card X * Fintype.card Z := by
  have h : a*#bad ≤ ∑ z, #{x | hit z x} := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum many).trans (sum_le_sum_of_subset (subset_univ _))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ h).trans
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  simp only [← card_filter]
  exact (sum_le_card_nsmul univ _ _ (fun x _ => few x)).trans_eq (by rw [card_univ,smul_eq_mul])

variable {F K : Type} [Field F] [Fintype F] [AddCommGroup K] [Fintype K]

theorem good_hash {J : Type} [Fintype J] (π : F →+ K) (onto : Function.Surjective π)
    (chunk : J → X ↪ F) (u l : ℕ) (fit : l ≤ u)
    (chance : Fintype.card J * (Fintype.card X ^ 2)^l < (2*(u+1)*Fintype.card K)^l) :
    ∃ p : Fin (2*l) → F, ∀ j, Fintype.card X <
      #(univ.image (fun x => hashed π p (chunk j x))) + 4*u := by
  let seed := Fin (2*l) → F
  let f (j : J) (p : seed) (x : X) := hashed π p (chunk j x)
  let bad (j : J) := univ.filter (fun p => #(univ.image (f j p)) + 4*u ≤ Fintype.card X)
  have rare (j : J) : Fintype.card J * #(bad j) < Fintype.card seed := by
    have few (a : Pairs l X) : Fintype.card K ^ l *
        #{p : seed | collisions (f j p) a} ≤ Fintype.card seed := by
      by_cases e : Function.Injective a
      · have h := collision_probability (n := 2*l) π onto ((chunk j) ∘ a)
          ((chunk j).injective.comp e) (by simp)
        simp only [Fintype.card_fin] at h
        apply le_of_eq
        convert h using 3
        ext p
        simp [collisions,e,f]
      simp [collisions,e]
    have m := moments (bad j) (fun p (a : Pairs l X) => collisions (f j p) a) ((2*(u+1))^l)
      (Fintype.card K ^ l) (fun p hp => many_pairs _ _ _ fit (mem_filter.mp hp).2) few
    rw [mul_comm (Fintype.card K ^ l),← mul_pow] at m
    have size : Fintype.card (Pairs l X) = (Fintype.card X ^ 2)^l := by
      simp [Pairs,← pow_mul,mul_comm]
    rw [size] at m
    apply lt_of_mul_lt_mul_left' (a := (2*(u+1)*Fintype.card K)^l)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ m).trans_lt (by
      rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right chance Fintype.card_pos)
  obtain ⟨p,h⟩ := avoid_rare bad rare
  exact ⟨p,fun j => lt_of_not_ge fun le => h j (mem_filter.mpr ⟨mem_univ _,le⟩)⟩

theorem lookup_flat {A : Type} [Fintype A] (f : X → A) (y : X → Bit) :
    2^#(univ.image f) * #{z : A → Bit | (fun i => z (f i)) = y} ≤ Fintype.card (A → Bit) := by
  let S := univ.image f
  let cut (z : A → Bit) (i : ↥S) := z i
  have onto : Function.Surjective cut := by
    intro a
    exact ⟨fun i => if h : i ∈ S then a ⟨i,h⟩ else 0,funext fun i => by simp [cut,i.property]⟩
  by_cases e : ∃ z : A → Bit, (fun i => z (f i)) = y
  · obtain ⟨w,rfl⟩ := e
    have h := uniform_fiber cut (by intros; rfl) onto (cut w)
    rw [Fintype.card_fun,Fintype.card_coe,show Fintype.card Bit = 2 by simp [Bit]] at h
    apply le_trans _ h.le
    apply Nat.mul_le_mul_left _ (card_le_card _)
    intro z hz
    simp only [mem_filter]
    refine ⟨mem_univ _,funext fun i => ?_⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    exact (show z i = w i by rw [← hj]; exact congrFun (mem_filter.mp hz).2 j)
  push Not at e
  simp [e]

-- Write η q = 8u. All probabilities are cleared by multiplying by the sample size.
theorem fractional_cover {H T W u l q : ℕ} (π : F →+ K) (onto : Function.Surjective π)
    (chunk : Fin H × Fin T → Fin q ↪ F)
    (labels : Fin H → Fin T → Endpoint W → Finset (Fin q → Bit))
    (pos : 0 < T) (fit : 8*u ≤ q) (depth : l ≤ u)
    (prob : H*T*(q^2)^l < (2*u*Fintype.card K)^l)
    (small : H*T*2^(2*W) < 2^(4*u)) :
    ∃ p : Fin (2*l) → F, ¬Covers (fun i j (z : K → Bit) x =>
        z (hashed π p (chunk (i,j) x))) labels (2^((q-8*u)*T)) := by
  obtain ⟨p,hp⟩ := good_hash π onto chunk u l depth (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    apply prob.trans_le; gcongr; omega)
  refine ⟨p,?_⟩
  rw [show 8*u = 2*(4*u) by ring]
  apply fractional_escape pos (by omega) _ labels _ small
  intro i j y
  have e := hp (i,j)
  rw [Fintype.card_fin] at e
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show q-4*u ≤ #(univ.image fun x => hashed π p (chunk (i,j) x)) by omega))).trans ?_
  convert lookup_flat (fun x => hashed π p (chunk (i,j) x)) y using 3
  ext z; simp

theorem real_fraction_gap {q T u N B : ℕ} (η : ℝ) (pos : 0 < T)
    (rounding : 4*(u:ℝ) ≤ η*q/2) (small : (N:ℝ) < (2:ℝ)^(η*q/2))
    (ceiling : (B:ℝ) ≤ (2:ℝ)^((1-η)*q*T)) :
    N^T*B < (2^(q-4*u))^T := by
  rw [Real.rpow_mul_natCast (by norm_num)] at ceiling
  have h : (N:ℝ)*2^((1-η)*q) < (2:ℝ)^(q-4*u) := by
    apply (mul_lt_mul_of_pos_right small (by positivity : 0 < (2:ℝ)^((1-η)*q))).trans_le
    rw [← Real.rpow_add (by norm_num),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have e : (q:ℝ) ≤ ((q-4*u:ℕ):ℝ)+4*u := by
      exact_mod_cast (by omega : q ≤ q-4*u+4*u)
    linarith
  have b := pow_lt_pow_left₀ h (by positivity) pos.ne'
  rw [mul_pow] at b
  exact_mod_cast (mul_le_mul_of_nonneg_left ceiling (by positivity : 0 ≤ (N:ℝ)^T)).trans_lt b

-- The first probability condition is cross-multiplied. Taking floor(η q / 8)
-- loses less than one, recovered by the last available ordered pair choice.
theorem fractional_general {H T W l q B : ℕ} (π : F →+ K) (onto : Function.Surjective π)
    (chunk : Fin H × Fin T → Fin q ↪ F)
    (labels : Fin H → Fin T → Endpoint W → Finset (Fin q → Bit))
    (η : ℝ) (eta : 0 < η) (pos : 0 < T) (depth : (l:ℝ) ≤ η*q/8)
    (chance : (H:ℝ)*T*((q:ℝ)^2)^l < (2*(η*q/8)*Fintype.card K)^l)
    (small : (H:ℝ)*T*2^(2*W) < (2:ℝ)^(η*q/2))
    (ceiling : (B:ℝ) ≤ (2:ℝ)^((1-η)*q*T)) :
    ∃ p : Fin (2*l) → F, ¬Covers (fun i j (z : K → Bit) x =>
        z (hashed π p (chunk (i,j) x))) labels B := by
  let u := ⌊η*q/8⌋₊
  have round : (u:ℝ) ≤ η*q/8 := Nat.floor_le (by positivity)
  have next : η*q/8 ≤ (u:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have prob : H*T*(q^2)^l < (2*(u+1)*Fintype.card K)^l := by
    have e : (H:ℝ)*T*((q:ℝ)^2)^l < (2*((u:ℝ)+1)*Fintype.card K)^l := by
      apply chance.trans_le; gcongr
    exact_mod_cast e
  obtain ⟨p,hp⟩ := good_hash π onto chunk u l (Nat.le_floor depth) (by simpa using prob)
  refine ⟨p,fun cover => ?_⟩
  apply (real_fraction_gap (N := H*T*2^(2*W)) (u := u) η pos (by linarith)
    (by exact_mod_cast small) ceiling).not_ge
  apply boundary_union _ labels B cover
  intro i j y
  have e := hp (i,j)
  rw [Fintype.card_fin] at e
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show q-4*u ≤ #(univ.image fun x => hashed π p (chunk (i,j) x)) by omega))).trans ?_
  convert lookup_flat (fun x => hashed π p (chunk (i,j) x)) y using 3
  ext z; simp

end RhoFloor.Track107
