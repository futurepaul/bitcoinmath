module

public import RhoFloor.Frontier.Track82Encoding
public import RhoFloor.Frontier.Track72Copies

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {X K : Type} [Field K] [Algebra B K] {S T : Space X} {u v : X → K}

/-- A field word is available when all its binary coordinates are available. -/
inductive Signal (S : Space X) : (X → K) → Prop
  | bitwire (f : Word X) (a : K) : f ∈ S → Signal S (fun x => f x • a)
  | add {u v : X → K} : Signal S u → Signal S v → Signal S (fun x => u x + v x)

theorem Signal.up (h : Signal S u) (l : S ≤ T) : Signal T u := by
  induction h with
  | bitwire f a hf => exact .bitwire f a (l hf)
  | add _ _ ha hb => exact .add ha hb

theorem Signal.read (h : Signal S u) (l : K →ₗ[B] B) : (fun x => l (u x)) ∈ S := by
  induction h with
  | bitwire f a hf =>
    simp only [map_smul,smul_eq_mul]
    convert S.smul_mem (l a) hf using 1
    funext x; exact mul_comm ..
  | add _ _ ha hb =>
    simp only [map_add]
    exact add_mem ha hb

theorem sigConst (h : 1 ≤ S) (a : K) : Signal S (fun _ => a) := by
  simpa using Signal.bitwire (S := S) (1 : Word X) a (one_le.mp h)

theorem sigZero : Signal S (fun _ => (0 : K)) := by
  simpa using Signal.bitwire (S := S) (0 : Word X) (0 : K) (zero_mem S)

theorem sigSum {I : Type} (s : Finset I) {a : I → X → K}
    (h : ∀ i ∈ s, Signal S (a i)) : Signal S (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (sigZero (K := K) (S := S))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h _ (mem_insert_self ..)) (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

theorem Signal.map {L : Type} [Field L] [Algebra B L] (h : Signal S u)
    (f : K →ₗ[B] L) : Signal S (fun x => f (u x)) := by
  induction h with
  | bitwire g a hg => simp only [map_smul]; exact .bitwire _ _ hg
  | add _ _ ha hb => simp only [map_add]; exact .add ha hb

theorem Signal.scale (h : Signal S u) (c : K) : Signal S (fun x => c * u x) :=
  h.map (LinearMap.mulLeft B c)

theorem Signal.frob [CharP K 2] (h : Signal S u) (i : ℕ) :
    Signal S (fun x => u x ^ (2^i)) := by
  induction h with
  | bitwire f a hf =>
    convert Signal.bitwire f (a^(2^i)) hf using 1
    funext x
    rcases bit (f x) with h|h <;> simp [h]
  | add _ _ ha hb => simp only [add_pow_char_pow _ _ 2]; exact .add ha hb

theorem Signal.product (h : Signal S u) (g : Signal T v) :
    Signal (S*T) (fun x => u x * v x) := by
  induction h with
  | add _ _ ha hb => simp only [add_mul]; exact .add ha hb
  | bitwire f a hf =>
    induction g with
    | add _ _ ha hb => simp only [mul_add]; exact .add ha hb
    | bitwire p b hp =>
      convert Signal.bitwire (f*p) (a*b) (mul_mem_mul hf hp) using 1
      funext x
      simp [mul_smul]; exact smul_comm ..

theorem sigBits {n : ℕ} (e : Cube n →ₗ[B] K) {u : X → Cube n}
    (h : Seen id u S) : Signal S (fun x => e (u x)) := by
  have he (x : X) : e (u x) = ∑ i, u x i • e (Pi.single i 1) := by
    simp_rw [← map_smul,← map_sum]
    congr 1; ext; simp [Pi.single_apply]
  simp_rw [he]
  exact sigSum _ (a := fun i x => u x i • e (Pi.single i 1)) (fun i _ => .bitwire _ _ (h i))

theorem Signal.vanish {n d : ℕ} {v : Cube n → K} (h : Signal (inputs n ^ d) v)
    (hd : d < n) : ∑ x, v x = 0 := by
  generalize he : inputs n ^ d = S' at h
  induction h with
  | bitwire f a hf =>
    subst S'
    rw [← Finset.sum_smul,low_sum hf (by simpa using hd),zero_smul]
  | add _ _ ha hb => rw [sum_add_distrib,ha,hb,add_zero]

end RhoFloor.Track82
