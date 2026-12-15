module

public import RhoFloor.Frontier.Track74Degree

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

variable {m d : ℕ} {ι : Type} [DecidableEq ι]

def Exact {V : Type} [AddCommGroup V] (d : ℕ) (f : V → F) :=
  Deg d f ∧ ∀ k, Deg k f → d ≤ k

def mon (s : Finset ι) (x : ι → F) := ∏ i ∈ s, x i

theorem mon_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    mon (insert i s) = fun x => x i * mon s x := by
  funext x; exact prod_insert hi

theorem mon_diff {s : Finset ι} {i : ι} (hi : i ∉ s) :
    diff (mon (insert i s)) (Pi.single i 1) = mon s := by
  funext x
  have he : mon s (x + Pi.single i 1) = mon s x := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hji]
  rw [diff,mon_insert hi]
  simp only [he,Pi.add_apply,Pi.single_eq_same,add_mul,one_mul]
  rw [add_comm (x i * mon s x),cancel]

theorem mon_exact (s : Finset ι) : Exact s.card (mon s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => by simp [mon], fun _ _ => Nat.zero_le _⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    constructor
    · rw [mon_insert hi, add_comm]
      exact (Deg.coord i).mul ih.1
    · intro k hk
      cases k with
      | zero =>
        have he := hk 0 1
        rw [mon_insert hi] at he
        simp [mon] at he
      | succ k =>
        have he := hk (Pi.single i 1)
        rw [mon_diff hi] at he
        exact Nat.succ_le_succ (ih.2 k he)

private theorem split_mon {s : Finset ι} {k : ℕ} (h : s.card = k+k) :
    ∃ a b : Finset ι, a.card = k ∧ b.card = k ∧ mon s = fun x => mon a x * mon b x := by
  obtain ⟨b,hb,he⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
  refine ⟨s \ b, b, by rw [card_sdiff_of_subset hb]; omega,he,?_⟩
  funext x; unfold mon
  rw [← prod_union sdiff_disjoint,sdiff_union_of_subset hb]

/-- Formula parameters enter at affine leaves. A complete product tree
with independent leaves realizes the full bound. -/
theorem formula_witness (s : Finset (Fin m)) (h : s.card = 2^d) :
    Layer (Cube m) d (mon s) ∧ Exact (2^d) (mon s) := by
  refine ⟨?_, h ▸ mon_exact s⟩
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    convert Layer.base (Deg.coord i) using 1
    funext x; simp [mon]
  | succ d ih =>
    rw [pow_succ,mul_two] at h
    obtain ⟨a,b,ha,hb,he⟩ := split_mon h
    rw [he]; exact .gate (ih a ha) (ih b hb)

/-- At fixed data input, each side of a shared product gate can select
an arbitrary XOR of earlier wires, with one affine parameter per selector. -/
def select (k : ℕ) (a p : Fin k → Cube m → F) (x : Cube m) :=
  ∑ i, a i x * p i x

inductive Fan (m : ℕ) : ℕ → (Cube m → F) → Prop
  | base (c : F) : Fan m 0 (fun _ => c)
  | lift {d : ℕ} {f : Cube m → F} : Fan m d f → Fan m (d+1) f
  | xor {d : ℕ} {f g : Cube m → F} : Fan m d f → Fan m d g → Fan m d (fun x => f x + g x)
  | gate {d k : ℕ} {a b p q : Fin k → Cube m → F}
      (ha : ∀ i, Deg 1 (a i)) (hb : ∀ i, Deg 1 (b i))
      (hp : ∀ i, Fan m d (p i)) (hq : ∀ i, Fan m d (q i)) :
      Fan m (d+1) (fun x => select k a p x * select k b q x)

def fanDeg (d : ℕ) := 2^(d+1) - 2

theorem fan_step (d : ℕ) : fanDeg (d+1) = (1+fanDeg d) + (1+fanDeg d) := by
  unfold fanDeg
  have h : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ,pow_succ]; omega

theorem Fan.degree {p : Cube m → F} (h : Fan m d p) : Deg (fanDeg d) p := by
  induction h with
  | base _ => exact .const _ _
  | lift _ ih => exact ih.mono (by rw [fan_step]; omega)
  | xor _ _ i j => exact i.add j
  | @gate d k a b p q ha hb _ _ i j =>
    rw [fan_step]
    exact (Deg.sum univ (fun t x => a t x * p t x) (fun t _ => (ha t).mul (i t))).mul
      (Deg.sum univ (fun t x => b t x * q t x) (fun t _ => (hb t).mul (j t)))

theorem fan_witness (s : Finset (Fin m)) (h : s.card = fanDeg d) :
    Fan m d (mon s) ∧ Exact (2^(d+1)-2) (mon s) := by
  refine ⟨?_, by change Exact (fanDeg d) _; rw [← h]; exact mon_exact s⟩
  induction d generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp h
    rw [he]
    convert Fan.base (m := m) 1 using 1
    funext x; simp [mon]
  | succ d ih =>
    rw [fan_step] at h
    obtain ⟨a,b,ha,hb,he⟩ := split_mon h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < b.card by omega)
    have u := ih (a.erase i) (by rw [card_erase_of_mem hi]; omega)
    have v := ih (b.erase j) (by rw [card_erase_of_mem hj]; omega)
    rw [he]
    simpa [select,mon,mul_prod_erase _ _ hi,mul_prod_erase _ _ hj] using
      (Fan.gate (k := 1) (fun _ => Deg.coord i) (fun _ => Deg.coord j) (fun _ => u) (fun _ => v))

theorem parameter_degrees (d : ℕ) :
    (∃ p : Cube (2^d) → F, Layer _ d p ∧ Exact (2^d) p) ∧
    (∃ p : Cube (fanDeg d) → F, Fan _ d p ∧ Exact (2^(d+1)-2) p) ∧ fanDeg 2 = 6 :=
  ⟨⟨_, formula_witness univ (by simp)⟩, ⟨_, fan_witness univ (by simp)⟩, rfl⟩

end RhoFloor.Track74
