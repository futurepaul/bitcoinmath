module

public import RhoFloor.Frontier.Track77Product
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Bottleneck
open Finset

variable {n : ℕ}

abbrev MatrixBits (n : ℕ) := Fin n → Fin n → ZMod 2
abbrev Packet := ZMod 2 × ZMod 2

/-- The four kinds of unit links, in the order input, collector,
distributor, output. The side packet uses both coordinates. -/
inductive Link (n : ℕ)
  | feed (i : Fin n)
  | neck
  | fan (j : Fin n)
  | side (i j : Fin n) (ne : i ≠ j)

def layers : Link n → ℕ × ℕ
  | .feed _ => (0,1)
  | .neck => (1,2)
  | .fan _ => (2,3)
  | .side .. => (0,3)

theorem acyclic (e : Link n) : (layers e).1 < (layers e).2 := by cases e <;> norm_num [layers]

def collect (x : Fin n → Packet) : Packet := (∑ i, (x i).1, 0)

def encode (x : MatrixBits n) : Link n → Packet
  | .feed i => (x i i, 0)
  | .neck => collect (fun i => (x i i, 0))
  | .fan _ => collect (fun i => (x i i, 0))
  | .side i j _ => (x i j,x i i)

theorem one_pass (x : MatrixBits n) (j : Fin n) :
    encode x .neck = collect (fun i => encode x (.feed i)) ∧
    encode x (.fan j) = encode x .neck := ⟨rfl,rfl⟩

def received (x : MatrixBits n) (j i : Fin n) : Packet :=
  if h : i = j then 0 else encode x (.side i j h)

def decode (j : Fin n) (fan : Packet) (s : Fin n → Packet) (i : Fin n) :=
  if i = j then fan.1 - ∑ k, (s k).2 else (s i).1

theorem recover (x : MatrixBits n) (i j : Fin n) :
    decode j (encode x (.fan j)) (received x j) i = x i j := by
  by_cases e : i = j
  · subst i
    simp only [decode, ↓reduceIte,encode,collect,sub_eq_iff_eq_add]
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun k => (received x j k).2)
      (mem_univ j)]
    simp only [received,↓reduceDIte,Prod.snd_zero,zero_add,add_right_inj]
    exact sum_congr rfl fun a ha => by simp [mem_erase.mp ha |>.1,encode]
  simp [decode,received,e,encode]

/-- Every directed path from an input to an output is either a side edge or the three-edge path via
the neck. Its mass is recorded by the first two fields. -/
structure Directed (n : ℕ) (r : ℚ) where
  direct : Fin n → Fin n → ℚ
  via : Fin n → Fin n → ℚ
  split : ∀ i j, direct i j + via i j = r
  missing : ∀ i, direct i i = 0
  side : ∀ i j, 0 ≤ direct i j ∧ direct i j ≤ 1
  nonneg : ∀ i j, 0 ≤ via i j
  neck : ∑ i, ∑ j, via i j ≤ 1

theorem directed_upper {r : ℚ} (f : Directed n r) : n * r ≤ 1 := by
  have h : (∑ _i : Fin n, r) ≤ ∑ i, ∑ j, f.via i j := by
    apply sum_le_sum
    intro i _
    have e := f.split i i
    rw [f.missing,zero_add] at e
    apply e.ge.trans
    exact single_le_sum (fun j _ => f.nonneg i j) (mem_univ _)
  simpa using h.trans f.neck

theorem directed_exact (hn : 3 ≤ n) :
    Nonempty (Directed n (1 / n)) ∧ (n : ℚ) * (1 / n) = 1 := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0:ℚ) < n := by linarith
  refine ⟨⟨⟨fun i j => if i = j then 0 else 1/n,fun i j => if i = j then 1/n else 0,
    fun i j => ?_,fun i => ?_,fun i j => ?_,fun i j => ?_,?_⟩⟩, by field_simp⟩
  · split <;> simp
  · simp
  · split
    · simp
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by simpa using h)⟩
  · split <;> positivity
  simp [hp.ne']

def choices (i j : Fin n) := (univ.erase i).erase j
def sideRate (n : ℕ) : ℚ := ((n:ℚ)*(n-1)+3) / (n+2) / n
def detour (n : ℕ) : ℚ := ((n:ℚ)-1) / (n*(n+2)*(n-2))

/-- The diagonal share left over after the neck goes along
x_i, y_j, x_k, y_i for j distinct from i and k distinct from both. -/
def diagonal (i : Fin n) :=
  1/(n:ℚ) + ∑ j ∈ univ.erase i, ∑ _k ∈ choices i j, detour n

/-- Three appearances of a fixed side edge x_a,y_b, respectively first,
reversed in the middle, and last. The free vertex avoids a and b. -/
def sideLoad (a b : Fin n) :=
  sideRate n + (∑ _k ∈ choices a b, detour n) +
    (∑ _i ∈ choices a b, detour n) + (∑ _j ∈ choices a b, detour n)

private theorem count {i j : Fin n} (ne : i ≠ j) (hn : 3 ≤ n) :
    ((choices i j).card : ℚ) = n-2 := by
  have : (choices i j).card + 2 = n := by
    unfold choices
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have he : ((choices i j).card : ℚ) + 2 = n := by exact_mod_cast this
  linarith

theorem undirected (hn : 3 ≤ n) :
    0 < detour n ∧ (∀ i : Fin n, diagonal i = sideRate n) ∧
    (∀ i j : Fin n, i ≠ j → sideLoad i j = 1) ∧
    (n:ℚ)*sideRate n = (n*(n-1:ℚ)+3)/(n+2) ∧ (n:ℚ)/2 < n * sideRate n := by
  have hp : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3 : (3:ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℚ) < n-2 := by linarith
  have h1 : (0:ℚ) < n-1 := by linarith
  refine ⟨by unfold detour; positivity,?_,?_,?_,?_⟩
  · intro i
    unfold diagonal
    have he (j) (hj : j ∈ univ.erase i) :
        (∑ _k ∈ choices i j, detour n) = (n-2:ℚ) * detour n := by
      rw [sum_const,nsmul_eq_mul,count (mem_erase.mp hj).1.symm hn]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
    unfold sideRate detour
    field_simp
    ring
  · intro i j h
    simp only [sideLoad,sum_const,nsmul_eq_mul,count h hn,sideRate,detour]
    field_simp
    ring
  · unfold sideRate
    field_simp
  unfold sideRate
  field_simp
  nlinarith [sq_nonneg ((n:ℚ)-2)]

end RhoFloor.Track85.Bottleneck
