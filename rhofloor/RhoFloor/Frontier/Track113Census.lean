module
public import RhoFloor.Frontier.Track113Differences
public import RhoFloor.Frontier.Track104Hierarchy
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section
namespace RhoFloor.Track113
open Finset
open scoped Classical

-- A_j uses zero-based j. The second block includes j = 0.
def certified (S : Finset ℕ) (post : Finset ℕ → Bool) (j : ℕ) : Prop :=
  j < #S ∨ ∃ T ⊆ S, #T = j ∧ post T = true

theorem certified_iff (S : Finset ℕ) (post : Finset ℕ → Bool) (j : ℕ) :
    certified S post j ↔ j < #S + (post S).toNat := by
  constructor
  · rintro (h|⟨T,h,e,t⟩)
    · omega
    rcases (card_le_card h).eq_or_lt with a|a
    · rw [eq_of_subset_of_card_le h a.ge] at t
      rw [t]; simp; omega
    omega
  intro h
  by_cases e : j < #S
  · exact .inl e
  exact .inr ⟨S,Subset.rfl,by cases u : post S <;> simp [u] at h <;> omega,
    by cases u : post S <;> simp [u] at h <;> first | rfl | omega⟩

abbrev Index (q : ℕ) := Fin q ⊕ Fin (q+1)
def question {q : ℕ} (S : Finset ℕ) (post : Finset ℕ → Bool) : Index q → ℕ
  | .inl j => if j.val < #S then 1 else 0
  | .inr j => if certified S post j then 1 else 0

theorem census_size (q : ℕ) : Fintype.card (Index q) = 2*q+1 := by simp [Index]; omega

theorem threshold_sum (q c : ℕ) (le : c ≤ q) :
    (∑ j : Fin q, if j.val < c then 1 else 0 : ℕ) = c := by
  have eq : (range q).filter (· < c) = range c := by ext i; simp; omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < c then 1 else 0)]
  simp [eq]

theorem exact_census (q : ℕ) (S : Finset ℕ) (h : #S ≤ q) (post : Finset ℕ → Bool) :
    (∑ j : Index q, question S post j) = 2*#S + (post S).toNat := by
  rw [Fintype.sum_sum_type]
  simp only [question,certified_iff,threshold_sum q _ h,
    threshold_sum (q+1) (#S+(post S).toNat) (by cases post S <;> simp <;> omega)]
  omega

theorem census_round (q : ℕ) (S : Finset ℕ) (h : #S ≤ q) (post : Finset ℕ → Bool)
    (count : Index q → ℕ) (D : ℕ) (_hd : 0 < D)
    (near : ∀ j, |(count j:ℝ)/D-question S post j| ≤ 1/(10*(2*(q:ℝ)+1))) :
    |((∑ j, count j : ℕ):ℝ)/D-(2*#S+(post S).toNat : ℕ)| ≤ 1/10 ∧
    (round (((∑ j, count j : ℕ):ℝ)/D)).toNat % 2 = (post S).toNat := by
  have e := (abs_sum_le_sum_abs (fun j => (count j:ℝ)/D-question S post j) univ).trans
    (sum_le_sum fun i _ => near i)
  rw [sum_sub_distrib,sum_const,card_univ,census_size,nsmul_eq_mul] at e
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,exact_census q S h] at e
  have a : |((∑ j, count j : ℕ):ℝ)/D-(2*#S+(post S).toNat : ℕ)| ≤ 1/10 := by
    rw [div_eq_mul_inv]
    apply e.trans_eq
    push_cast
    field_simp
  have b : round (((∑ j, count j : ℕ):ℝ)/D) = ((2*#S+(post S).toNat : ℕ) : ℤ) := by
    rw [round_eq_iff,Set.mem_Ico,Int.cast_natCast]
    exact ⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp a).2]⟩
  refine ⟨a,?_⟩
  rw [b,Int.toNat_natCast]
  cases post S <;> simp

abbrev Input := Σ n : ℕ, Fin (2^n)
abbrev Language := Input → Bool
abbrev Counter := Input → ℕ
abbrev Answers := Input → Finset ℕ
abbrev After := Input → Finset ℕ → Bool
abbrev Test := Input → ℕ → Bool

-- Machine classes can carry their own designated advice. One count,
-- and one allowed postprocessor taking that count, suffice for Few.
def Few (counts : Set Counter) (tests : Set Test) : Set Language :=
  {L | ∃ a ∈ counts, ∃ t ∈ tests, (∃ k : ℕ, ∀ x, a x ≤ (x.1+2)^k) ∧ ∀ x, L x = t x (a x)}

def Parallel (queries : Set Answers) (posts : Set After) : Set Language :=
  {L | ∃ S ∈ queries, ∃ p ∈ posts, (∃ k : ℕ, ∀ x, #(S x) ≤ (x.1+2)^k) ∧ ∀ x, L x = p x (S x)}

def parityTest (D : ℕ → ℕ) : Test :=
  fun x j => decide ((round ((j:ℝ)/D x.1)).toNat % 2 = 1)

-- The compiler premise applies only to the indexed NP predicate, before summing.
def IndexedThinning (counts : Set Counter) (tests : Set Test) (S : Answers) (p : After) (k : ℕ) :=
  ∃ D : ℕ → ℕ, ∃ a : (x : Input) → Index ((x.1+2)^k) → ℕ,
    (∀ n, 0 < D n) ∧ (∀ x j, |(a x j:ℝ)/D x.1 - question (S x) (p x) j| ≤
      1/(10*(2*(((x.1+2)^k : ℕ):ℝ)+1))) ∧
    (fun x => ∑ j, a x j) ∈ counts ∧ parityTest D ∈ tests ∧
    ∃ c : ℕ, ∀ x j, a x j ≤ (x.1+2)^c

theorem few_parallel (counts : Set Counter) (tests : Set Test)
    (queries : Set Answers) (posts : Set After)
    (thresholds : ∀ a ∈ counts, (∃ k : ℕ, ∀ x, a x ≤ (x.1+2)^k) → (fun x => range (a x)) ∈ queries)
    (read : ∀ p ∈ tests, (fun x S => p x #S) ∈ posts)
    (thin : ∀ S ∈ queries, ∀ p ∈ posts, ∀ k : ℕ, (∀ x, #(S x) ≤ (x.1+2)^k) →
      IndexedThinning counts tests S p k) :
    Few counts tests = Parallel queries posts := by
  apply Set.Subset.antisymm
  · rintro L ⟨a,ha,t,ht,b,e⟩
    refine ⟨_,thresholds a ha b,_,read t ht,?_,?_⟩
    · simpa using b
    · simpa using e
  rintro L ⟨S,hS,p,hp,⟨k,hk⟩,e⟩
  obtain ⟨D,a,hd,near,c,t,r,hr⟩ := thin _ hS _ hp k hk
  refine ⟨_,c,_,t,⟨k+2+r,?_⟩,?_⟩
  · intro x
    have h := sum_le_sum (s := univ) fun j _ => hr x j
    rw [sum_const,card_univ,census_size,smul_eq_mul] at h
    rw [pow_add,pow_add]
    apply h.trans
    apply Nat.mul_le_mul_right
    have u : 1 ≤ (x.1+2)^k := Nat.one_le_pow _ _ (by omega)
    have v := Nat.pow_le_pow_left (show 2 ≤ x.1+2 by omega) 2
    exact le_trans (show _ ≤ (x.1+2)^k*2^2 by omega) (Nat.mul_le_mul_left _ v)
  intro x
  have out := (census_round _ _ (hk x) (p x) (a x) _ (hd x.1) (near x)).2
  rw [e,parityTest,out]
  cases p x (S x) <;> decide

-- Track 104 supplies the simultaneous affine hashes and a signed sum and
-- product calculus. Unroll every net into an integer gap with a size charge.
open RhoFloor.Track104 in
theorem ph_gap {X : Type} [Fintype X] {p : Ports X} {n : ℕ} (k B : ℕ)
    (b : Bool) (V : X → Prop) (h : level k B b X p V)
    (size : Fintype.card X ≤ 2^n) (z : p (fun _ => 0))
    (gap : Calculus) (closed : Rules gap) :
    gap X p (polyCost k B n) (fun x => ind (V x)) :=
  hierarchy k B b V h size z gap closed

theorem ph_cost (k : ℕ) (B : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n, Q.eval n = Track104.polyCost k (B.eval n) n :=
  Track104.cost_polynomial k B

-- Advice may be wrong. A proposed candidate must pass all universal checks.
theorem uniform_third {U V W A : Type} (R : U → V → W → Prop) (guess : A → U → V)
    (prefixes : ∃ a, ∀ u, (∃ v, ∀ w, R u v w) → ∀ w, R u (guess a u) w) :
    (∀ u, ∃ v, ∀ w, R u v w) ↔ ∃ a, ∀ u w, R u (guess a u) w := by
  obtain ⟨a,ok⟩ := prefixes
  exact ⟨fun h => ⟨a,fun u => ok u (h u)⟩,by rintro ⟨b,h⟩ u; exact ⟨_,h u⟩⟩

end RhoFloor.Track113
