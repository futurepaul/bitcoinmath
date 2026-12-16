module
public import RhoFloor.Frontier.Track114Forest
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Filter
variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

inductive Read (A : Set (V → Bit)) : (V → Bit) → Prop where
  | raw {f : V → Bit} (aff : Degree 1 f) : Read A f
  | wire {f : V → Bit} (mem : f ∈ A) : Read A f
  | add {f g : V → Bit} (l : Read A f) (r : Read A g) : Read A (fun x => f x+g x)

/-- An ordered product prefix, with all raw coordinates still available. -/
inductive Cone (V : Type) [AddCommGroup V] : ℕ → Set (V → Bit) → Prop where
  | empty : Cone V 0 ∅
  | step {n : ℕ} {A : Set (V → Bit)} {f g : V → Bit}
      (past : Cone V n A) (l : Read A f) (r : Read A g) :
      Cone V (n+1) (insert (fun x => f x*g x) A)

omit [FiniteDimensional Bit V] in
theorem read_small {A : Set (V → Bit)} {f : V → Bit} (read : Read A f)
    {S : Slice V} {d : ℕ} (pos : 1 ≤ d) (wires : ∀ g ∈ A, small S d g) : small S d f := by
  induction read with
  | raw h => exact ⟨_,degree_raise h pos,fun _ _ => rfl⟩
  | wire h => exact wires _ h
  | add _ _ l r => exact add_small l r

theorem linearize {H : ℕ} {A : Set (V → Bit)} (cone : Cone V H A) (x y : V) :
    ∃ S : Slice V, finrank Bit V ≤ dim S+H ∧ x ∈ pts S ∧ y ∈ pts S ∧
      ∀ g ∈ A, small S 1 g := by
  induction cone with
  | empty => exact ⟨(0,⊤),by simp [dim],by simp [pts],by simp [pts],by simp⟩
  | step _ l r ih =>
    obtain ⟨S,c,p,q,w⟩ := ih
    obtain ⟨T,sub,d,a,b,f⟩ := two_point (read_small l le_rfl w) (read_small r le_rfl w) p q
    refine ⟨T,by omega,a,b,?_⟩
    rintro g (rfl|mem)
    · exact f
    exact restrict_small (w _ mem) sub

/-- The ancestor closure occupies H vertices. The remaining products are
given as a sum of disjoint trees over raw and previously cleared leaves. -/
def Description (f : V → Bit) (H n : ℕ) : Prop :=
  ∃ A, Cone V H A ∧ ∀ S : Slice V, (∀ g ∈ A, small S 1 g) →
    ∃ t B, Forest S t n B ∧ Read (A ∪ B) f

theorem codimension {f : V → Bit} {H n : ℕ} (desc : Description f H n) (K : ℕ) :
    ∃ S : Slice V, small S (K+1) f ∧
      2*(K+1)*finrank Bit V ≤ 2*(K+1)*(dim S+H)+(K+2)*n := by
  obtain ⟨A,cone,forest⟩ := desc
  obtain ⟨T,c,_,_,h⟩ := linearize cone 0 0
  obtain ⟨t,B,tree,read⟩ := forest T h
  obtain ⟨S,r,sub,_,cost,w⟩ := forest_restriction tree K (T := T) Set.Subset.rfl
  refine ⟨S,read_small read (by omega) ?_,?_⟩
  · intro g mem
    exact mem.elim (fun hg => raise_small (restrict_small (h _ hg) sub) (by omega)) (w g)
  unfold credit at cost
  nlinarith [Nat.mul_le_mul_left (2*(K+1)) c]

def Disperses (f : V → Bit) (k : ℕ) :=
  ∀ (x : V) (U : Submodule Bit V) (W : Submodule Bit U), finrank Bit W = k →
    ∃ y ∈ W, f (y.val+x) ≠ f x

theorem restricted_bound {f : V → Bit} {H n k : ℕ} (desc : Description f H n)
    (hard : Disperses f k) (K : ℕ) :
    2*(K+1)*finrank Bit V ≤ (K+1)*(2*H+n+2*flatCost k (K+1))+n := by
  obtain ⟨S,⟨g,deg,eq⟩,cost⟩ := codimension desc K
  have le : dim S ≤ flatCost k (K+1) := by
    by_contra! h
    have d := degree_map (degree_shift _ _ deg S.1) S.2.subtype (map_add _)
    obtain ⟨W,r,same⟩ := constant_subflat d k h
    obtain ⟨y,hy,ne⟩ := hard S.1 S.2 W r
    apply ne
    rw [eq _ (by simp [pts]),eq _ (anchor S)]
    simpa using same y hy
  nlinarith [Nat.mul_le_mul_left (2*(K+1)) le]

theorem log_growth (C D L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ C*Nat.log 2 n, L*flatCost k (D+1) ≤ n := by
  let A := L*(1+(D+1)*(D+1))*(C+1)^(D+1)
  have t := tendsto_pow_const_div_const_pow_of_one_lt (D+1) (by norm_num : (1:ℝ) < 2)
  have e := t.eventually (gt_mem_nhds (show (0:ℝ) < 1/((A:ℝ)+1) by positivity))
  obtain ⟨m,hm⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop (2^(m+1))] with n hn
  let j := Nat.log 2 n
  have hj : m+1 ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have p := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (hm j (by omega))
  have bound : A*j^(D+1) ≤ 2^j := by
    exact_mod_cast (show (A:ℝ)*j^(D+1) ≤ 2^j by nlinarith [show (0:ℝ) ≤ j^(D+1) by positivity])
  intro k hk
  let w := (C+1)*j
  have pos : 1 ≤ w := Nat.mul_pos (by omega : 0 < C+1) (by omega : 0 < j)
  have kw : k ≤ w := hk.trans (Nat.mul_le_mul_right j (by omega))
  have a : k ≤ w^(D+1) := kw.trans (Nat.le_self_pow (by omega) _)
  have b : (∑ i ∈ range (D+1), k.choose i) ≤ (D+1)*w^(D+1) := by
    simpa using sum_le_sum (s := range (D+1)) (f := fun i => k.choose i)
      (g := fun _ => w^(D+1)) (fun i hi => (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left kw i).trans (Nat.pow_le_pow_right pos (mem_range.mp hi).le)))
  apply le_trans _ (bound.trans (Nat.pow_log_le_self 2 (show n ≠ 0 from (lt_of_lt_of_le (by positivity) hn).ne')))
  unfold flatCost A
  rw [mul_assoc (L*_ : ℕ),← mul_pow]
  change _ ≤ _ * w^(D+1)
  nlinarith [Nat.mul_le_mul_left L a,Nat.mul_le_mul_left (L*(D+1)) b]

/-- Uniform little-o in natural units. For every L the deficit is at most N/L. -/
theorem uniform_forest (F : ∀ n, Cube n → Bit) (k : ℕ → ℕ) (C : ℕ)
    (logarithmic : ∀ᶠ n : ℕ in atTop, k n ≤ C*Nat.log 2 n)
    (hard : ∀ᶠ n : ℕ in atTop, Disperses (F n) (k n)) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H n, Description (F N) H n →
      L*(2*N) ≤ L*((H+n)+H)+N := by
  filter_upwards [logarithmic,hard,log_growth C (4*L) (4*L)] with N logN h e
  intro H n desc
  have cost := restricted_bound desc h (4*L)
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at cost
  have smallCost := e _ logN
  by_cases high : 2*N ≤ H+n+H
  · exact (Nat.mul_le_mul_left L high).trans (by omega)
  have hn : n ≤ 2*N := by omega
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left (4*L+1) bad.le,Nat.mul_le_mul_left (4*L+1) smallCost,
    Nat.mul_le_mul_left L hn]

theorem trace_fanout_one (F : ∀ n, Cube n → Bit) (k : ℕ → ℕ) (C : ℕ)
    (logarithmic : ∀ᶠ n : ℕ in atTop, k n ≤ C*Nat.log 2 n)
    (hard : ∀ᶠ n : ℕ in atTop, Disperses (F n) (k n)) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s, Description (F N) 0 s → L*(2*N) ≤ L*s+N := by
  filter_upwards [uniform_forest F k C logarithmic hard L] with N h
  simpa using h 0

end
end RhoFloor.Track114
