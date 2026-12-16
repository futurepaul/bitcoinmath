module
public import RhoFloor.Frontier.Track118Shifts
public import RhoFloor.Frontier.Track118Separation
public import RhoFloor.Frontier.Track118Toeplitz

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105

theorem cover_sound {b k : ℕ} (S : Finset (Cube b)) (seed : Seed b k)
    (vs : List (Cube k)) (small : 2^vs.length ≤ k+1)
    (yes : translates (S.image (hashWord seed)) vs = univ) :
    2^k ≤ #S*(k+1) := by
  have h := translate_cost (S.image (hashWord seed)) vs
  rw [yes,card_univ] at h
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 by decide] at h
  exact h.trans (Nat.mul_le_mul card_image_le small)

def accepted (b : ℕ) (answer : ℕ → Bool) := (range (b+1)).filter fun i => answer i

def approximate (b : ℕ) (answer : ℕ → Bool) :=
  if h : (accepted b answer).Nonempty then 16*2^((accepted b answer).max' h) else 0

theorem estimate_factor (b C : ℕ) (answer : ℕ → Bool) (capacity : C ≤ 2^b)
    (first : answer 0 = true ↔ 0 < C)
    (sound : ∀ k ≤ b, answer k = true → 2^k ≤ C*(k+1))
    (complete : ∀ k ≤ b, 8*2^k ≤ C → answer k = true) :
    (approximate b answer = 0 ↔ C = 0) ∧ C ≤ approximate b answer ∧
      approximate b answer ≤ 16*(b+1)*C := by
  unfold approximate
  split
  · rename_i h
    let k := (accepted b answer).max' h
    have p : k ∈ accepted b answer := max'_mem ..
    obtain ⟨r,y⟩ := mem_filter.mp p
    have le := Nat.le_of_lt_succ (mem_range.mp r)
    have low := sound k le y
    have cp : 0 < C := Nat.pos_of_ne_zero (by
      intro e; rw [e,zero_mul] at low; exact (by positivity : 0 < 2^k).not_ge low)
    have bound : C ≤ 16*2^k := by
      by_cases atTop : k = b
      · rw [atTop]; omega
      by_contra! more
      have a := complete (k+1) (by omega) (by rw [pow_succ]; omega)
      have next : k+1 ∈ accepted b answer := mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩
      exact (Nat.lt_succ_self k).not_ge (le_max' _ _ next)
    exact ⟨by simp [cp.ne'],bound,by change 16*2^k ≤ _; nlinarith [Nat.mul_le_mul_left C le]⟩
  rename_i h
  have zero : C = 0 := by
    by_contra! ne
    exact h ⟨0,mem_filter.mpr ⟨by simp,first.mpr (Nat.pos_of_ne_zero ne)⟩⟩
  simp [zero]

theorem three_calls {O Y X : Type} (sat : Language) (P : Algorithm) (T j : ℕ)
    (R : O → Y → X → Prop) (inner : O → Y → Row T) (middle : O → Row (T^j))
    (outer : Row (T^(j^2)))
    (inside : ∀ o y, sat T (inner o y) ↔ ∃ x, R o y x)
    (counter : ∀ o, sat _ (middle o) ↔ ∃ y, P _ (inner o y) = false)
    (outside : sat _ outer ↔ ∃ o, P _ (middle o) = false)
    (one : Correct sat P T) (two : Correct sat P (T^j)) (three : Correct sat P (T^(j^2))) :
    P _ outer = true ↔ ∃ o, ∀ y, ∃ x, R o y x := by
  rw [three,outside]
  unfold Correct at one two
  simp only [← Bool.not_eq_true,two,counter,one,inside,not_exists]
  push Not
  rfl

theorem conditional_count (sat : Language) (P : Algorithm) (T j b C : ℕ)
    (answer : ℕ → Bool) (test : ℕ → Prop)
    (correct : ∀ t, Correct sat P t)
    (compiled : Correct sat P T → Correct sat P (T^j) → Correct sat P (T^(j^2)) →
      ∀ k ≤ b, answer k = true ↔ test k)
    (capacity : C ≤ 2^b) (first : test 0 ↔ 0 < C)
    (sound : ∀ k ≤ b, test k → 2^k ≤ C*(k+1))
    (complete : ∀ k ≤ b, 8*2^k ≤ C → test k) :
    (approximate b answer = 0 ↔ C = 0) ∧ C ≤ approximate b answer ∧
      approximate b answer ≤ 16*(b+1)*C := by
  have h := compiled (correct _) (correct _) (correct _)
  exact estimate_factor b C answer capacity ((h 0 (Nat.zero_le _)).trans first)
    (fun k hk y => sound k hk ((h k hk).mp y))
    (fun k hk n => (h k hk).mpr (complete k hk n))

theorem long_increment (b q : ℕ) (long : Nat.clog 2 ((16*(b+1))^3) ≤ q) :
    (16*(b+1))^100 ≤ 2^(49*q) := by
  have cube : (16*(b+1))^3 ≤ 2^q :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) long)
  calc
    _ ≤ (16*(b+1))^(3*49) := Nat.pow_le_pow_right (by positivity) (by decide)
    _ = ((16*(b+1))^3)^49 := pow_mul _ _ _
    _ ≤ (2^q)^49 := Nat.pow_le_pow_left cube _
    _ = _ := by rw [← pow_mul, Nat.mul_comm q]

theorem one_sided_singleton (C b M : ℕ) (shrink : C^100*2^(51*M) ≤ (2^b)^100)
    (room : 2*b ≤ M) (nonempty : 0 < M) : C = 0 := by
  by_contra! ne
  rw [← pow_mul] at shrink
  have bad := (Nat.le_mul_of_pos_left _ (show 0 < C^100 by positivity)).trans shrink
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show b*100 < 51*M by omega)).not_ge bad

theorem dense_three (sat : Language) (P : Algorithm) (B j : ℕ) (hb : 1 ≤ B) (hj : 1 ≤ j)
    (bad : ∀ᶠ n in Filter.atTop,
      ¬(Correct sat P (pad B n) ∧ Correct sat P (pad B n ^ j) ∧
        Correct sat P (pad B n ^ (j^2)))) : Dense sat P := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 bad
  have sq : 1 ≤ j^2 := by nlinarith
  refine ⟨2*(j^2),by omega,Filter.eventually_atTop.2 ⟨pad B (N+1),fun t ht => ?_⟩⟩
  obtain ⟨n,hn,lo,mid,hi⟩ := dense_spacing B (j^2) N t hb sq ht
  by_cases one : Correct sat P (pad B n)
  · by_cases two : Correct sat P (pad B n ^ j)
    · exact ⟨_,lo.trans mid,hi,fun three => hN n hn ⟨one,two,three⟩⟩
    exact ⟨_,lo.trans (Nat.le_self_pow (by omega) _),
      (Nat.pow_le_pow_right (by unfold pad; positivity) (show j ≤ j^2 by nlinarith)).trans hi,two⟩
  exact ⟨_,lo,mid.trans hi,one⟩

end RhoFloor.Track118
