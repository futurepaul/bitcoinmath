module
public import RhoFloor.Frontier.Track111Paths

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

def bisect (test : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel+1 =>
    let m := (lo+hi)/2
    if test m then bisect test m hi fuel else bisect test lo m fuel

theorem screen_correct (test : ℕ → Bool) (cut : ℕ) (rule : ∀ i, test i = true ↔ i < cut)
    (fuel lo hi : ℕ) (l : lo < cut) (r : cut ≤ hi) (room : hi-lo ≤ 2^fuel) :
    bisect test lo hi fuel = cut := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at room; rw [bisect]; omega
  | succ fuel ih =>
    rw [pow_succ] at room
    rw [bisect]
    simp only [rule]
    split <;> apply ih <;> omega

theorem aggregate_screen (D : ℕ) (printed : ℕ → Prop) (yes : ℕ → Bool)
    (query : ∀ i, yes i = true ↔ ∀ j < i, printed j) :
    ∃ k ≤ D, bisect yes 0 (D+1) (Nat.clog 2 (D+1)) = k+1 ∧
      (∀ j < k, printed j) ∧ (k = D ∨ ¬printed k) := by
  classical
  by_cases e : ∀ i, printed i
  · have all : ∀ n lo hi, bisect yes lo hi n = hi := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih => intro lo hi; rw [bisect]; simp [query,e,ih]
    exact ⟨D,le_rfl,all _ _ _,fun i _ => e i,.inl rfl⟩
  push Not at e
  let m := Nat.find e
  have earlier : ∀ j < m, printed j := fun j hj => by
    by_contra p
    exact (Nat.not_le.mpr hj) (Nat.find_min' e p)
  have rule : ∀ i, yes i = true ↔ i < m+1 := by
    intro i
    rw [query]
    exact ⟨fun h => by
      by_contra! large
      exact Nat.find_spec e (h m large), fun h j hj => earlier j (by omega)⟩
  by_cases hm : m ≤ D
  · exact ⟨m,hm,screen_correct _ _ rule _ _ _ (by omega) (by omega)
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (D+1)),earlier,.inr (Nat.find_spec e)⟩
  have all : ∀ n lo, lo ≤ D → bisect yes lo (D+1) n = D+1 := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro lo h
      rw [bisect]
      simp only [rule]
      split
      · apply ih; omega
      omega
  exact ⟨D,le_rfl,all _ _ (by omega),fun j hj => earlier j (by omega),.inl rfl⟩

theorem answer_tapes {Y : Type} [DecidableEq Y] {k : ℕ} (print : (Fin k → Bool) → Y)
    (actual : Fin k → Bool) : print actual ∈ univ.image print ∧
    (univ.image print).card ≤ 2^k :=
  ⟨mem_image_of_mem _ (mem_univ _),by simpa [Fintype.card_fun] using (card_image_le (s := univ) (f := print))⟩

theorem remote_point {X : Type} (charge dist : X → ℕ) (s radius : ℕ)
    (correction : ∀ x, dist x ≤ radius → ∃ c, 2*(c+1) ≤ s ∧ s < charge x + c + 1) :
    ∀ x, charge x ≤ s/2 → radius < dist x := by
  intro x h
  by_contra! near
  obtain ⟨_,a,b⟩ := correction x near
  omega

/-- Tables are indexed by root-to-leaf choices. -/
def grow {X : Type} (G : X → Bool → X) : (n : ℕ) → X → (Fin n → Bool) → X
  | 0, x, _ => x
  | n+1, x, a => grow G n (G x (a 0)) (fun i => a i.succ)

theorem invert_tree {X : Type} (G : X → Bool → X) (d : ℕ)
    (leaves : (Fin d → Bool) → X) :
    (∃ y, ∀ x, G x ≠ y) ∨ ∃ x, grow G d x = leaves := by
  by_cases fail : ∃ y, ∀ x, G x ≠ y
  · exact .inl fail
  push Not at fail
  right
  induction d with
  | zero =>
    refine ⟨leaves Fin.elim0,funext fun a => ?_⟩
    exact congrArg leaves (Subsingleton.elim _ _)
  | succ d ih =>
    choose y h using fun b => ih (fun a => leaves (Fin.cons b a))
    obtain ⟨x,hx⟩ := fail y
    refine ⟨x,funext fun a => ?_⟩
    rw [grow,hx,h]
    exact congrArg leaves (by funext i; cases i using Fin.cases <;> simp)

theorem doubling_hole {X : Type} (G : X → Bool → X) (d g u s : ℕ)
    (charge : ((Fin d → Bool) → X) → ℕ) (leaves : (Fin d → Bool) → X)
    (simulate : ∀ x, charge (grow G d x) ≤ d*(g+3*u))
    (budget : d*(g+3*u) ≤ s) (hard : s < charge leaves) :
    ∃ y, ∀ x, G x ≠ y := by
  rcases invert_tree G d leaves with h|⟨x,h⟩
  · exact h
  exact (not_lt.mpr ((simulate x).trans budget) (h.symm ▸ hard)).elim

def stretch {X : Type} (G : X → X × Bool) : (n : ℕ) → X → X × (Fin n → Bool)
  | 0, x => (x,Fin.elim0)
  | n+1, x =>
    let y := stretch G n (G x).1
    (y.1,Fin.cons (G x).2 y.2)

theorem invert_chain {X : Type} (G : X → X × Bool) (n : ℕ) (z : X × (Fin n → Bool))
    (miss : ∀ x, stretch G n x ≠ z) : ∃ y, ∀ x, G x ≠ y := by
  by_contra! onto
  suffices Function.Surjective (stretch G n) by
    obtain ⟨x,h⟩ := this z
    exact miss x h
  clear z miss
  induction n with
  | zero =>
    rintro ⟨x,b⟩
    exact ⟨x,Prod.ext rfl (Subsingleton.elim _ _)⟩
  | succ n ih =>
    rintro ⟨x,b⟩
    obtain ⟨u,hu⟩ := ih (x,fun i => b i.succ)
    obtain ⟨w,hw⟩ := onto (u,b 0)
    refine ⟨w,?_⟩
    simp only [stretch,hw,hu]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

theorem inversion_budget (u d g s : ℕ) (calls : ℕ → ℕ) (empty : calls 0 = 0)
    (branch : ∀ i, calls (i+1) ≤ 2*calls i+(u+1)) (price : d*u*(g+3) ≤ s) :
    calls d ≤ (2^d-1)*(u+1) ∧ d*(u*g+3*u) ≤ s ∧
    (∑ _ : Fin u, (u+1)) = u*(u+1) := by
  have a (n : ℕ) : calls n + (u+1) ≤ 2^n*(u+1) := by
    induction n with
    | zero => simp [empty]
    | succ n ih => rw [pow_succ]; linarith [branch n]
  refine ⟨?_,by linarith,by simp⟩
  rw [Nat.sub_mul,one_mul]
  have := a d
  omega

theorem padded_mass {X : Type} [Fintype X] (bit : X → Bool) (n : ℕ) :
    (univ.filter fun z : (Fin n → Bool) × X => (∀ i, z.1 i = false) ∧ bit z.2).card *
      2^n ≤ Fintype.card ((Fin n → Bool) × X) := by
  let S := univ.filter fun z : (Fin n → Bool) × X => (∀ i, z.1 i = false) ∧ bit z.2
  have h : S.card ≤ Fintype.card X := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy e
    exact Prod.ext (funext fun i => ((mem_filter.mp hx).2.1 i).trans
      ((mem_filter.mp hy).2.1 i).symm) e
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left _ h

theorem range_test {M D : ℕ} (words : Fin D → Fin M → Bool) (x : Fin M → Bool) :
    (x ∉ Set.range words ↔ ∀ i, ∃ j, words i j ≠ x j) ∧
      D*(2*M+1)+1 ≤ 3*(M+1)*(D+1) := by
  constructor
  · simp [Set.mem_range,funext_iff]
  nlinarith

end RhoFloor.Track111
