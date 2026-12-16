module
public import RhoFloor.Frontier.Track112Marks

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112
open scoped Classical

variable {m h : ℕ}

def agrees (k : ℕ) (x y : Row m) := ∀ i : Fin m, i.val < k → x i = y i

def searchBits (ask : ℕ → Row m → Bool) : ℕ → Row m
  | 0 => fun _ => false
  | k+1 =>
    let x := searchBits ask k
    fun i => if i.val = k then !(ask (k+1) x) else x i

theorem search_correct (P : Row m → Prop) (ask : ℕ → Row m → Bool)
    (spec : ∀ k ≤ m, ∀ x, ask k x = true ↔ ∃ y, agrees k x y ∧ P y)
    (someWord : ∃ y, P y) : P (searchBits ask m) := by
  have inv (k : ℕ) (hk : k ≤ m) : (∃ y, agrees k (searchBits ask k) y ∧ P y) ∧
      ∀ i : Fin m, k ≤ i.val → searchBits ask k i = false := by
    induction k with
    | zero =>
      obtain ⟨y,h⟩ := someWord
      exact ⟨⟨y,by simp [agrees],h⟩,by simp [searchBits]⟩
    | succ k ih =>
      obtain ⟨⟨y,e,p⟩,zero⟩ := ih (by omega)
      constructor
      · by_cases q : ask (k+1) (searchBits ask k) = true
        · obtain ⟨z,hz,v⟩ := (spec _ hk _).mp q
          refine ⟨z,fun i hi => ?_,v⟩
          simp only [searchBits,← hz i hi]
          split
          · rename_i eq; simp [q,zero i eq.ge]
          rfl
        refine ⟨y,fun i hi => ?_,p⟩
        simp only [searchBits]
        split
        · rename_i eq
          have b : y i ≠ false := by
            intro hy
            apply q
            refine (spec _ hk _).mpr ⟨y,fun j hj => ?_,p⟩
            by_cases v : j = i
            · subst j; exact (zero i eq.ge).trans hy.symm
            exact e j (by omega)
          simp [q,b]
        exact e i (by omega)
      intro i hi
      simp only [searchBits,show i.val ≠ k by omega,ite_false]
      exact zero i (by omega)
  obtain ⟨⟨y,e,p⟩,_⟩ := inv m le_rfl
  rwa [show searchBits ask m = y from funext fun i => e i i.isLt]

def missing (eval : Row h → Row (h+1)) (y : Row (h+1)) := ¬ ∃ x, eval x = y

theorem missing_word (eval : Row h → Row (h+1)) : ∃ y, missing eval y := by
  by_contra! bad
  have onto : Function.Surjective eval := fun y => Classical.byContradiction (bad y)
  have c := Fintype.card_le_of_surjective _ onto
  simp only [Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self h)).not_ge c

theorem nested_search (eval : Row h → Row (h+1)) (inner : Row (h+1) → Bool)
    (ask : ℕ → Row (h+1) → Bool)
    (inside : ∀ y, inner y = true ↔ ∃ x, eval x = y)
    (outside : ∀ k ≤ h+1, ∀ x, ask k x = true ↔
      ∃ y, agrees k x y ∧ inner y = false) :
    missing eval (searchBits ask (h+1)) := by
  apply search_correct _ _ _ (missing_word eval)
  intro k hk x
  rw [outside k hk]
  simp only [missing,← inside,Bool.not_eq_true]

-- A one-bit description chooses the first bit. The last bit is the fixed slice.
theorem finite_slices (A : Oracle) :
    let eval : Row 1 → Row 2 := fun x i => if i.val = 0 then x 0 else A [false]
    let inside := fun y : Row 2 => decide (∃ x, eval x = y)
    let ask := fun k x => decide (∃ y, agrees k x y ∧ inside y = false)
    missing eval (searchBits ask 2) := by
  intro eval inside ask
  exact nested_search eval inside ask (by simp [inside]) (by simp [ask])

def advised (test : Row m → Bool) (a : ℕ) (ask : Row a → ℕ → Row m → Bool) :=
  decide (∃ u, test (searchBits (ask u) m) = true)

theorem remove_advice (test : Row m → Bool) (a : ℕ) (ask : Row a → ℕ → Row m → Bool)
    (right : ∃ u, ∀ k ≤ m, ∀ x, ask u k x = true ↔ ∃ y, agrees k x y ∧ test y = true) :
    advised test a ask = true ↔ ∃ y, test y = true := by
  simp only [advised,decide_eq_true_eq]
  obtain ⟨u,hu⟩ := right
  exact ⟨fun ⟨v,hv⟩ => ⟨_,hv⟩,fun w => ⟨u,search_correct _ _ hu w⟩⟩

theorem advice_size (T a c : ℕ) (big : 1 ≤ T) (small : a ≤ c*Nat.log 2 T) :
    Fintype.card (Row a) ≤ T^c := by
  simp only [Row,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

def slices (A : Oracle) (m : ℕ) (j : Fin (m+1)) (x : Row j.val) := A (List.ofFn x)

theorem slice_hardwire (A : Oracle) (C n : ℕ) (q : List Bool) (fit : q.length ≤ C*n) :
    slices A (C*n) ⟨q.length,by omega⟩ q.get = A q := by simp [slices]

theorem slice_size (m : ℕ) : (∑ j ∈ range (m+1), Fintype.card (Row j)) + 1 = 2^(m+1) := by
  induction m with
  | zero => simp [Row]
  | succ m ih =>
    rw [sum_range_succ,pow_succ 2 (m+1)]
    simp only [Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at *
    omega

def pad (B n : ℕ) := 2^(B*n)
def inputCap (T : ℕ) := Nat.clog 2 T * Nat.clog 2 (Nat.clog 2 T)

theorem cap_fit (B n h : ℕ) (size : h+1 ≤ B*n*Nat.clog 2 (n+2))
    (room : n+2 ≤ B*n) : h+1 ≤ inputCap (pad B n) := by
  unfold inputCap pad
  rw [Nat.clog_pow 2 _ (by decide : 1 < 2)]
  exact size.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ room))

theorem dense_spacing (B j N t : ℕ) (hb : 1 ≤ B) (hj : 1 ≤ j)
    (ht : pad B (N+1) ≤ t) :
    ∃ n ≥ N, t ≤ pad B n ∧ pad B n ≤ pad B n ^ j ∧ pad B n ^ j ≤ t^(2*j) := by
  have ex : ∃ n, t ≤ pad B n :=
    ⟨t,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left t hb))⟩
  let n := Nat.find ex
  have lower : N+1 ≤ n := by
    have c : pad B (N+1) ≤ pad B n := ht.trans (Nat.find_spec ex)
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c) hb
  have prev : pad B (n-1) < t := lt_of_not_ge (Nat.find_min ex (by change n-1 < n; omega))
  have base : 2^B ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_right B (Nat.succ_pos N))).trans ht
  refine ⟨n,by omega,Nat.find_spec ex,Nat.le_self_pow (by omega) _,?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have e : pad B n = pad B (n-1)*2^B := by
    unfold pad
    rw [← pow_add,← Nat.mul_succ,show (n-1).succ = n by omega]
  rw [e,pow_two]
  exact Nat.mul_le_mul prev.le base

end RhoFloor.Track118
