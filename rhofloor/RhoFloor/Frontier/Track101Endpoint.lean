module
public import RhoFloor.Frontier.Track101Fourier
public import RhoFloor.Frontier.Track101Forest
public import RhoFloor.Frontier.Track101Descent
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Finset Filter Real

-- State 0 rejects and 1 accepts. Rows are indexed by (state, scanned bit).
-- Two control bits (write, move right) precede a unary successor field.
abbrev Tape := ℕ × List Bool × List Bool

def transition (w : ℕ) (program : List Bool) (s : Tape) : Tape :=
  let left := s.2.1
  let right := s.2.2
  let row := program.drop ((2*(s.1-2)+(right.headD false).toNat)*(w+2))
  let state := ((row.drop 2).take w).idxOf true
  let bit := row.headD false
  if s.1 < 2 then s else
    if row.length < w+2 then (0,left,right) else
      if row.tail.headD false then (state,bit::left,right.tail)
      else (state,left.tail,left.headD false::bit::right.tail)

def execute (w : ℕ) (program input : List Bool) (steps : ℕ) :=
  (transition w program)^[steps] (2,[],input)

def tapeSize (s : Tape) := s.2.1.length+s.2.2.length

theorem tape_bound (w : ℕ) (p x : List Bool) (i : ℕ) :
    tapeSize (execute w p x i) ≤ x.length+2*i ∧ (execute w p x i).1 ≤ w+2 := by
  induction i with
  | zero => simp [execute,tapeSize]
  | succ i ih =>
    have eq : execute w p x (i+1) = transition w p (execute w p x i) :=
      Function.iterate_succ_apply' _ _ _
    rw [eq]
    generalize execute w p x i = s at *
    let row := p.drop ((2*(s.1-2)+(s.2.2.headD false).toNat)*(w+2))
    have h : ((row.drop 2).take w).idxOf true ≤ w :=
      List.idxOf_le_length.trans (by simp)
    unfold row at h
    unfold transition
    dsimp only
    unfold tapeSize at *
    split_ifs <;> first | omega | (simp only [List.length_cons,List.length_tail]; omega)

def work (n : ℕ) (p x : List Bool) :=
  ∑ i ∈ range (n^100), (p.length+tapeSize (execute (Nat.clog 2 n) p x i)+n+2)

theorem checker_bound (n : ℕ) (p x : List Bool) (h : p.length+x.length ≤ n) :
    work n p x ≤ n^100*(2*n+2*n^100+2) := by
  calc
    _ ≤ ∑ _i ∈ range (n^100), (2*n+2*n^100+2) := by
      apply sum_le_sum
      intro i hi
      have := (tape_bound (Nat.clog 2 n) p x i).1
      have := mem_range.mp hi
      omega
    _ = _ := by simp

theorem interpreter_example :
    (execute 3 [true,true,false,true,false] [false] 1).1 = 1 ∧
    (execute 3 [] [true] 1).1 = 0 ∧
    (execute 3 [] [] 0).1 ≠ 1 := by decide

def digits3 {h : ℕ} (u : Board h) := List.ofFn (fun i => (u i).val)
def site {h : ℕ} (u : Board h) := Nat.ofDigits 3 (digits3 u)

private theorem digit_valid {h : ℕ} (u : Board h) : ∀ i ∈ digits3 u, i < 3 := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact ZMod.val_lt _

theorem address {h : ℕ} :
    Function.Injective (site (h := h)) ∧ ∀ u : Board h, site u < 9^h := by
  constructor
  · intro u v he
    have l := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 3) (by simp [digits3])
      (digit_valid u) (digit_valid v) he
    exact funext fun i => ZMod.val_injective 3 (congrFun (List.ofFn_injective l) i)
  · intro u
    simpa [site,digits3,pow_mul] using Nat.ofDigits_lt_base_pow_length
      (by decide : 1 < 3) (digit_valid u)

-- Pick a constant coordinate table once. Its four entries are independent of n.
def symbols : (Bool × Bool) ≃ Sym :=
  letI := Fintype.ofFinite Sym
  Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,field_character.1]
    simp)

def readSymbol (bits : List Bool) (i : ℕ) :=
  symbols (bits[2*i]?.getD false,bits[2*i+1]?.getD false)

def graph (h : ℕ) (bits : List Bool) : Bool := by
  classical
  exact decide (transform field_character.2.choose (fun u : Board h => readSymbol bits (site u)) =
    fun u => readSymbol bits (9^h+site u))

def joined (n : ℕ) (x : Fin n → Bool) : Bool :=
  let bits := List.ofFn x
  let data := bits.drop 2
  let p := data.take (data.length/2)
  let arg := data.drop (data.length/2)
  let h := Nat.log 9 (data.length/4)
  let machine := fun fuel => some (decide ((execute (Nat.clog 2 n) p arg fuel).1 = 1))
  if bits.headD false then true else
    endpoint (bits.tail.headD false) machine n (if data.length < 4 then false else graph h data)

def polyBudget (n : ℕ) := n^100*(2*n+2*n^100+2)+(n^2+n)

theorem joined_budget (n : ℕ) (x : Fin n → Bool) :
    let data := (List.ofFn x).drop 2
    let m := data.length
    let M := 9^Nat.log 9 (m/4)
    work n (data.take (m/2)) (data.drop (m/2))+(if m < 4 then 0 else M*M+M) ≤
      polyBudget n := by
  intro data m M
  have hm : m ≤ n := by simp [m,data]
  have h : (data.take (m/2)).length+(data.drop (m/2)).length ≤ n := by
    rw [List.length_take,List.length_drop (l := data) (i := m/2)]
    change min (m/2) m + (m-m/2) ≤ n
    omega
  apply Nat.add_le_add (checker_bound n _ _ h)
  split
  · exact Nat.zero_le _
  next e => exact direct_cost ((maximal_board (by omega : 4 ≤ m)).1.trans hm)

theorem joined_modes (n : ℕ) (x : Fin n → Bool) (hn : 6 ≤ n) :
    let b := List.ofFn x
    let data := b.drop 2
    (b.headD false = true → joined n x = true) ∧
    (b.headD false = false → b.tail.headD false = true →
      joined n x = graph (Nat.log 9 (data.length/4)) data) ∧
    (b.headD false = false → b.tail.headD false = false →
      joined n x = decide ((execute (Nat.clog 2 n) (data.take (data.length/2))
        (data.drop (data.length/2)) (n^100)).1 = 1)) := by
  intro b data
  have d : ¬data.length < 4 := by simp [data,b]; omega
  unfold joined
  dsimp only
  unfold data b at *
  constructor
  · intro h; rw [h]; rfl
  constructor <;> intro h g <;> rw [h,g,ite_eq_right d] <;> rfl

theorem polynomial_endpoint
    (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ)
    {B k ν : ℝ} (hb : 0 < B) (hν : 0 < ν) (hk : 2*ν < k)
    (upstream : (∀ A : ℝ, 0 ≤ A → ∃ C L X E, Batches (cost joined) (ν/k) A C B L X E) ∨
      Uniform (cost joined) B) :
    (∀ n (x : Fin n → Bool),
      let data := (List.ofFn x).drop 2
      let m := data.length
      let M := 9^Nat.log 9 (m/4)
      work n (data.take (m/2)) (data.drop (m/2))+(if m < 4 then 0 else M*M+M) ≤
        polyBudget n) ∧ Charged (cost joined) (ν/k) :=
  ⟨joined_budget,charged_dichotomy hb hν hk upstream⟩

end RhoFloor.Track101
