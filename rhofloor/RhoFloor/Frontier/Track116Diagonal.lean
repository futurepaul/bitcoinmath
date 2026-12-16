module
public import RhoFloor.Frontier.Track116Labels

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

-- The incidence ledger also allows arbitrary padded shapes, so the
-- exclusion holds for a superset of the syntactically valid programs.
structure Ledger {n : ℕ} (t : Shape n) (raw : Fin n → Slot n)
    (wire : Slot n → Finset (Slot n)) (o : Slot n) (s : ℕ) where
  branches : Finset (Slot n)
  binary : ℕ
  queries : List ℕ
  constants : ℕ
  used : ℕ
  single : ℕ
  positive : ∀ j ∈ queries, 1 ≤ j
  price : s = binary + queries.sum
  vertices : #branches + single + 1 = used + binary + queries.length
  incidence : (∑ v ∈ branches, #(wire v)) + single + constants = 2*binary + queries.sum
  support : #(univ.image (owner t ∘ raw)) ≤ used+1
  locations : univ.image (owner t ∘ raw) ⊆ insert o branches
  output : o ∉ branches
  branch : ∀ v ∈ branches, 2 ≤ #(wire v)
  closed : ∀ v ∈ branches, (wire v).image (owner t) ⊆ insert o branches
  ordered : ∀ k j, j ∈ wire k → k < owner t j

def Pruned {n : ℕ} (A : Oracle) (f : Signal n) (s : ℕ) :=
  ∃ (t : Shape n) (c : Slot n → Bool) (raw : Fin n → Slot n)
    (wire : Slot n → Finset (Slot n)) (o : Slot n) (run : Row n → Slot n → Bool),
    Nonempty (Ledger t raw wire o s) ∧
    (∀ x i, run x i = compiled A t c raw wire i x (run x)) ∧ ∀ x, run x o = f x

theorem pruned_identity {n s : ℕ} {t : Shape n} {raw : Fin n → Slot n}
    {wire : Slot n → Finset (Slot n)} {o : Slot n} (c : Ledger t raw wire o s) :
    (∑ v ∈ c.branches, (#(wire v)-1)) + c.constants + c.queries.length + c.used = s+1 := by
  have h : (∑ v ∈ c.branches, (#(wire v)-1)) + #c.branches = ∑ v ∈ c.branches, #(wire v) := by
    rw [show #c.branches = ∑ _v ∈ c.branches, 1 by simp,← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel ((show 1 ≤ 2 by decide).trans (c.branch i hi))
  have := c.price
  have := c.incidence
  have := c.vertices
  omega

def before {n : ℕ} (x y : Row n) := List.ofFn x ≤ List.ofFn y
instance {n : ℕ} : Std.Total (@before n) := ⟨fun _ _ => le_total _ _⟩
instance {n : ℕ} : Std.Antisymm (@before n) := ⟨fun _ _ h g => List.ofFn_injective (le_antisymm h g)⟩
instance {n : ℕ} : IsTrans (Row n) before := ⟨fun _ _ _ h g => le_trans h g⟩

def printer (A : Oracle) (n : ℕ) : Signal n :=
  let L := Nat.clog 2 n
  splitAll before (cell (K := cutSize n L) A) (2^(3*L))

theorem uniform_price (A : Oracle) (n L J : ℕ) (logs : L = Nat.clog 2 n)
    (jlog : J = Nat.clog 2 (L+2)) (large : 128 ≤ L) (big : 1000001 ≤ n)
    (room : penalty L J ≤ n) (s : ℕ) (circuit : Pruned A (printer A n) s) :
    3*n < s + penalty L J := by
  by_contra! cheap
  obtain ⟨t,c,raw,wire,o,run,⟨g⟩,eq,out⟩ := circuit
  have win := select_window (owner t ∘ raw) (fun v => (wire v).image (owner t))
    (fun i => #(wire i)) o g.branches L J s large
    (by rw [jlog]; exact Nat.clog_pos (by decide) (by omega))
    (by rw [jlog]; exact Nat.le_pow_clog (by decide) _) room cheap g.branch g.output
    (by have := pruned_identity g; have := g.support; omega) g.locations
    (fun _ => card_image_le) (fun i hi =>
      ⟨(card_pos.mp (lt_of_lt_of_le (by decide) (g.branch i hi))).image _,g.closed i hi⟩)
  obtain ⟨d,b,many,same⟩ := menu_recovery A t c raw wire g.ordered run eq o _ win
  have width : n ≤ 2^L := by rw [logs]; exact Nat.le_pow_clog (by decide) _
  have enough : Fintype.card (Menu n (cutSize n L))*2 < 2^(2^(3*L)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right 2 (menu_count n L (by omega) large width))
    rw [← pow_succ]
    apply Nat.pow_lt_pow_right (by decide)
    rw [mul_comm 3,pow_mul]
    have h : 1000000*n+1 < n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) big]
    exact h.trans_le (Nat.pow_le_pow_left width 3)
  apply avoids before (cell A) _ enough d b many
  intro x hx
  have h := (out x).symm.trans (same x hx)
  subst L
  exact h

theorem large_penalty (n : ℕ) (hn : 2^128 ≤ n) :
    let L := Nat.clog 2 n
    let J := Nat.clog 2 (L+2)
    128 ≤ L ∧ penalty L J ≤ n := by
  intro L J
  let m := Nat.log 2 n
  have lo : 128 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have up : L ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  have lim (i : ℕ) (hi : 128 ≤ i) : (i+3)^3 ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right (i^2) h]
  have j : J ≤ L+2 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  refine ⟨lo.trans (Nat.log_le_clog _ _),?_⟩
  have : penalty L J ≤ (m+3)^3 := by
    unfold penalty
    rw [pow_succ _ 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  exact this.trans ((lim m lo).trans (Nat.pow_log_le_self 2 (by omega)))

theorem one_machine : ∃ print : Oracle → (n : ℕ) → Signal n,
    ∀ᶠ n in Filter.atTop, ∀ (A : Oracle) (s : ℕ), Pruned A (print A n) s →
      3*n < s + (Nat.clog 2 n)^2*Nat.clog 2 (Nat.clog 2 n+2) := by
  refine ⟨printer,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2^128)] with n hn A s h
  exact uniform_price A n _ _ rfl rfl (large_penalty n hn).1 (by omega)
    (large_penalty n hn).2 s h

theorem sublinear_cut (C : ℕ) :
    ∀ᶠ n in Filter.atTop, C*cutSize n (Nat.clog 2 n) ≤ n ∧
      cutSize n (Nat.clog 2 n)*Nat.clog 2 n ≤ 100000*n := by
  filter_upwards [Filter.eventually_ge_atTop (2^(100000*C+1))] with n hn
  have h := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have k : cutSize n (Nat.clog 2 n)*Nat.clog 2 n ≤ 100000*n := Nat.div_mul_le_self ..
  exact ⟨by nlinarith [Nat.mul_le_mul_left (cutSize n (Nat.clog 2 n)) h],k⟩

end RhoFloor.Track116
