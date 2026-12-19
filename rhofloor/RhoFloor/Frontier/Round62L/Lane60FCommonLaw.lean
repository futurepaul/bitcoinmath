import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common threshold law of 60F, (13)–(15)

All grid locations and unnormalized masses are integers. A single traversal checks
each tie before adding its atom, then checks the limit from above after adding it.
The real prices use the same two marginals throughout.
-/

namespace RhoFloor.Frontier.Round62L.Lane60F

open Filter Set
open scoped Topology

def o : ℤ := 100000
def B : ℤ := 10000000
def V : ℤ := 62220
def G : ℤ := 24440
def E : ℤ := 2
noncomputable def v : ℝ := 3111 / 5000
noncomputable def γ : ℝ := 24440 / 100000
noncomputable def ε : ℝ := 2 / 100000
noncomputable def scale : ℝ := 2 * o * B

structure Atom where
  t : ℤ
  dx : ℤ
  dy : ℤ
  deriving DecidableEq

structure Stats where
  fx : ℤ
  fy : ℤ
  mx : ℤ
  my : ℤ
  deriving DecidableEq

def emptyStats : Stats := ⟨0, 0, 0, 0⟩

def Stats.add (s : Stats) (a : Atom) : Stats :=
  ⟨s.fx + a.dx, s.fy + a.dy, s.mx + a.t * a.dx, s.my + a.t * a.dy⟩

def cx : ℤ := 2 * o - V + 2 * E
def cy (t : ℤ) : ℤ := cx - 2 * G + 2 * t

def slack (s : Stats) (t : ℤ) : ℤ :=
  (4 * o - 4 * V - 2 * G + 2 * t) * B - cx * s.fx - s.mx - cy t * s.fy - s.my

/-- Integer division here is floor division. -/
def nextAtom (s : Stats) (t : ℤ) : Atom :=
  if s.fx < B then ⟨t, min (B - s.fx) (slack s t / (cx + t)), 0⟩
  else ⟨t, 0, min (530000 - s.fy) (slack s t / (cy t + t))⟩

/-- Visit all 245 grid sites, skipping empty rows, then complete y at the cap. -/
def build : ℕ → ℤ → Stats → List Atom
  | 0, _, s => [⟨G, 0, B - s.fy⟩]
  | n+1, t, s =>
    let a := nextAtom s t
    let rest := build n (t + 100) (s.add a)
    if a.dx = 0 ∧ a.dy = 0 then rest else a :: rest

def atoms : List Atom := build 245 0 emptyStats

def collect (p : ℤ → Prop) [DecidablePred p] : List Atom → Stats → Stats
  | [], s => s
  | a :: l, s => collect p l (if p a.t then s.add a else s)

def total : Stats := collect (fun _ => True) atoms emptyStats
def preCap : Stats := collect (· < G) atoms emptyStats

def legal (a : Atom) : Prop :=
  0 ≤ a.t ∧ a.t ≤ G ∧ 0 ≤ a.dx ∧ 0 ≤ a.dy ∧ 0 < a.dx + a.dy ∧
  (0 < a.dx → a.t ≤ 19000) ∧ (0 < a.dy → 19100 ≤ a.t)

instance (a : Atom) : Decidable (legal a) := by unfold legal; infer_instance

def validate : ℤ → List Atom → Bool
  | _, [] => true
  | lo, a :: l => decide (lo ≤ a.t ∧ legal a) && validate (a.t + 1) l

def visits (l : List Atom) : ℕ :=
  (l.map fun a => if a.t = G then 1 else 2).sum

def iMixed (t : ℤ) (s : Stats) : ℤ :=
  2 * ((5 * V + 2 * G - 2 * t + 2 * E - 4 * o) * B + 24079134500 +
    cy t * s.fy + s.my)

def iSplit (t : ℤ) (s : Stats) : ℤ :=
  2 * ((4 * V + 2 * G - 2 * t - 4 * o) * B + cy t * s.fy + s.my +
    cx * s.fx + s.mx)

/-- Sharpen the comparisons off the maximizing sides, and track the active y mass. -/
def row (t : ℤ) (right : Bool) (s : Stats) : Bool :=
  decide (s.fy ≤ 530000) &&
  (if t = 0 then decide (iMixed t s = -752161731000)
   else decide (iMixed t s ≤ -752161731001)) &&
  (if right = true ∧ t = 10600 then decide (iSplit t s = -744)
   else decide (iSplit t s ≤ -984))

def sweep : List Atom → Stats → Bool
  | [], _ => true
  | a :: l, s =>
    row a.t false s && (decide (a.t = G) || row a.t true (s.add a)) &&
      sweep l (s.add a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem replay :
    validate 0 atoms = true ∧ atoms.length = 234 ∧ visits atoms = 467 ∧
    preCap = ⟨10000000, 530000, 24079134500, 11155964800⟩ ∧
    total = ⟨10000000, 10000000, 24079134500, 242602764800⟩ ∧
    sweep atoms emptyStats = true := by
  decide +kernel


theorem totals :
    preCap = ⟨10000000, 530000, 24079134500, 11155964800⟩ ∧
    total = ⟨10000000, 10000000, 24079134500, 242602764800⟩ :=
  ⟨replay.2.2.2.1, replay.2.2.2.2.1⟩

private theorem validate_sound (l : List Atom) (n : ℤ) (h : validate n l = true) :
    (∀ a ∈ l, n ≤ a.t ∧ legal a) ∧ l.Pairwise (fun a b => a.t < b.t) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, ha⟩, ht⟩ := h
    obtain ⟨hl, hp⟩ := ih _ ht
    rw [List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨⟨hn, ha⟩, fun b hb => ?_⟩, fun b hb => ?_, hp⟩
    · obtain ⟨hb', hleg⟩ := hl b hb
      exact ⟨by omega, hleg⟩
    · have := (hl b hb).1
      omega

theorem support_sorted : atoms.Pairwise (fun a b => a.t < b.t) :=
  (validate_sound _ _ replay.1).2

theorem support_legal (a : Atom) (ha : a ∈ atoms) : legal a :=
  ((validate_sound _ _ replay.1).1 a ha).2

private theorem collect_congr {p q : ℤ → Prop} [DecidablePred p] [DecidablePred q]
    (l : List Atom) (s : Stats) (h : ∀ a ∈ l, p a.t ↔ q a.t) :
    collect p l s = collect q l s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simp only [collect, h.1]
    exact ih _ h.2

private theorem collect_none (p : ℤ → Prop) [DecidablePred p]
    (l : List Atom) (s : Stats) (h : ∀ a ∈ l, ¬p a.t) :
    collect p l s = s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [collect, ite_eq_right h.1]
    exact ih h.2

/-- Sortedness identifies the states inspected by the linear sweep with the
two different indicator sums on the entire list. -/
private theorem sweep_sound (l : List Atom) (s : Stats)
    (hs : l.Pairwise (fun a b => a.t < b.t)) (h : sweep l s = true)
    (b : Atom) (hb : b ∈ l) :
    row b.t false (collect (· < b.t) l s) = true ∧
    (b.t ≠ G → row b.t true (collect (· ≤ b.t) l s) = true) := by
  induction l generalizing s with
  | nil => simp at hb
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    simp only [sweep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [collect, ite_eq_right (lt_irrefl _), collect, ite_eq_left le_rfl,
        collect_none (· < b.t) _ _ (fun c hc => not_lt_of_ge (hs.1 c hc).le),
        collect_none (· ≤ b.t) _ _ (fun c hc => not_le_of_gt (hs.1 c hc))]
      exact ⟨h.1.1, fun hn => h.1.2.resolve_left hn⟩
    · have hab := hs.1 b hb
      rw [collect, ite_eq_left hab, collect, ite_eq_left hab.le]
      exact ih _ hs.2 h.2 hb

noncomputable section

def loc (t : ℤ) : ℝ := (t : ℝ) / o
def wx (a : Atom) : ℝ := (a.dx : ℝ) / B
def wy (a : Atom) : ℝ := (a.dy : ℝ) / B
def massX (s : Stats) : ℝ := (s.fx : ℝ) / B
def massY (s : Stats) : ℝ := (s.fy : ℝ) / B
def momentX (s : Stats) : ℝ := (s.mx : ℝ) / (o * (B : ℝ))
def momentY (s : Stats) : ℝ := (s.my : ℝ) / (o * (B : ℝ))

def sumIf (p : ℤ → Prop) [DecidablePred p] (w : Atom → ℝ) : ℝ :=
  (atoms.map (fun a => if p a.t then w a else 0)).sum

private theorem sum_stat (p : ℤ → Prop) [DecidablePred p] (f : Stats → ℝ)
    (w : Atom → ℝ) (hz : f emptyStats = 0)
    (ha : ∀ s a, f (s.add a) = f s + w a) :
    f (collect p atoms emptyStats) = sumIf p w := by
  suffices ∀ (l : List Atom) (s : Stats), f (collect p l s) =
      f s + (l.map (fun a => if p a.t then w a else 0)).sum by
    simpa only [hz, zero_add, sumIf] using this atoms emptyStats
  intro l
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    intro s
    by_cases h : p a.t <;> simp [collect, h, ih, ha, add_assoc]

/-- Normalized prefix statistics are literal sums of the two atom laws.
This applies to both strict and closed cuts, as well as the full list. -/
theorem indicator_sums (p : ℤ → Prop) [DecidablePred p] :
    let s := collect p atoms emptyStats
    massX s = sumIf p wx ∧ massY s = sumIf p wy ∧
    momentX s = sumIf p (fun a => loc a.t * wx a) ∧
    momentY s = sumIf p (fun a => loc a.t * wy a) := by
  refine ⟨sum_stat p _ _ ?_ ?_, sum_stat p _ _ ?_ ?_,
    sum_stat p _ _ ?_ ?_, sum_stat p _ _ ?_ ?_⟩
  all_goals
    intros
    simp [massX, massY, momentX, momentY, Stats.add, emptyStats, wx, wy, loc, add_div,
      div_mul_div_comm]

theorem loc_lt {a b : ℤ} : loc a < loc b ↔ a < b := by
  simp [loc, o, div_lt_div_iff_of_pos_right]

theorem loc_le {a b : ℤ} : loc a ≤ loc b ↔ a ≤ b := by
  simp [loc, o, div_le_div_iff_of_pos_right]

@[simp] theorem loc_zero : loc 0 = 0 := by simp [loc]
@[simp] theorem loc_cap : loc G = γ := by norm_num [loc, G, γ, o]

theorem probability_laws :
    (atoms.map wx).sum = 1 ∧ (atoms.map wy).sum = 1 ∧
    (∀ a ∈ atoms, 0 ≤ wx a ∧ 0 ≤ wy a ∧ 0 < wx a + wy a) ∧
    (∀ a ∈ atoms, ∀ b ∈ atoms, 0 < wx a → 0 < wy b →
      0 ≤ loc a.t ∧ loc a.t ≤ loc b.t ∧ loc b.t ≤ γ) := by
  have h := indicator_sums (fun _ => True)
  change massX total = _ ∧ massY total = _ ∧ _ at h
  rw [totals.2] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sumIf, massX, B, eq_comm] using h.1
  · simpa [sumIf, massY, B, eq_comm] using h.2.1
  · intro a ha
    obtain ⟨_, _, hx, hy, hp, _⟩ := support_legal a ha
    unfold wx wy
    rw [← add_div]
    exact ⟨div_nonneg (by exact_mod_cast hx) (by norm_num [B]),
      div_nonneg (by exact_mod_cast hy) (by norm_num [B]),
      div_pos (by exact_mod_cast hp) (by norm_num [B])⟩
  · intro a ha b hb hx hy
    obtain ⟨ha0, _, _, _, _, hax, _⟩ := support_legal a ha
    obtain ⟨_, hbg, _, _, _, _, hby⟩ := support_legal b hb
    have hxa : 0 < a.dx := by simpa [wx, B, div_pos_iff_of_pos_right] using hx
    have hyb : 0 < b.dy := by simpa [wy, B, div_pos_iff_of_pos_right] using hy
    rw [← loc_zero, ← loc_cap, loc_le, loc_le, loc_le]
    exact ⟨ha0, le_trans (hax hxa) (le_trans (by decide) (hby hyb)), hbg⟩


/-! ## The real averages and their integer evaluations -/

/-- Strict indicators for a bin, closed indicators for its right limit. -/
def before (d : ℝ) : Stats := collect (fun t => loc t < d) atoms emptyStats
def through (d : ℝ) : Stats := collect (fun t => loc t ≤ d) atoms emptyStats

theorem before_grid (t : ℤ) : before (loc t) = collect (· < t) atoms emptyStats :=
  collect_congr _ _ (fun _ _ => loc_lt)

theorem through_grid (t : ℤ) : through (loc t) = collect (· ≤ t) atoms emptyStats :=
  collect_congr _ _ (fun _ _ => loc_le)

def jumpY (d : ℝ) (s : Stats) : ℝ :=
  (2 - v - 2 * γ + 2 * d + 2 * ε) * massY s + momentY s

def jumpX (s : Stats) : ℝ := (2 - v + 2 * ε) * massX s + momentX s

def mixed (d : ℝ) (s : Stats) : ℝ :=
  5 * v + 2 * γ - 2 * d + momentX total + 2 * ε - 4 + jumpY d s

def splitPrice (d : ℝ) (s : Stats) : ℝ :=
  4 * v + 2 * γ - 2 * d - 4 + jumpY d s + jumpX s

def P₀ (_d : ℝ) : ℝ := 3 * v + momentX total + 2 * ε - 2 + 2 * massY (before γ)
def P₁ (_d : ℝ) : ℝ := 6 * v + momentX total + momentY total + 4 * ε - 4
def P₂ (d : ℝ) : ℝ := mixed d (before d)
def P₃ (d : ℝ) : ℝ := splitPrice d (before d)

/-- Weighted expectation in a marginal, and on its independent product.
Each price in (13) is a sum of a constant and two one-variable charges. -/
def expect (w : Atom → ℝ) (f : ℝ → ℝ) : ℝ :=
  (atoms.map fun a => w a * f (loc a.t)).sum

def productMean (f : ℝ → ℝ → ℝ) : ℝ :=
  expect wx (fun x => expect wy (f x))

private theorem expect_add (w : Atom → ℝ) (f g : ℝ → ℝ) :
    expect w (fun x => f x + g x) = expect w f + expect w g := by
  simp only [expect, mul_add, List.sum_map_add]

private theorem expect_const (w : Atom → ℝ) (hw : (atoms.map w).sum = 1) (c : ℝ) :
    expect w (fun _ => c) = c := by
  rw [expect, List.sum_map_mul_right, hw, one_mul]

theorem product_separable (c : ℝ) (f g : ℝ → ℝ) :
    productMean (fun x y => c + f x + g y) = c + expect wx f + expect wy g := by
  unfold productMean
  have h (x : ℝ) : expect wy (fun y => c + f x + g y) = c + f x + expect wy g := by
    rw [expect_add wy (fun _ => c + f x) g, expect_const wy probability_laws.2.1]
  simp only [h]
  rw [expect_add wx (fun x => c + f x) (fun _ => expect wy g),
    expect_add wx (fun _ => c) f, expect_const wx probability_laws.1,
    expect_const wx probability_laws.1]

private theorem expect_jump (w : Atom → ℝ) (d c : ℝ) :
    expect w (fun z => if z < d then c + z else 0) =
    c * sumIf (fun t => loc t < d) w +
      sumIf (fun t => loc t < d) (fun a => loc a.t * w a) := by
  unfold expect sumIf
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : loc a.t < d <;> simp only [h, ↓reduceIte] <;> ring

/-- Literal product expectations of the four atom prices in (13). -/
theorem averaged_prices (d : ℝ) :
    P₀ d = productMean (fun x y => (3*v + 2*ε - 2) + x + (if y < γ then 2 else 0)) ∧
    P₁ d = productMean (fun x y => (6*v + 4*ε - 4) + x + y) ∧
    P₂ d = productMean (fun x y => (5*v + 2*γ - 2*d + 2*ε - 4) + x +
      (if y < d then (2 - v - 2*γ + 2*d + 2*ε) + y else 0)) ∧
    P₃ d = productMean (fun x y => (4*v + 2*γ - 2*d - 4) +
      (if x < d then (2 - v + 2*ε) + x else 0) +
      (if y < d then (2 - v - 2*γ + 2*d + 2*ε) + y else 0)) := by
  have h := indicator_sums (fun _ => True)
  have hx : expect wx (fun x => x) = momentX total := by
    simpa [expect, sumIf, total, mul_comm] using h.2.2.1.symm
  have hy : expect wy (fun y => y) = momentY total := by
    simpa [expect, sumIf, total, mul_comm] using h.2.2.2.symm
  have hc : expect wy (fun y => if y < γ then 2 else 0) = 2 * massY (before γ) := by
    rw [before, (indicator_sums _).2.1, expect, sumIf, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro a _
    by_cases ht : loc a.t < γ <;> simp [ht, mul_comm]
  have hd := indicator_sums (fun t => loc t < d)
  have hjx : expect wx (fun x => if x < d then (2 - v + 2*ε) + x else 0) =
      jumpX (before d) := by
    rw [expect_jump, jumpX, before, hd.1, hd.2.2.1]
  have hjy : expect wy (fun y => if y < d then (2 - v - 2*γ + 2*d + 2*ε) + y else 0) =
      jumpY d (before d) := by
    rw [expect_jump, jumpY, before, hd.2.1, hd.2.2.2]
  simp only [product_separable, hx, hy, hc, hjx, hjy, P₀, P₁, P₂, P₃, mixed, splitPrice]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem scale_pos : 0 < scale := by norm_num [scale, o, B]

theorem constant_prices (d : ℝ) :
    scale * P₀ d = -6561731000 ∧ scale * P₁ d = -76201400 := by
  have h : before γ = preCap := loc_cap ▸ before_grid G
  unfold P₀ P₁
  rw [h, totals.1, totals.2]
  norm_num [massY, momentX, momentY, scale, v, ε, o, B]

/-- The integer checker uses the certified full first moment for the mixed price. -/
theorem scaled_mixed (t : ℤ) (s : Stats) :
    scale * mixed (loc t) s = (iMixed t s : ℝ) := by
  unfold mixed
  rw [totals.2]
  norm_num [jumpY, iMixed, massY, momentX, momentY, scale, loc, v, γ, ε,
    cy, cx, o, B, V, G, E]
  ring

theorem scaled_split (t : ℤ) (s : Stats) :
    scale * splitPrice (loc t) s = (iSplit t s : ℝ) := by
  norm_num [splitPrice, jumpX, jumpY, iSplit, massX, massY, momentX, momentY,
    scale, loc, v, γ, ε, cy, cx, o, B, V, G, E]
  ring

def Endpoint (t : ℤ) (right : Bool) (s : Stats) : Prop :=
  massY s ≤ 53 / 1000 ∧
  scale * mixed (loc t) s ≤ -752161731000 ∧
  (scale * mixed (loc t) s = -752161731000 ↔ t = 0) ∧
  scale * splitPrice (loc t) s ≤ -744 ∧
  (scale * splitPrice (loc t) s = -744 ↔ right = true ∧ t = 10600) ∧
  (¬(right = true ∧ t = 10600) → scale * splitPrice (loc t) s ≤ -984)

private theorem comparison {n m k : ℤ} {p : Prop} [Decidable p]
    (h : (if p then decide (n = m) else decide (n ≤ k)) = true) (hk : k < m) :
    n ≤ m ∧ (n = m ↔ p) ∧ (¬p → n ≤ k) := by
  by_cases hp : p
  · rw [ite_eq_left hp, decide_eq_true_eq] at h
    exact ⟨h.le, iff_of_true h hp, fun hn => (hn hp).elim⟩
  · rw [ite_eq_right hp, decide_eq_true_eq] at h
    exact ⟨h.trans hk.le, iff_of_false (h.trans_lt hk).ne hp, fun _ => h⟩

private theorem row_sound (t : ℤ) (r : Bool) (s : Stats) (h : row t r s = true) :
    Endpoint t r s := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm := comparison h.1.2 (by decide)
  have hc := comparison h.2 (by decide)
  unfold Endpoint
  rw [scaled_mixed, scaled_split]
  refine ⟨?_, ?_⟩
  · have hy : (s.fy : ℝ) ≤ 530000 := by exact_mod_cast h.1.1
    norm_num [massY, B]
    linarith
  · exact_mod_cast And.intro hm.1 (And.intro hm.2.1 hc)

/-- All 234 ties and all 233 allowed right limits, including equality tests. -/
theorem finite_certificate :
    visits atoms = 467 ∧ ∀ a ∈ atoms,
      Endpoint a.t false (before (loc a.t)) ∧
      (a.t ≠ G → Endpoint a.t true (through (loc a.t))) := by
  refine ⟨replay.2.2.1, fun a ha => ?_⟩
  have h := sweep_sound _ _ support_sorted replay.2.2.2.2.2 a ha
  rw [before_grid, through_grid]
  exact ⟨row_sound _ _ _ h.1, fun hn => row_sound _ _ _ (h.2 hn)⟩


/-! ## Intervals between atoms -/

def Gap (u d : ℝ) : Prop :=
  u < d ∧ ∀ b ∈ atoms, loc b.t < d → loc b.t ≤ u

theorem fixed_indicators {u d : ℝ} (h : Gap u d) : before d = through u :=
  collect_congr _ _ (fun b hb => ⟨h.2 b hb, fun hu => lt_of_le_of_lt hu h.1⟩)

/-- The strict sub-cap mass bounds every active prefix, independently of the prices. -/
theorem active_mass {d : ℝ} (hd : d ≤ γ) : massY (before d) ≤ 53 / 1000 := by
  have hγ : before γ = preCap := loc_cap ▸ before_grid G
  have hy : massY (before γ) = 53 / 1000 := by
    rw [hγ, totals.1]
    norm_num [massY, B]
  rw [← hy]
  unfold before
  rw [(indicator_sums _).2.1, (indicator_sums _).2.1]
  apply List.sum_le_sum
  intro a ha
  by_cases h : loc a.t < d
  · simp [h, lt_of_lt_of_le h hd]
  · rw [ite_eq_right h]
    split
    · exact (probability_laws.2.2.1 a ha).2.1
    · exact le_rfl

def slope (s : Stats) : ℝ := -2 + 2 * massY s

private theorem affine {u d : ℝ} (h : Gap u d) :
    P₂ d = mixed u (through u) + slope (through u) * (d - u) ∧
    P₃ d = splitPrice u (through u) + slope (through u) * (d - u) := by
  unfold P₂ P₃
  rw [fixed_indicators h]
  unfold mixed splitPrice jumpY slope
  constructor <;> ring

/-- Applies throughout the open interval and also at its upper tie. -/
theorem interval_slope {u d : ℝ} (h : Gap u d) (hd : d ≤ γ) :
    P₀ d = P₀ u ∧ P₁ d = P₁ u ∧
    P₂ d = mixed u (through u) + slope (through u) * (d - u) ∧
    P₃ d = splitPrice u (through u) + slope (through u) * (d - u) ∧
    slope (through u) = -2 + 2 * massY (before d) ∧
    slope (through u) ≤ -947 / 500 ∧ slope (through u) < 0 := by
  refine ⟨rfl, rfl, (affine h).1, (affine h).2, ?_⟩
  rw [← fixed_indicators h]
  have hy := active_mass hd
  unfold slope
  exact ⟨rfl, by linarith, by linarith⟩

theorem interval_monotonicity {u w : ℝ} (h : Gap u w) (hw : w ≤ γ) :
    StrictAntiOn P₂ (Ioc u w) ∧ StrictAntiOn P₃ (Ioc u w) := by
  have aux : ∀ d ∈ Ioc u w, Gap u d :=
    fun _ hd => ⟨hd.1, fun a ha ht => h.2 a ha (ht.trans_le hd.2)⟩
  have hs := (interval_slope h hw).2.2.2.2.2.2
  constructor
  · intro x hx y hy hxy
    rw [(affine (aux _ hx)).1, (affine (aux _ hy)).1]
    exact add_lt_add_right (mul_lt_mul_of_neg_left (sub_lt_sub_right hxy u) hs) _
  · intro x hx y hy hxy
    rw [(affine (aux _ hx)).2, (affine (aux _ hy)).2]
    exact add_lt_add_right (mul_lt_mul_of_neg_left (sub_lt_sub_right hxy u) hs) _

/-- Closed cuts compute actual limits from the right. For t < G the neighborhood
can be taken inside the bin domain, since the next grid point is at most γ. -/
theorem right_limits (t : ℤ) (ht : t < G) :
    Tendsto P₂ (𝓝[>] (loc t)) (𝓝 (mixed (loc t) (through (loc t)))) ∧
    Tendsto P₃ (𝓝[>] (loc t)) (𝓝 (splitPrice (loc t) (through (loc t)))) := by
  have near : ∀ᶠ d in 𝓝[>] (loc t), Gap (loc t) d ∧ d ≤ γ := by
    apply eventually_of_mem (Ioo_mem_nhdsGT (loc_lt.mpr (show t < t + 1 by omega)))
    intro d hd
    refine ⟨⟨hd.1, fun a _ ha => ?_⟩, hd.2.le.trans ?_⟩
    · have := loc_lt.mp (ha.trans hd.2)
      exact loc_le.mpr (by omega)
    · rw [← loc_cap, loc_le]
      omega
  have hlin (b : ℝ) :
      Tendsto (fun d => b + slope (through (loc t)) * (d - loc t)) (𝓝[>] (loc t)) (𝓝 b) := by
    have h : Tendsto (fun d : ℝ => d) (𝓝[>] (loc t)) (𝓝 (loc t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((h.sub_const (loc t)).const_mul (slope (through (loc t)))).const_add b)
  exact ⟨(hlin _).congr' (near.mono fun _ hd => (affine hd.1).1.symm),
    (hlin _).congr' (near.mono fun _ hd => (affine hd.1).2.symm)⟩


set_option maxRecDepth 4096 in
theorem distinguished_sites :
    (0 : ℤ) ∈ atoms.map Atom.t ∧ (10600 : ℤ) ∈ atoms.map Atom.t ∧ G ∈ atoms.map Atom.t := by
  decide +kernel

private theorem cover {d : ℝ} (hd : 0 ≤ d) :
    ∃ a ∈ atoms, loc a.t = d ∨ Gap (loc a.t) d := by
  let L := atoms.toFinset.filter (fun a => loc a.t ≤ d)
  have mem (a : Atom) : a ∈ L ↔ a ∈ atoms ∧ loc a.t ≤ d := by
    simp [L]
  have hn : L.Nonempty := by
    obtain ⟨a, ha, ht⟩ := List.mem_map.mp distinguished_sites.1
    exact ⟨a, (mem a).mpr ⟨ha, by rwa [ht, loc_zero]⟩⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image L (fun a => loc a.t) hn
  obtain ⟨ha', hle⟩ := (mem a).mp ha
  refine ⟨a, ha', ?_⟩
  rcases hle.eq_or_lt with he | hl
  · exact Or.inl he
  · exact Or.inr ⟨hl, fun b hb h => hm b ((mem b).mpr ⟨hb, h.le⟩)⟩

/-- A finite criterion with arbitrary mixed and split bounds. The strict
split inequality at ties propagates even when a right limit equals C. -/
theorem continuum_reduction {M C : ℝ}
    (ties : ∀ a ∈ atoms, scale * P₂ (loc a.t) ≤ M ∧ scale * P₃ (loc a.t) < C)
    (rights : ∀ a ∈ atoms, a.t ≠ G →
      scale * mixed (loc a.t) (through (loc a.t)) ≤ M ∧
      scale * splitPrice (loc a.t) (through (loc a.t)) ≤ C)
    (d : ℝ) (hd : 0 ≤ d) (hg : d ≤ γ) :
    scale * P₂ d ≤ M ∧ scale * P₃ d < C := by
  obtain ⟨a, ha, he | h⟩ := cover hd
  · rw [← he]
    exact ties a ha
  · have hn : a.t ≠ G := by
      have hl := h.1.trans_le hg
      rw [← loc_cap, loc_lt] at hl
      exact hl.ne
    obtain ⟨hm, hc⟩ := rights a ha hn
    have hs := (interval_slope h hg).2.2.2.2.2.2
    have hneg := mul_neg_of_neg_of_pos hs (sub_pos.mpr h.1)
    rw [(affine h).1, (affine h).2]
    exact ⟨(mul_lt_mul_of_pos_left (add_lt_of_neg_right _ hneg) scale_pos).le.trans hm,
      (mul_lt_mul_of_pos_left (add_lt_of_neg_right _ hneg) scale_pos).trans_le hc⟩

theorem varying_prices (d : ℝ) (hd : 0 ≤ d) (hg : d ≤ γ) :
    scale * P₂ d ≤ -752161731000 ∧ scale * P₃ d < -744 := by
  apply continuum_reduction _ _ d hd hg
  · intro a ha
    obtain ⟨_, hm, _, hc, he, _⟩ := (finite_certificate.2 a ha).1
    exact ⟨hm, hc.lt_of_ne (fun h => Bool.false_ne_true (he.mp h).1)⟩
  · intro a ha hn
    obtain ⟨_, hm, _, hc, _⟩ := (finite_certificate.2 a ha).2 hn
    exact ⟨hm, hc⟩

/-- The scaled continuum certificate (15) for the single pair of laws. -/
theorem continuum (d : ℝ) (hd : 0 ≤ d) (hg : d ≤ (24440 : ℝ) / 100000) :
    scale * P₀ d ≤ -6561731000 ∧ scale * P₁ d ≤ -76201400 ∧
    scale * P₂ d ≤ -752161731000 ∧ scale * P₃ d ≤ -744 := by
  obtain ⟨hu, hr⟩ := constant_prices d
  obtain ⟨hm, hc⟩ := varying_prices d hd hg
  exact ⟨hu.le, hr.le, hm, hc.le⟩

theorem strict_mixture (x₀ x₁ x₂ x₃ d₀ d₁ d₂ d₃ : ℝ)
    (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (hx : 1 ≤ x₀ + x₁ + x₂ + x₃)
    (b₀ : d₀ ∈ Icc 0 γ) (b₁ : d₁ ∈ Icc 0 γ) (b₂ : d₂ ∈ Icc 0 γ) (b₃ : d₃ ∈ Icc 0 γ) :
    x₀ * P₀ d₀ + x₁ * P₁ d₁ + x₂ * P₂ d₂ + x₃ * P₃ d₃ ≤ -744 / scale ∧
    x₀ * P₀ d₀ + x₁ * P₁ d₁ + x₂ * P₂ d₂ + x₃ * P₃ d₃ < 0 := by
  have h₀' := mul_le_mul_of_nonneg_left (continuum d₀ b₀.1 b₀.2).1 h₀
  have h₁' := mul_le_mul_of_nonneg_left (continuum d₁ b₁.1 b₁.2).2.1 h₁
  have h₂' := mul_le_mul_of_nonneg_left (continuum d₂ b₂.1 b₂.2).2.2.1 h₂
  have h₃' := mul_le_mul_of_nonneg_left (continuum d₃ b₃.1 b₃.2).2.2.2 h₃
  suffices h : x₀ * P₀ d₀ + x₁ * P₁ d₁ + x₂ * P₂ d₂ + x₃ * P₃ d₃ ≤ -744 / scale from
    ⟨h, h.trans_lt (div_neg_of_neg_of_pos (by norm_num) scale_pos)⟩
  rw [le_div_iff₀ scale_pos]
  linarith only [h₀', h₁', h₂', h₃', hx, h₀, h₁, h₂]


/-! ## Extremizers and the old capacity control -/

theorem mixed_maximum (d : ℝ) (hd : d ∈ Icc 0 γ) :
    scale * P₂ d = -752161731000 ↔ d = 0 := by
  obtain ⟨a, ha, he | h⟩ := cover hd.1
  · rw [← he]
    have hm := (finite_certificate.2 a ha).1.2.2.1
    change scale * mixed (loc a.t) (before (loc a.t)) = _ ↔ _
    rw [hm]
    exact ⟨fun ht => by rw [ht, loc_zero],
      fun ht => le_antisymm (loc_le.mp (ht.trans loc_zero.symm).le)
        (loc_le.mp (loc_zero.trans ht.symm).le)⟩
  · have hl := h.1.trans_le hd.2
    rw [← loc_cap, loc_lt] at hl
    have hm := ((finite_certificate.2 a ha).2 hl.ne).2.1
    have hs := (interval_slope h hd.2).2.2.2.2.2.2
    have hneg := mul_neg_of_neg_of_pos hs (sub_pos.mpr h.1)
    have ha0 := loc_le.mpr (support_legal a ha).1
    rw [loc_zero] at ha0
    rw [(affine h).1]
    exact iff_of_false
      ((mul_lt_mul_of_pos_left (add_lt_of_neg_right _ hneg) scale_pos).trans_le hm).ne
      (ha0.trans_lt h.1).ne'

set_option maxRecDepth 4096 in
theorem control_prefixes :
    collect (· < 10600) atoms emptyStats = ⟨8888638, 0, 7687833500, 0⟩ ∧
    collect (· ≤ 10600) atoms emptyStats = ⟨8902117, 0, 7830710900, 0⟩ ∧
    collect (· < 1) atoms emptyStats = ⟨7420310, 0, 0, 0⟩ := by
  decide +kernel

/-- The split maximum in the finite test is a right limit, never a bin value. -/
theorem split_bottleneck :
    scale * P₃ (loc 10600) = -4000136616 ∧
    scale * splitPrice (loc 10600) (through (loc 10600)) = -744 ∧
    Tendsto (fun d => scale * P₃ d) (𝓝[>] (loc 10600)) (𝓝 (-744)) := by
  have hr : scale * splitPrice (loc 10600) (through (loc 10600)) = -744 := by
    rw [scaled_split, through_grid, control_prefixes.2.1]
    norm_num [iSplit, cx, cy, o, B, V, G, E]
  refine ⟨?_, hr, ?_⟩
  · rw [P₃, scaled_split, before_grid, control_prefixes.1]
    norm_num [iSplit, cx, cy, o, B, V, G, E]
  · rw [← hr]
    exact (right_limits 10600 (by decide)).2.const_mul scale

set_option maxRecDepth 4096 in
theorem split_runner_up :
    (6800 : ℤ) ∈ atoms.map Atom.t ∧
    scale * splitPrice (loc 6800) (through (loc 6800)) = -984 := by
  rw [scaled_split, through_grid]
  have h : (6800 : ℤ) ∈ atoms.map Atom.t ∧
      iSplit 6800 (collect (· ≤ 6800) atoms emptyStats) = -984 := by decide +kernel
  exact_mod_cast h

theorem split_supremum :
    IsLUB ((fun d => scale * P₃ d) '' Icc 0 γ) (-744) ∧
    -744 ∉ ((fun d => scale * P₃ d) '' Icc 0 γ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact (varying_prices d hd.1 hd.2).2.le
  · intro c hc
    have h0 : 0 ≤ loc 10600 := by norm_num [loc, o]
    have hg : loc 10600 < γ := by norm_num [loc, o, γ]
    apply le_of_tendsto split_bottleneck.2.2
    apply eventually_of_mem (Ioo_mem_nhdsGT hg)
    intro d hd
    exact hc ⟨d, ⟨h0.trans hd.1.le, hd.2.le⟩, rfl⟩
  · rintro ⟨d, hd, he⟩
    exact (varying_prices d hd.1 hd.2).2.ne he

/-- Independent log-capacity on the energy side. Changing it affects the
low charge and the jump at high slots simultaneously. -/
def withCapacity (lift d : ℝ) : ℝ :=
  4 * v + 2 * γ + 2 * lift - 4 * d - 4 + jumpY d (before d) +
    (2 - v - 2 * lift + 2 * d + 2 * ε) * massX (before d) + momentX (before d)

theorem capacity_identity (lift d : ℝ) :
    withCapacity lift d = P₃ d + 2 * (lift - d) * (1 - massX (before d)) := by
  unfold withCapacity P₃ splitPrice jumpX
  ring

theorem failing_control :
    loc 1 ∈ Icc 0 γ ∧
    withCapacity γ (loc 1) = 126070080860 / ((o : ℝ) * B) ∧
    0 < withCapacity γ (loc 1) := by
  have hw : withCapacity γ (loc 1) = 126070080860 / ((o : ℝ) * B) := by
    unfold withCapacity
    rw [before_grid, control_prefixes.2.2]
    norm_num [jumpY, massX, massY, momentX, momentY, loc, γ, v, ε, o, B]
  rw [hw]
  norm_num [mem_Icc, loc, γ, o, B]

end

/-! ## Rational checks for the two analytic obstructions in the report

These bounds certify the arithmetic after the weighted integration. The
integration and the alternating-series estimate are given in the report.
-/

namespace Headroom

def logEight (z : ℚ) : ℚ :=
  z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8

def numericConditions (u e l lo hi : ℚ) : Prop :=
  let g := 2*u-1
  let A := 2-u+2*e
  let D := 4-4*u-2*g
  let T : ℚ := 22855/100000
  let K := 1+l
  let z := T/A
  0 < z ∧ z < 1 ∧ 0 < l ∧ T < g ∧ g < T + 2*l ∧
  lo < (A+T)*logEight z - T ∧ (A+T)*(logEight z + z^9/9) - T < hi ∧
  9/100000000 < 2*l + K*((1-2*g/A)*T + 2*lo) - g ∧
  2/100000000 < 6*u + 4*e - 4 + l*(3*u + 2*e - 2) - D*K*T/A - 2*K*hi + K*T + g

set_option maxRecDepth 4096 in
theorem dual_arithmetic :
    numericConditions (62246371/100000000) (2/100000) (282461/10000000)
      (1798973685/100000000000) (1798975386/100000000000) ∧
    numericConditions (622474/1000000) 0 (2826/100000)
      (1799036086/100000000000) (1799037787/100000000000) := by
  unfold numericConditions
  decide +kernel

end Headroom

end RhoFloor.Frontier.Round62L.Lane60F
