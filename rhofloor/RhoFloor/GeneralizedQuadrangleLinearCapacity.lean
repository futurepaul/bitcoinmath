module

public import RhoFloor.ProjectivePlaneLinearCapacity
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Independence
public import Mathlib.RingTheory.PowerBasis

/-!
# Rank-metric duality and the symplectic generalized quadrangles

The exact linear network-coding capacity of the point-line incidence
graph of the symplectic generalized quadrangle `W(q)` of every
prime-power order, for the demand pattern of all antipodal pairs. The
case `q = 2` is the Tutte-Coxeter graph of `RankEmbeddingLinearCapacity`;
the bound itself is `rank_duality` of `ProjectivePlaneLinearCapacity`,
used here unchanged.

## What is proved

* `IsGQ`, `quad_routing`: in every generalized quadrangle of order
  `(q, q)`, classical or not, routing along geodesics sends `q + 1`
  symbols between every pair of points on no common line and every pair
  of lines with no common point, through `4 q³` slots per flag.
* `QuadCert`, `QuadCert.rate`: labels on points and lines whose
  differences have rank at most `r` on flags and are injective of
  dimension `4 r` on antipodal pairs give `4 q³ B ≤ (q + 1) M` for every
  linear code, by `rank_embedding_lin`.
* `hypCert`, `shearCert`, `power_cert`: explicit labels for `W(F)`, for
  every finite field `F`. Over a ring `R` receiving `F`, a line is
  labelled by two copies of the projector onto it along its image under a
  symplectic shear `h`, and a point `x` by a projector of `R⁴ ⊗ R²` that
  glues, along two colours depending on `x`, the projector onto `x^⊥`
  along `h x` and the projector onto `x` along `(h x)^⊥`. The labels
  differ by rank `2` over `R` on flags and are injective on antipodal
  pairs. The shear is built from powers of an element `θ` whose
  combinations of `1, θ, …, θ⁸` over `F` are units.
* `wq_gq`: the points of `PG(3, F)` and the totally isotropic lines of
  the standard symplectic form are a generalized quadrangle of order
  `(q, q)`, `q = |F|`, with `wq_card_points`, `wq_card_lines`,
  `wq_card_flags` and `wq_card_dem` counting `(q + 1)(q² + 1)` points and
  lines, `(q + 1)² (q² + 1)` flags and `q³ (q + 1)(q² + 1)` antipodal
  pairs.
* `wq_capacity`, `wq_capacity_of_charP`, `wq_exact`, `wq_attains`,
  `wq_rate`: for every finite field `F` of order `q` and every field `K`
  of the characteristic of `F`, containing `F` or not, the capacity of
  the antipodal demand pattern of `W(F)` is exactly `(q + 1) / (4 q³)`:
  the bound `4 q³ B ≤ (q + 1) M` holds for every linear code over `K`,
  and `(B, M) = (q + 1, 4 q³)` is attained.
* `QuadCert.dist_le`, `QuadCert.distance_bound`, `wq_distance_bound`: the
  labels dominate the graph metric, so every demand pattern on `W(F)`
  obeys the distance bound: the distances of the demands sum to at most
  the number of slots.

## Scope

* Codes are linear in the sense of `Track76.Ports.LinearND`. Nothing here
  bounds a nonlinear code.
* The coefficient field `K` must have the characteristic of the
  quadrangle. Across characteristics the earlier file settles the
  Tutte-Coxeter graph over every field, and every `q > 2` in every
  characteristic but its own remains open.
* The Tutte-Coxeter graph is the incidence graph of `W(2)`, classically.
  That identification is not proved here: the theorems of the earlier
  file are stated for its own presentation of the graph and those of this
  file for the quadrangle over a field.
* The upper bounds are for the symplectic quadrangle `W(q)` in its
  standard presentation. The quadrangle `Q(4, q)` is its dual and has the
  same incidence graph, classically; that is not proved here either. Only
  the routing half is proved for arbitrary generalized quadrangles, and
  only of order `(q, q)`. Quadrangles of order `(s, t)` with `s ≠ t`, such
  as `H(3, q²)`, and the incidence graphs of points and hyperplanes of
  higher projective spaces are not treated.
* The demands of the capacity theorems are one bundle per unordered
  antipodal pair of points and per unordered antipodal pair of lines, all
  of the same size. `wq_distance_bound` covers every other demand pattern,
  but nothing here shows that its bound is attained for them.
* No statement about `ProductLiLi`, causal nonlinear protocols or circuit
  size is proved or implied.
-/

@[expose] public section
noncomputable section
namespace RhoFloor.LinearNetworkCapacity
open Track76 Fintype Module LinearMap

section Quadrangle
variable {P L : Type}

/-- A generalized quadrangle of order `(s, t)`, presented by its incidence
relation: two points lie on at most one line, a point off a line is joined
to exactly one point of it, every line carries `s + 1` points and every
point lies on `t + 1` lines. -/
structure IsGQ (inc : P → L → Prop) (s t : ℕ) : Prop where
  eq_or_eq : ∀ {p₁ p₂ : P} {l₁ l₂ : L}, inc p₁ l₁ → inc p₂ l₁ → inc p₁ l₂ → inc p₂ l₂ →
    p₁ = p₂ ∨ l₁ = l₂
  proj : ∀ {p : P} {l : L}, ¬inc p l → ∃ p' l', inc p l' ∧ inc p' l' ∧ inc p' l
  uniq : ∀ {p p₁ p₂ : P} {l l₁ l₂ : L}, ¬inc p l → inc p l₁ → inc p₁ l₁ → inc p₁ l →
    inc p l₂ → inc p₂ l₂ → inc p₂ l → p₁ = p₂ ∧ l₁ = l₂
  on : ∀ l, Nat.card {p // inc p l} = s + 1
  thru : ∀ p, Nat.card {l // inc p l} = t + 1

/-- The dual incidence relation: lines become points and points lines. -/
abbrev dualInc (inc : P → L → Prop) (l : L) (p : P) : Prop := inc p l

variable {inc : P → L → Prop} {s t : ℕ}

/-- The dual of a generalized quadrangle is a generalized quadrangle. -/
theorem IsGQ.dual (h : IsGQ inc s t) : IsGQ (dualInc inc) t s where
  eq_or_eq h₁ h₂ h₃ h₄ := (h.eq_or_eq h₁ h₃ h₂ h₄).symm
  proj hn := let ⟨p', l', a, b, c⟩ := h.proj hn; ⟨l', p', c, b, a⟩
  uniq hn a₁ b₁ c₁ a₂ b₂ c₂ := (h.uniq hn c₁ b₁ a₁ c₂ b₂ a₂).symm
  on := h.thru
  thru := h.on

instance sym2Finite [Finite P] : Finite (Sym2 P) :=
  Finite.of_surjective (fun p : P × P => s(p.1, p.2)) fun z => by
    induction z with
    | h a b => exact ⟨(a, b), rfl⟩

/-- The demands: unordered pairs of points on no common line. -/
abbrev Dem (inc : P → L → Prop) : Type := {z : Sym2 P // ¬∃ l, ∀ p ∈ z, inc p l}

/-- The source of a demand. -/
def dfst (d : Dem inc) : P := (Quot.out d.1).1

/-- The sink of a demand. -/
def dsnd (d : Dem inc) : P := (Quot.out d.1).2

theorem dem_eq (d : Dem inc) : d.1 = s(dfst d, dsnd d) := (Quot.out_eq d.1).symm

theorem dfst_mem (d : Dem inc) : dfst d ∈ d.1 := Sym2.out_fst_mem d.1

theorem dsnd_mem (d : Dem inc) : dsnd d ∈ d.1 := Sym2.out_snd_mem d.1

theorem dem_opp (d : Dem inc) : ¬∃ l, inc (dfst d) l ∧ inc (dsnd d) l := by
  rintro ⟨l, h₁, h₂⟩
  refine d.2 ⟨l, fun p hp => ?_⟩
  rw [dem_eq d, Sym2.mem_iff] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

/-- The demand joining two points on no common line. -/
def demOf (inc : P → L → Prop) (p p' : P) (h : ¬∃ l, inc p l ∧ inc p' l) : Dem inc :=
  ⟨s(p, p'), fun ⟨l, hl⟩ => h ⟨l, hl p (Sym2.mem_mk_left p p'), hl p' (Sym2.mem_mk_right p p')⟩⟩

/-- The midpoints of the geodesics of a pair: the points collinear with
both of its members. -/
abbrev Mid (inc : P → L → Prop) (z : Sym2 P) : Type :=
  {y : P // ∀ p ∈ z, ∃ l, inc y l ∧ inc p l}

/-- A demand together with one of its geodesics. -/
abbrev Geo (inc : P → L → Prop) : Type := Σ d : Dem inc, Mid inc d.1

/-- The geodesic from `p` to `p'` through `y`. -/
def routeOf (inc : P → L → Prop) {p p' y : P} {l l' : L} (h : ¬∃ n, inc p n ∧ inc p' n)
    (h₁ : inc y l) (h₂ : inc p l) (h₃ : inc y l') (h₄ : inc p' l') : Geo inc :=
  ⟨demOf inc p p' h, ⟨y, fun q hq => by
    rcases Sym2.mem_iff.mp hq with rfl | rfl
    exacts [⟨l, h₁, h₂⟩, ⟨l', h₃, h₄⟩]⟩⟩

theorem route_eq {p p' y : P} {l l' : L} (h : ¬∃ n, inc p n ∧ inc p' n)
    (h₁ : inc y l) (h₂ : inc p l) (h₃ : inc y l') (h₄ : inc p' l') {d : Dem inc}
    {m : Mid inc d.1} (hd : d.1 = s(p, p')) (hm : m.1 = y) :
    routeOf inc h h₁ h₂ h₃ h₄ = ⟨d, m⟩ := by
  obtain ⟨z, hz⟩ := d
  obtain ⟨y', hy'⟩ := m
  change z = s(p, p') at hd
  change y' = y at hm
  subst hd
  subst hm
  rfl

/-- Slots of a flag `(x, m)` used by geodesics that start at `x` along `m`:
the next point `y` of `m`, a second line `l` through `y`, and the end `p`
of the geodesic on `l`. -/
abbrev SlotA (inc : P → L → Prop) (x : P) (m : L) : Type :=
  Σ y : {y : P // inc y m ∧ y ≠ x}, Σ l : {l : L // inc y.1 l ∧ l ≠ m},
    {p : P // inc p l.1 ∧ p ≠ y.1}

/-- Slots of a flag `(x, m)` used by geodesics whose midpoint is `x`: one
end `p` on `m`, a second line `l` through `x`, and the other end on `l`. -/
abbrev SlotB (inc : P → L → Prop) (x : P) (m : L) : Type :=
  {p : P // inc p m ∧ p ≠ x} × Σ l : {l : L // inc x l ∧ l ≠ m}, {p : P // inc p l.1 ∧ p ≠ x}

theorem IsGQ.apart_A (h : IsGQ inc s t) {x y p : P} {m l : L} (hx : inc x m) (hy : inc y m)
    (hyx : y ≠ x) (hyl : inc y l) (hlm : l ≠ m) (hp : inc p l) (hpy : p ≠ y) :
    ¬∃ n, inc x n ∧ inc p n := by
  have hpm : ¬inc p m := fun hpm => hlm ((h.eq_or_eq hp hyl hpm hy).resolve_left hpy)
  rintro ⟨n, hxn, hpn⟩
  exact hyx (h.uniq hpm hp hyl hy hpn hxn hx).1

theorem IsGQ.apart_B (h : IsGQ inc s t) {x p p' : P} {m l : L} (hx : inc x m) (hp : inc p m)
    (hpx : p ≠ x) (hxl : inc x l) (hlm : l ≠ m) (hp' : inc p' l) (hp'x : p' ≠ x) :
    ¬∃ n, inc p n ∧ inc p' n := by
  have hp'm : ¬inc p' m := fun k => hlm ((h.eq_or_eq hp' hxl k hx).resolve_left hp'x)
  rintro ⟨n, hpn, hp'n⟩
  exact hpx (h.uniq hp'm hp' hxl hx hp'n hpn hp).1.symm

/-- The geodesic served by an end slot. -/
def carryA (h : IsGQ inc s t) {x : P} {m : L} (hx : inc x m) (a : SlotA inc x m) : Geo inc :=
  routeOf inc (h.apart_A hx a.1.2.1 a.1.2.2 a.2.1.2.1 a.2.1.2.2 a.2.2.2.1 a.2.2.2.2)
    a.1.2.1 hx a.2.1.2.1 a.2.2.2.1

/-- The geodesic served by a middle slot. -/
def carryB (h : IsGQ inc s t) {x : P} {m : L} (hx : inc x m) (a : SlotB inc x m) : Geo inc :=
  routeOf inc (h.apart_B hx a.1.2.1 a.1.2.2 a.2.1.2.1 a.2.1.2.2 a.2.2.2.1 a.2.2.2.2)
    hx a.1.2.1 a.2.1.2.1 a.2.2.2.1

/-- Every geodesic `p - l - y - l' - p'` of a demand has a slot on each of
its four flags. -/
theorem IsGQ.path (h : IsGQ inc s t) (d : Dem inc) (y : Mid inc d.1) :
    ∃ (l l' : L) (h₁ : inc (dfst d) l) (h₂ : inc y.1 l) (h₃ : inc y.1 l')
      (h₄ : inc (dsnd d) l') (a₁ : SlotA inc (dfst d) l) (b₂ : SlotB inc y.1 l)
      (b₃ : SlotB inc y.1 l') (a₄ : SlotA inc (dsnd d) l'),
      carryA h h₁ a₁ = ⟨d, y⟩ ∧ carryB h h₂ b₂ = ⟨d, y⟩ ∧ carryB h h₃ b₃ = ⟨d, y⟩ ∧
        carryA h h₄ a₄ = ⟨d, y⟩ := by
  obtain ⟨l, hyl, hpl⟩ := y.2 _ (dfst_mem d)
  obtain ⟨l', hyl', hpl'⟩ := y.2 _ (dsnd_mem d)
  have hopp := dem_opp d
  have hyp : y.1 ≠ dfst d := fun e => hopp ⟨l', e ▸ hyl', hpl'⟩
  have hyp' : y.1 ≠ dsnd d := fun e => hopp ⟨l, hpl, e ▸ hyl⟩
  have hll : l ≠ l' := fun e => hopp ⟨l, hpl, e ▸ hpl'⟩
  refine ⟨l, l', hpl, hyl, hyl', hpl',
    ⟨⟨y.1, hyl, hyp⟩, ⟨l', hyl', hll.symm⟩, ⟨dsnd d, hpl', hyp'.symm⟩⟩,
    (⟨dfst d, hpl, hyp.symm⟩, ⟨⟨l', hyl', hll.symm⟩, ⟨dsnd d, hpl', hyp'.symm⟩⟩),
    (⟨dsnd d, hpl', hyp'.symm⟩, ⟨⟨l, hyl, hll⟩, ⟨dfst d, hpl, hyp.symm⟩⟩),
    ⟨⟨y.1, hyl', hyp'⟩, ⟨l, hyl, hll⟩, ⟨dfst d, hpl, hyp.symm⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact route_eq _ _ _ _ _ (dem_eq d) rfl
  · exact route_eq _ _ _ _ _ (dem_eq d) rfl
  · exact route_eq _ _ _ _ _ ((dem_eq d).trans Sym2.eq_swap) rfl
  · exact route_eq _ _ _ _ _ ((dem_eq d).trans Sym2.eq_swap) rfl

theorem card_sigma_const {α : Type} {β : α → Type} [Finite α] [∀ a, Finite (β a)] (c : ℕ)
    (h : ∀ a, Nat.card (β a) = c) : Nat.card (Σ a, β a) = Nat.card α * c := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

theorem IsGQ.card_on' (h : IsGQ inc s t) [Finite P] {x : P} {m : L} (hx : inc x m) :
    Nat.card {p : P // inc p m ∧ p ≠ x} = s := by
  have e := card_punctured (fun p : P => inc p m) x hx
  rw [h.on] at e
  omega

theorem IsGQ.card_thru' (h : IsGQ inc s t) [Finite L] {x : P} {m : L} (hx : inc x m) :
    Nat.card {l : L // inc x l ∧ l ≠ m} = t :=
  h.dual.card_on' hx

theorem IsGQ.card_slotA (h : IsGQ inc s t) [Finite P] [Finite L] {x : P} {m : L}
    (hx : inc x m) : Nat.card (SlotA inc x m) = s * (t * s) := by
  have h₁ (y : {y : P // inc y m ∧ y ≠ x}) :
      Nat.card (Σ l : {l : L // inc y.1 l ∧ l ≠ m}, {p : P // inc p l.1 ∧ p ≠ y.1}) = t * s := by
    rw [card_sigma_const s fun l => h.card_on' l.2.1, h.card_thru' y.2.1]
  rw [card_sigma_const (t * s) h₁, h.card_on' hx]

theorem IsGQ.card_slotB (h : IsGQ inc s t) [Finite P] [Finite L] {x : P} {m : L}
    (hx : inc x m) : Nat.card (SlotB inc x m) = s * (t * s) := by
  rw [Nat.card_prod, h.card_on' hx, card_sigma_const s fun l => h.card_on' l.2.1,
    h.card_thru' hx]

/-- A pair of points on no common line has `t + 1` geodesics, one through
every line on its source. -/
theorem IsGQ.card_mid (h : IsGQ inc s t) (d : Dem inc) : Nat.card (Mid inc d.1) = t + 1 := by
  rw [← h.thru (dfst d)]
  have hopp := dem_opp d
  let f : Mid inc d.1 → {l : L // inc (dfst d) l} := fun y =>
    ⟨Classical.choose (y.2 _ (dfst_mem d)), (Classical.choose_spec (y.2 _ (dfst_mem d))).2⟩
  have hf (y : Mid inc d.1) : inc y.1 (f y).1 := (Classical.choose_spec (y.2 _ (dfst_mem d))).1
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun y₁ y₂ e => ?_, fun l => ?_⟩)
  · obtain ⟨l₁, a₁, b₁⟩ := y₁.2 _ (dsnd_mem d)
    obtain ⟨l₂, a₂, b₂⟩ := y₂.2 _ (dsnd_mem d)
    have hn : ¬inc (dsnd d) (f y₁).1 := fun k => hopp ⟨_, (f y₁).2, k⟩
    have h2 : inc y₂.1 (f y₁).1 := by
      rw [e]
      exact hf y₂
    exact Subtype.ext (h.uniq hn b₁ a₁ (hf y₁) b₂ a₂ h2).1
  · have hn : ¬inc (dsnd d) l.1 := fun k => hopp ⟨_, l.2, k⟩
    obtain ⟨y, l', a, b, c⟩ := h.proj hn
    have hmid : ∀ p ∈ d.1, ∃ n, inc y n ∧ inc p n := by
      intro p hp
      rw [dem_eq d, Sym2.mem_iff] at hp
      rcases hp with rfl | rfl
      exacts [⟨l.1, c, l.2⟩, ⟨l', b, a⟩]
    have hy : y ≠ dfst d := fun e => hopp ⟨l', e ▸ b, a⟩
    exact ⟨⟨y, hmid⟩, Subtype.ext
      ((h.eq_or_eq (hf ⟨y, hmid⟩) (f ⟨y, hmid⟩).2 c l.2).resolve_left hy)⟩

/-- Through a flag `(x, m)`, the points on no common line with `x` are
reached by exactly one end slot each. -/
theorem IsGQ.card_opp (h : IsGQ inc s t) [Finite P] [Finite L] (x : P) :
    Nat.card {p : P // ¬∃ n, inc x n ∧ inc p n} = s * (t * s) := by
  have hne : Nonempty {l : L // inc x l} := by
    refine (Nat.card_pos_iff.mp ?_).1
    rw [h.thru]
    omega
  obtain ⟨⟨m, hx⟩⟩ := hne
  rw [← h.card_slotA hx]
  symm
  let g : SlotA inc x m → {p : P // ¬∃ n, inc x n ∧ inc p n} := fun a =>
    ⟨a.2.2.1, h.apart_A hx a.1.2.1 a.1.2.2 a.2.1.2.1 a.2.1.2.2 a.2.2.2.1 a.2.2.2.2⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · rintro ⟨⟨y, hy, hyx⟩, ⟨l, hl, hlm⟩, ⟨p, hp, hpy⟩⟩
      ⟨⟨y', hy', hyx'⟩, ⟨l', hl', hlm'⟩, ⟨p', hp', hpy'⟩⟩ e
    obtain rfl : p = p' := congrArg Subtype.val e
    have hpm : ¬inc p m := fun k => hlm ((h.eq_or_eq hp hl k hy).resolve_left hpy)
    obtain ⟨rfl, rfl⟩ := h.uniq hpm hp hl hy hp' hl' hy'
    rfl
  · rintro ⟨p, hp⟩
    have hpm : ¬inc p m := fun k => hp ⟨m, hx, k⟩
    obtain ⟨y, l, a, b, c⟩ := h.proj hpm
    have hyx : y ≠ x := fun e => hp ⟨l, e ▸ b, a⟩
    have hlm : l ≠ m := fun e => hpm (e ▸ a)
    have hpy : p ≠ y := fun e => hpm (e ▸ c)
    exact ⟨⟨⟨y, c, hyx⟩, ⟨l, b, hlm⟩, ⟨p, a, hpy⟩⟩, rfl⟩

/-- Every demand is met by exactly two ordered pairs. -/
theorem IsGQ.card_dem (h : IsGQ inc s t) [Finite P] [Finite L] :
    2 * Nat.card (Dem inc) = Nat.card P * (s * (t * s)) := by
  let g : (Σ x : P, {p : P // ¬∃ n, inc x n ∧ inc p n}) → Dem inc := fun a =>
    demOf inc a.1 a.2.1 a.2.2
  have fib (d : Dem inc) : Nat.card {a // g a = d} = 2 := by
    have hopp := dem_opp d
    have hopp' : ¬∃ n, inc (dsnd d) n ∧ inc (dfst d) n := fun ⟨n, a, b⟩ => hopp ⟨n, b, a⟩
    have hne : dfst d ≠ dsnd d := by
      intro e
      have hl : Nonempty {l : L // inc (dfst d) l} := by
        refine (Nat.card_pos_iff.mp ?_).1
        rw [h.thru]
        omega
      obtain ⟨⟨l, hl⟩⟩ := hl
      exact hopp ⟨l, hl, e ▸ hl⟩
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨⟨dfst d, dsnd d, hopp⟩, Subtype.ext (dem_eq d).symm⟩,
      ⟨⟨dsnd d, dfst d, hopp'⟩, Subtype.ext ((dem_eq d).trans Sym2.eq_swap).symm⟩, ?_, ?_⟩
    · intro e
      exact hne (congrArg (fun a => a.1.1) e)
    · refine Set.eq_univ_of_forall ?_
      rintro ⟨⟨x, p, hp⟩, ha⟩
      have e : s(x, p) = d.1 := congrArg Subtype.val ha
      rw [dem_eq d, Sym2.eq_iff] at e
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [← card_sigma_const _ h.card_opp, ← Nat.card_congr (Equiv.sigmaFiberEquiv g),
    card_sigma_const 2 fib, Nat.mul_comm]

/-- The flags of an incidence relation. -/
abbrev Flg (inc : P → L → Prop) : Type := {f : P × L // inc f.1 f.2}

theorem IsGQ.card_flg (h : IsGQ inc s t) [Finite P] [Finite L] :
    Nat.card (Flg inc) = Nat.card P * (t + 1) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (p : P) (l : L) => inc p l)]
  exact card_sigma_const _ h.thru

theorem card_flg_dual [Finite P] [Finite L] :
    Nat.card (Flg (dualInc inc)) = Nat.card (Flg inc) :=
  Nat.card_congr ((Equiv.prodComm L P).subtypeEquiv fun _ => Iff.rfl)

/-- With `q + 1` points on a line and `q + 1` lines on a point, the
demands of both kinds and the flags are in the ratio `q³ : q + 1`. -/
theorem IsGQ.card_total {q : ℕ} (h : IsGQ inc q q) [Finite P] [Finite L] :
    (Nat.card (Dem inc) + Nat.card (Dem (dualInc inc))) * (q + 1) = Nat.card (Flg inc) * q ^ 3 := by
  have a := h.card_dem
  have b := h.dual.card_dem
  have c := h.card_flg
  have c' := h.dual.card_flg
  rw [card_flg_dual] at c'
  zify at a b c c' ⊢
  have key : (2 : ℤ) * ((Nat.card (Dem inc) + Nat.card (Dem (dualInc inc))) * (q + 1)) =
      2 * (Nat.card (Flg inc) * q ^ 3) := by
    linear_combination (q + 1 : ℤ) * a + (q + 1 : ℤ) * b - (q : ℤ) ^ 3 * c - (q : ℤ) ^ 3 * c'
  linarith

/-- The slots of a flag: end and middle slots for pairs of points, and the
same for pairs of lines. -/
abbrev QSlot (inc : P → L → Prop) (f : Flg inc) : Type :=
  (SlotA inc f.1.1 f.1.2 ⊕ SlotB inc f.1.1 f.1.2) ⊕
    (SlotA (dualInc inc) f.1.2 f.1.1 ⊕ SlotB (dualInc inc) f.1.2 f.1.1)

/-- The incidence graph of a quadrangle with its antipodal demands: every
unordered pair of points on no common line, and every unordered pair of
lines with no common point, exchanges messages indexed by `T`; every flag
is a bundle of supply slots indexed by `S`. -/
def quadPorts (inc : P → L → Prop) (T S : Type) :
    Ports (P ⊕ L) ((Dem inc ⊕ Dem (dualInc inc)) × T) (Flg inc × S) where
  s i := Sum.elim (fun d => .inl (dfst d)) (fun d => .inr (dfst d)) i.1
  t i := Sum.elim (fun d => .inl (dsnd d)) (fun d => .inr (dsnd d)) i.1
  l e := .inl e.1.1.1
  r e := .inr e.1.1.2

/-- The geodesic served by a slot of a flag. -/
def qcarry (h : IsGQ inc s t) (f : Flg inc) : QSlot inc f → Geo inc ⊕ Geo (dualInc inc) :=
  Sum.elim (Sum.elim (fun a => .inl (carryA h f.2 a)) (fun a => .inl (carryB h f.2 a)))
    (Sum.elim (fun a => .inr (carryA h.dual f.2 a)) (fun a => .inr (carryB h.dual f.2 a)))

variable {T S : Type} (τ : ∀ d : Dem inc, Mid inc d.1 ≃ T)
  (τ' : ∀ d : Dem (dualInc inc), Mid (dualInc inc) d.1 ≃ T) (φ : ∀ f : Flg inc, QSlot inc f ≃ S)

/-- The message of a geodesic once geodesics are numbered. -/
def qname : Geo inc ⊕ Geo (dualInc inc) → (Dem inc ⊕ Dem (dualInc inc)) × T :=
  Sum.elim (fun ρ => (.inl ρ.1, τ ρ.1 ρ.2)) (fun ρ => (.inr ρ.1, τ' ρ.1 ρ.2))

/-- The message carried by a slot once geodesics and slots are numbered. -/
def qslotName (h : IsGQ inc s t) (e : Flg inc × S) : (Dem inc ⊕ Dem (dualInc inc)) × T :=
  qname τ τ' (qcarry h e.1 ((φ e.1).symm e.2))

theorem qslotName_eq (h : IsGQ inc s t) (f : Flg inc) (z : QSlot inc f)
    (ρ : Geo inc ⊕ Geo (dualInc inc)) (hz : qcarry h f z = ρ) :
    qslotName τ τ' φ h (f, φ f z) = qname τ τ' ρ := by
  unfold qslotName
  rw [Equiv.symm_apply_apply, hz]

/-- **Geodesic routing in a generalized quadrangle.** Every antipodal pair
sends one symbol along each of its geodesics, and every slot of every flag
carries exactly one of them. -/
def quadRouting (h : IsGQ inc s t) (K : Type) [Field K] :
    (quadPorts inc T S).LinearND (fun _ => (Dem inc ⊕ Dem (dualInc inc)) × T → K) K where
  src i := proj i
  dst i := proj i
  lval e := proj (qslotName τ τ' φ h e)
  rval e := proj (qslotName τ τ' φ h e)
  sound a ha := by
    rintro ⟨d | d, u⟩
    · obtain ⟨y, rfl⟩ := (τ d).surjective u
      obtain ⟨l, l', h₁, h₂, h₃, h₄, a₁, b₂, b₃, a₄, e₁, e₂, e₃, e₄⟩ := h.path d y
      have k₁ := ha ((⟨(dfst d, l), h₁⟩ : Flg inc), φ ⟨(dfst d, l), h₁⟩ (.inl (.inl a₁)))
      rw [qslotName_eq τ τ' φ h ⟨(dfst d, l), h₁⟩ (.inl (.inl a₁)) (.inl ⟨d, y⟩)
        (congrArg Sum.inl e₁)] at k₁
      have k₂ := ha ((⟨(y.1, l), h₂⟩ : Flg inc), φ ⟨(y.1, l), h₂⟩ (.inl (.inr b₂)))
      rw [qslotName_eq τ τ' φ h ⟨(y.1, l), h₂⟩ (.inl (.inr b₂)) (.inl ⟨d, y⟩)
        (congrArg Sum.inl e₂)] at k₂
      have k₃ := ha ((⟨(y.1, l'), h₃⟩ : Flg inc), φ ⟨(y.1, l'), h₃⟩ (.inl (.inr b₃)))
      rw [qslotName_eq τ τ' φ h ⟨(y.1, l'), h₃⟩ (.inl (.inr b₃)) (.inl ⟨d, y⟩)
        (congrArg Sum.inl e₃)] at k₃
      have k₄ := ha ((⟨(dsnd d, l'), h₄⟩ : Flg inc), φ ⟨(dsnd d, l'), h₄⟩ (.inl (.inl a₄)))
      rw [qslotName_eq τ τ' φ h ⟨(dsnd d, l'), h₄⟩ (.inl (.inl a₄)) (.inl ⟨d, y⟩)
        (congrArg Sum.inl e₄)] at k₄
      exact k₁.trans (k₂.symm.trans (k₃.trans k₄.symm))
    · obtain ⟨y, rfl⟩ := (τ' d).surjective u
      obtain ⟨l, l', h₁, h₂, h₃, h₄, a₁, b₂, b₃, a₄, e₁, e₂, e₃, e₄⟩ := h.dual.path d y
      have k₁ := ha ((⟨(l, dfst d), h₁⟩ : Flg inc), φ ⟨(l, dfst d), h₁⟩ (.inr (.inl a₁)))
      rw [qslotName_eq τ τ' φ h ⟨(l, dfst d), h₁⟩ (.inr (.inl a₁)) (.inr ⟨d, y⟩)
        (congrArg Sum.inr e₁)] at k₁
      have k₂ := ha ((⟨(l, y.1), h₂⟩ : Flg inc), φ ⟨(l, y.1), h₂⟩ (.inr (.inr b₂)))
      rw [qslotName_eq τ τ' φ h ⟨(l, y.1), h₂⟩ (.inr (.inr b₂)) (.inr ⟨d, y⟩)
        (congrArg Sum.inr e₂)] at k₂
      have k₃ := ha ((⟨(l', y.1), h₃⟩ : Flg inc), φ ⟨(l', y.1), h₃⟩ (.inr (.inr b₃)))
      rw [qslotName_eq τ τ' φ h ⟨(l', y.1), h₃⟩ (.inr (.inr b₃)) (.inr ⟨d, y⟩)
        (congrArg Sum.inr e₃)] at k₃
      have k₄ := ha ((⟨(l', dsnd d), h₄⟩ : Flg inc), φ ⟨(l', dsnd d), h₄⟩ (.inr (.inl a₄)))
      rw [qslotName_eq τ τ' φ h ⟨(l', dsnd d), h₄⟩ (.inr (.inl a₄)) (.inr ⟨d, y⟩)
        (congrArg Sum.inr e₄)] at k₄
      exact k₁.symm.trans (k₂.trans (k₃.symm.trans k₄))
  lift := LinearMap.pi fun _ => LinearMap.id
  matchEdge _ _ := rfl
  read _ _ := rfl

/-- Routing attains `(q + 1) / (4 q³)` in every generalized quadrangle of
order `(q, q)`, over every field. -/
theorem quad_routing {q : ℕ} (h : IsGQ inc q q) [Finite P] [Finite L] [Finite T] [Finite S]
    (K : Type) [Field K] (hT : Nat.card T = q + 1) (hS : Nat.card S = 4 * q ^ 3) :
    Nonempty ((quadPorts inc T S).LinearND
      (fun _ => (Dem inc ⊕ Dem (dualInc inc)) × T → K) K) := by
  have τ (d : Dem inc) : Nonempty (Mid inc d.1 ≃ T) :=
    Finite.card_eq.mp ((h.card_mid d).trans hT.symm)
  have τ' (d : Dem (dualInc inc)) : Nonempty (Mid (dualInc inc) d.1 ≃ T) :=
    Finite.card_eq.mp ((h.dual.card_mid d).trans hT.symm)
  have φ (f : Flg inc) : Nonempty (QSlot inc f ≃ S) := by
    refine Finite.card_eq.mp ?_
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, h.card_slotA f.2, h.card_slotB f.2,
      h.dual.card_slotA f.2, h.dual.card_slotB f.2, hS]
    ring
  exact ⟨quadRouting (fun d => (τ d).some) (fun d => (τ' d).some) (fun f => (φ f).some) h K⟩

end Quadrangle

section Certificate
variable {P L : Type} {inc : P → L → Prop} {s t : ℕ}

/-- A rank-metric certificate of ratio one quarter: labels on points and
lines whose difference has rank at most `r` on flags and full rank `4 r`
on pairs of points on no common line and on pairs of lines with no common
point. -/
structure QuadCert (K : Type) (inc : P → L → Prop) (U : Type) [Field K] [AddCommGroup U]
    [Module K U] where
  Θ : P ⊕ L → U →ₗ[K] U
  r : ℕ
  pos : 0 < r
  dim : finrank K U = 4 * r
  flag : ∀ p l, inc p l → finrank K (range (Θ (.inl p) - Θ (.inr l))) ≤ r
  pts : ∀ p p', (¬∃ l, inc p l ∧ inc p' l) → Function.Injective (Θ (.inl p) - Θ (.inl p'))
  lns : ∀ l l', (¬∃ p, inc p l ∧ inc p l') → Function.Injective (Θ (.inr l) - Θ (.inr l'))

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U]

/-- A certificate for a quadrangle is a certificate for its dual. -/
def QuadCert.dual (c : QuadCert K inc U) : QuadCert K (dualInc inc) U where
  Θ v := c.Θ v.swap
  r := c.r
  pos := c.pos
  dim := c.dim
  flag l p h := by
    rw [rank_symm]
    exact c.flag p l h
  pts l l' h := c.lns l l' h
  lns p p' h := c.pts p p' h

@[simp] theorem QuadCert.dual_inl (c : QuadCert K inc U) (l : L) :
    c.dual.Θ (.inl l) = c.Θ (.inr l) := rfl

@[simp] theorem QuadCert.dual_inr (c : QuadCert K inc U) (p : P) :
    c.dual.Θ (.inr p) = c.Θ (.inl p) := rfl

@[simp] theorem QuadCert.dual_r (c : QuadCert K inc U) : c.dual.r = c.r := rfl

/-- A certificate bounds every linear code on the incidence graph:
`4 |antipodal pairs| |T| ≤ |flags| |S|`. -/
theorem QuadCert.bound [Module.Finite K U] [Finite P] [Finite L] {T S : Type} [Finite T]
    [Finite S] {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (c : QuadCert K inc U) (C : (quadPorts inc T S).LinearND A K) :
    4 * (Nat.card (Dem inc ⊕ Dem (dualInc inc)) * Nat.card T) ≤
      Nat.card (Flg inc) * Nat.card S := by
  have := Fintype.ofFinite ((Dem inc ⊕ Dem (dualInc inc)) × T)
  have := Fintype.ofFinite (Flg inc × S)
  have dem (d : (Dem inc ⊕ Dem (dualInc inc)) × T) : Function.Injective
      (c.Θ ((quadPorts inc T S).s d) - c.Θ ((quadPorts inc T S).t d)) := by
    rcases d with ⟨d | d, u⟩
    · exact c.pts _ _ (dem_opp d)
    · exact c.lns _ _ (dem_opp d)
  have h := rank_embedding_lin C c.Θ c.r (fun e => c.flag _ _ e.1.2) dem
  rw [c.dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.card_prod, Nat.mul_comm 4, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h c.pos

/-- In a quadrangle of order `(q, q)`, a certificate gives
`4 q³ B ≤ (q + 1) M` for `B` symbols per antipodal pair and `M` slots per
flag. -/
theorem QuadCert.rate [Module.Finite K U] [Finite P] [Finite L] [Nonempty P] {q B M : ℕ}
    {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (c : QuadCert K inc U) (h : IsGQ inc q q)
    (C : (quadPorts inc (Fin B) (Fin M)).LinearND A K) : 4 * q ^ 3 * B ≤ (q + 1) * M := by
  have hb := c.bound C
  rw [Nat.card_fin, Nat.card_fin, Nat.card_sum] at hb
  have hc := h.card_total
  have hF : 0 < Nat.card (Flg inc) := by
    rw [h.card_flg]
    exact Nat.mul_pos Nat.card_pos (Nat.succ_pos q)
  refine Nat.le_of_mul_le_mul_left ?_ hF
  calc Nat.card (Flg inc) * (4 * q ^ 3 * B)
      = 4 * ((Nat.card (Dem inc) + Nat.card (Dem (dualInc inc))) * B) * (q + 1) := by
        rw [show Nat.card (Flg inc) * (4 * q ^ 3 * B) = 4 * B * (Nat.card (Flg inc) * q ^ 3) by
          ring, ← hc]
        ring
    _ ≤ Nat.card (Flg inc) * M * (q + 1) := Nat.mul_le_mul_right _ hb
    _ = Nat.card (Flg inc) * ((q + 1) * M) := by ring

theorem QuadCert.rank_opp (c : QuadCert K inc U) {p p' : P}
    (h : ¬∃ l, inc p l ∧ inc p' l) :
    finrank K (range (c.Θ (.inl p) - c.Θ (.inl p'))) = 4 * c.r := by
  rw [LinearMap.finrank_range_of_inj (c.pts p p' h), c.dim]

theorem QuadCert.rank_col_le [Module.Finite K U] (c : QuadCert K inc U) {p p' : P} {l : L}
    (h₁ : inc p l) (h₂ : inc p' l) :
    finrank K (range (c.Θ (.inl p) - c.Θ (.inl p'))) ≤ 2 * c.r := by
  have tr := rank_triangle (c.Θ (.inl p)) (c.Θ (.inr l)) (c.Θ (.inl p'))
  have a := c.flag p l h₁
  have b := c.flag p' l h₂
  rw [rank_symm] at b
  omega

theorem QuadCert.rank_col_ge [Module.Finite K U] [Finite P] [Finite L] (c : QuadCert K inc U)
    (h : IsGQ inc s t) (hs : 0 < s) (ht : 0 < t) {p p' : P} {l : L} (hne : p ≠ p')
    (h₁ : inc p l) (h₂ : inc p' l) :
    2 * c.r ≤ finrank K (range (c.Θ (.inl p) - c.Θ (.inl p'))) := by
  obtain ⟨⟨m, hm, hml⟩⟩ : Nonempty {m : L // inc p' m ∧ m ≠ l} :=
    (Nat.card_pos_iff.mp (by rw [h.card_thru' h₂]; exact ht)).1
  obtain ⟨⟨q, hq, hqp⟩⟩ : Nonempty {q : P // inc q m ∧ q ≠ p'} :=
    (Nat.card_pos_iff.mp (by rw [h.card_on' hm]; exact hs)).1
  have ho := c.rank_opp (h.apart_B h₂ h₁ hne hm hml hq hqp)
  have tr := rank_triangle (c.Θ (.inl p)) (c.Θ (.inl p')) (c.Θ (.inl q))
  have le := c.rank_col_le hm hq
  omega

theorem QuadCert.rank_flag_ge [Module.Finite K U] [Finite P] [Finite L] (c : QuadCert K inc U)
    (h : IsGQ inc s t) (hs : 0 < s) (ht : 0 < t) {p : P} {l : L} (h₁ : inc p l) :
    c.r ≤ finrank K (range (c.Θ (.inl p) - c.Θ (.inr l))) := by
  obtain ⟨⟨q, hq, hqp⟩⟩ : Nonempty {q : P // inc q l ∧ q ≠ p} :=
    (Nat.card_pos_iff.mp (by rw [h.card_on' h₁]; exact hs)).1
  have ge := c.rank_col_ge h hs ht hqp.symm h₁ hq
  have tr := rank_triangle (c.Θ (.inl p)) (c.Θ (.inr l)) (c.Θ (.inl q))
  have b := c.flag q l hq
  rw [rank_symm] at b
  omega

theorem QuadCert.rank_anti_ge [Module.Finite K U] [Finite P] [Finite L] (c : QuadCert K inc U)
    (h : IsGQ inc s t) (hs : 0 < s) {p : P} {l : L} (hn : ¬inc p l) :
    3 * c.r ≤ finrank K (range (c.Θ (.inl p) - c.Θ (.inr l))) := by
  obtain ⟨y, m, a, b, e⟩ := h.proj hn
  obtain ⟨⟨q, hq, hqy⟩⟩ : Nonempty {q : P // inc q l ∧ q ≠ y} :=
    (Nat.card_pos_iff.mp (by rw [h.card_on' e]; exact hs)).1
  have ho := c.rank_opp (p := p) (p' := q)
    fun ⟨n, hn₁, hn₂⟩ => hqy (h.uniq hn a b e hn₁ hn₂ hq).1.symm
  have tr := rank_triangle (c.Θ (.inl p)) (c.Θ (.inr l)) (c.Θ (.inl q))
  have f := c.flag q l hq
  rw [rank_symm] at f
  omega

open Classical in
/-- Distance in the incidence graph of a generalized quadrangle. -/
def quadDist (inc : P → L → Prop) : P ⊕ L → P ⊕ L → ℕ
  | .inl p, .inl p' => if p = p' then 0 else if ∃ l, inc p l ∧ inc p' l then 2 else 4
  | .inr l, .inr l' => if l = l' then 0 else if ∃ p, inc p l ∧ inc p l' then 2 else 4
  | .inl p, .inr l => if inc p l then 1 else 3
  | .inr l, .inl p => if inc p l then 1 else 3

/-- **The labels are a scaled isometry.** Any certificate of ratio one
quarter dominates the graph metric: the rank of the label difference of
two vertices is at least `r` times their distance. -/
theorem QuadCert.dist_le [Module.Finite K U] [Finite P] [Finite L] (c : QuadCert K inc U)
    (h : IsGQ inc s t) (hs : 0 < s) (ht : 0 < t) (a b : P ⊕ L) :
    c.r * quadDist inc a b ≤ finrank K (range (c.Θ a - c.Θ b)) := by
  classical
  rcases a with p | l <;> rcases b with p' | l'
  · by_cases e : p = p'
    · simp [quadDist, e]
    · by_cases k : ∃ n, inc p n ∧ inc p' n
      · obtain ⟨n, k₁, k₂⟩ := k
        have key := c.rank_col_ge h hs ht e k₁ k₂
        have k : ∃ n, inc p n ∧ inc p' n := ⟨n, k₁, k₂⟩
        simpa [quadDist, e, k, mul_comm] using key
      · simpa [quadDist, e, k, mul_comm] using (c.rank_opp k).ge
  · by_cases k : inc p l'
    · simpa [quadDist, k] using c.rank_flag_ge h hs ht k
    · simpa [quadDist, k, mul_comm] using c.rank_anti_ge h hs k
  · rw [rank_symm]
    by_cases k : inc p' l
    · simpa [quadDist, k] using c.rank_flag_ge h hs ht k
    · simpa [quadDist, k, mul_comm] using c.rank_anti_ge h hs k
  · by_cases e : l = l'
    · simp [quadDist, e]
    · by_cases k : ∃ n, inc n l ∧ inc n l'
      · obtain ⟨n, k₁, k₂⟩ := k
        have key : 2 * c.r ≤ finrank K (range (c.Θ (.inr l) - c.Θ (.inr l'))) :=
          c.dual.rank_col_ge h.dual ht hs e k₁ k₂
        have k : ∃ n, inc n l ∧ inc n l' := ⟨n, k₁, k₂⟩
        simpa [quadDist, e, k, mul_comm] using key
      · have key : finrank K (range (c.Θ (.inr l) - c.Θ (.inr l'))) = 4 * c.r :=
          c.dual.rank_opp k
        simpa [quadDist, e, k, mul_comm] using key.ge

/-- An arbitrary demand pattern on the incidence graph: demand `i` sends
one symbol from `σ i` to `τ i`, and every flag is a bundle of slots
indexed by `S`. -/
def quadDemand (inc : P → L → Prop) {I : Type} (σ τ : I → P ⊕ L) (S : Type) :
    Ports (P ⊕ L) I (Flg inc × S) where
  s := σ
  t := τ
  l e := .inl e.1.1.1
  r e := .inr e.1.1.2

/-- **Distance bound for every demand pattern.** Under a certificate, the
distances of the demands of any linear code sum to at most the number of
slots, whatever the sources and sinks are. -/
theorem QuadCert.distance_bound {I S : Type} [Fintype I] [Finite P] [Finite L] [Finite S]
    [Module.Finite K U] {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (c : QuadCert K inc U) (h : IsGQ inc s t) (hs : 0 < s) (ht : 0 < t) (σ τ : I → P ⊕ L)
    (C : (quadDemand inc σ τ S).LinearND A K) :
    ∑ i, quadDist inc (σ i) (τ i) ≤ Nat.card (Flg inc) * Nat.card S := by
  have := Fintype.ofFinite (Flg inc × S)
  have hd := rank_duality C c.Θ
  have lo : c.r * ∑ i, quadDist inc (σ i) (τ i) ≤
      ∑ i, finrank K (range (c.Θ (σ i) - c.Θ (τ i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => c.dist_le h hs ht _ _
  have hi : ∑ e : Flg inc × S, finrank K (range (c.Θ (.inl e.1.1.1) - c.Θ (.inr e.1.1.2))) ≤
      c.r * (Nat.card (Flg inc) * Nat.card S) := by
    refine (Finset.sum_le_sum fun e _ => c.flag _ _ e.1.2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left (lo.trans (hd.trans hi)) c.pos

end Certificate

section Symplectic
variable {R : Type} [CommRing R]

/-- The standard symplectic form on `R⁴`. -/
def symp : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x 0 * y 2 - x 2 * y 0 + x 1 * y 3 - x 3 * y 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem symp_apply (x y : Fin 4 → R) :
    symp x y = x 0 * y 2 - x 2 * y 0 + x 1 * y 3 - x 3 * y 1 := rfl

@[simp] theorem symp_self (x : Fin 4 → R) : symp x x = 0 := by
  rw [symp_apply]
  ring

theorem symp_swap (x y : Fin 4 → R) : symp y x = -symp x y := by
  rw [symp_apply, symp_apply]
  ring

theorem symp_nondeg {x : Fin 4 → R} (h : ∀ y, symp x y = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa [symp_apply] using h ![0, 0, 1, 0]
  · simpa [symp_apply] using h ![0, 0, 0, 1]
  · simpa [symp_apply] using h ![1, 0, 0, 0]
  · simpa [symp_apply] using h ![0, 1, 0, 0]

/-- A hyperbolic frame: two isotropic pairs in duality. -/
structure Hyperbolic (y₁ y₂ z₁ z₂ : Fin 4 → R) : Prop where
  yy : symp y₁ y₂ = 0
  zz : symp z₁ z₂ = 0
  d11 : symp y₁ z₁ = 1
  d12 : symp y₁ z₂ = 0
  d21 : symp y₂ z₁ = 0
  d22 : symp y₂ z₂ = 1

variable {y₁ y₂ z₁ z₂ : Fin 4 → R}

theorem Hyperbolic.yy' (h : Hyperbolic y₁ y₂ z₁ z₂) : symp y₂ y₁ = 0 := by
  rw [symp_swap, h.yy, neg_zero]

theorem Hyperbolic.zz' (h : Hyperbolic y₁ y₂ z₁ z₂) : symp z₂ z₁ = 0 := by
  rw [symp_swap, h.zz, neg_zero]

/-- A hyperbolic frame spans: every vector is recovered from its pairings
with the frame. -/
theorem Hyperbolic.complete (h : Hyperbolic y₁ y₂ z₁ z₂) (v : Fin 4 → R) :
    v = symp v z₁ • y₁ + symp v z₂ • y₂ + symp y₁ v • z₁ + symp y₂ v • z₂ := by
  let M : Matrix (Fin 4) (Fin 4) R := Matrix.of ![y₁, y₂, z₁, z₂]
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of
    ![![z₁ 2, z₂ 2, -y₁ 2, -y₂ 2], ![z₁ 3, z₂ 3, -y₁ 3, -y₂ 3],
      ![-z₁ 0, -z₂ 0, y₁ 0, y₂ 0], ![-z₁ 1, -z₂ 1, y₁ 1, y₂ 1]]
  have e1 := h.yy
  have e2 := h.zz
  have e3 := h.d11
  have e4 := h.d12
  have e5 := h.d21
  have e6 := h.d22
  rw [symp_apply] at e1 e2 e3 e4 e5 e6
  have h1 : M * A = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [M, A, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first
        | ring1
        | linear_combination e1
        | linear_combination e2
        | linear_combination e3
        | linear_combination e4
        | linear_combination e5
        | linear_combination e6
        | linear_combination -e1
        | linear_combination -e2
  have h2 : A * M = 1 := mul_eq_one_comm.mp h1
  have k0 := congrFun (congrFun h2 0)
  have k1 := congrFun (congrFun h2 1)
  have k2 := congrFun (congrFun h2 2)
  have k3 := congrFun (congrFun h2 3)
  funext l
  have k0 := k0 l
  have k1 := k1 l
  have k2 := k2 l
  have k3 := k3 l
  simp only [Matrix.mul_apply, Fin.sum_univ_four, M, A, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k2 k3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, symp_apply]
  fin_cases l <;> simp [Matrix.one_apply] at k0 k1 k2 k3 ⊢ <;>
    linear_combination -(v 0) * k0 - v 1 * k1 - v 2 * k2 - v 3 * k3

/-- The projector onto the first pair of a hyperbolic frame along the
second. -/
def half (y₁ y₂ z₁ z₂ : Fin 4 → R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  (symp.flip z₁).smulRight y₁ + (symp.flip z₂).smulRight y₂

theorem half_apply (y₁ y₂ z₁ z₂ v : Fin 4 → R) :
    half y₁ y₂ z₁ z₂ v = symp v z₁ • y₁ + symp v z₂ • y₂ := rfl

/-- The projector onto the hyperplane orthogonal to `x` along `z`, where
`e` inverts the pairing of `x` and `z`. -/
def ptA (x z : Fin 4 → R) (e : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.id - (e • symp x).smulRight z

theorem ptA_apply (x z : Fin 4 → R) (e : R) (c : Fin 4 → R) :
    ptA x z e c = c - (e * symp x c) • z := rfl

/-- The projector onto `x` along the hyperplane orthogonal to `z`. -/
def ptB (x z : Fin 4 → R) (e : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  (e • symp.flip z).smulRight x

theorem ptB_apply (x z : Fin 4 → R) (e : R) (c : Fin 4 → R) :
    ptB x z e c = (e * symp c z) • x := rfl

/-- Two endomorphisms of `R⁴` glued along the colours `(1, φ)` and
`(1, φ + 1)` of `R²`: `f` acts on the first colour and `g` on the
second. -/
def twist (φ : R) (f g : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) :
    (Fin 4 → R) × (Fin 4 → R) →ₗ[R] (Fin 4 → R) × (Fin 4 → R) :=
  (LinearMap.id.prod (φ • LinearMap.id)) ∘ₗ f ∘ₗ
      ((1 + φ) • LinearMap.fst R _ _ - LinearMap.snd R _ _) +
    (LinearMap.id.prod ((φ + 1) • LinearMap.id)) ∘ₗ g ∘ₗ
      (LinearMap.snd R _ _ - φ • LinearMap.fst R _ _)

theorem twist_apply (φ : R) (f g : (Fin 4 → R) →ₗ[R] (Fin 4 → R))
    (v : (Fin 4 → R) × (Fin 4 → R)) :
    twist φ f g v = (f ((1 + φ) • v.1 - v.2) + g (v.2 - φ • v.1),
      φ • f ((1 + φ) • v.1 - v.2) + (φ + 1) • g (v.2 - φ • v.1)) := rfl

theorem twist_self (φ : R) (f : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) :
    twist φ f f = f.prodMap f := by
  refine LinearMap.ext fun v => ?_
  rw [twist_apply, LinearMap.prodMap_apply, ← map_add, ← map_smul, ← map_smul, ← map_add]
  refine Prod.ext (congrArg f ?_) (congrArg f ?_)
  · module
  · module

theorem twist_sub (φ : R) (f g f' g' : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) :
    twist φ f g - twist φ f' g' = twist φ (f - f') (g - g') := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sub_apply, twist_apply, twist_apply, twist_apply]
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.sub_apply, Prod.fst_sub]
    module
  · simp only [LinearMap.sub_apply, Prod.snd_sub]
    module

variable {x z : Fin 4 → R} {e c₁ c₂ g₁ g₂ : R}

theorem Hyperbolic.exists (h : Hyperbolic y₁ y₂ z₁ z₂) (v : Fin 4 → R) :
    ∃ α₁ α₂ γ₁ γ₂ : R, v = α₁ • y₁ + α₂ • y₂ + γ₁ • z₁ + γ₂ • z₂ :=
  ⟨_, _, _, _, h.complete v⟩

/-- On a flag, the hyperplane projector of the point and the projector of
the line differ by a map of rank one. -/
theorem Hyperbolic.ptA_sub (h : Hyperbolic y₁ y₂ z₁ z₂) (hx : x = c₁ • y₁ + c₂ • y₂)
    (hz : z = g₁ • z₁ + g₂ • z₂) (he : (c₁ * g₁ + c₂ * g₂) * e = 1) (c : Fin 4 → R) :
    ∃ a : R, (ptA x z e - half y₁ y₂ z₁ z₂) c = a • (c₂ • z₁ - c₁ • z₂) := by
  obtain ⟨α₁, α₂, γ₁, γ₂, rfl⟩ := h.exists c
  subst hx hz
  refine ⟨e * (γ₁ * g₂ - γ₂ * g₁), ?_⟩
  rw [LinearMap.sub_apply, ptA_apply, half_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symp_self, h.yy, h.yy', h.zz, h.zz', h.d11, h.d12, h.d21, h.d22]
  linear_combination (norm := module) -(he • (γ₁ • z₁ + γ₂ • z₂))

/-- On a flag, the rank-one projector of the point and the projector of
the line differ by a map of rank one. -/
theorem Hyperbolic.ptB_sub (h : Hyperbolic y₁ y₂ z₁ z₂) (hx : x = c₁ • y₁ + c₂ • y₂)
    (hz : z = g₁ • z₁ + g₂ • z₂) (he : (c₁ * g₁ + c₂ * g₂) * e = 1) (c : Fin 4 → R) :
    ∃ a : R, (ptB x z e - half y₁ y₂ z₁ z₂) c = a • (g₂ • y₁ - g₁ • y₂) := by
  obtain ⟨α₁, α₂, γ₁, γ₂, rfl⟩ := h.exists c
  subst hx hz
  refine ⟨e * (c₁ * α₂ - c₂ * α₁), ?_⟩
  rw [LinearMap.sub_apply, ptB_apply, half_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symp_self, h.zz, h.zz', h.d11, h.d12, h.d21, h.d22]
  linear_combination (norm := module) he • (α₁ • y₁ + α₂ • y₂)

/-- Two hyperbolic frames whose first pairs are jointly independent, and
whose second pairs are jointly independent, have projectors with
injective difference. -/
theorem half_sub_injective {y₁' y₂' z₁' z₂' : Fin 4 → R} (h : Hyperbolic y₁ y₂ z₁ z₂)
    (h' : Hyperbolic y₁' y₂' z₁' z₂')
    (iy : ∀ a b a' b' : R, a • y₁ + b • y₂ = a' • y₁' + b' • y₂' → a = 0 ∧ b = 0)
    (iy' : ∀ a b a' b' : R, a • y₁ + b • y₂ = a' • y₁' + b' • y₂' → a' = 0 ∧ b' = 0)
    (iz : ∀ a b a' b' : R, a • z₁ + b • z₂ = a' • z₁' + b' • z₂' → a = 0 ∧ b = 0) :
    Function.Injective (half y₁ y₂ z₁ z₂ - half y₁' y₂' z₁' z₂') := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [LinearMap.sub_apply, sub_eq_zero, half_apply, half_apply] at hv
  obtain ⟨a₁, a₂⟩ := iy _ _ _ _ hv
  obtain ⟨a₃, a₄⟩ := iy' _ _ _ _ hv
  have e₁ := h.complete v
  have e₂ := h'.complete v
  rw [a₁, a₂, zero_smul, zero_smul, zero_add, zero_add] at e₁
  rw [a₃, a₄, zero_smul, zero_smul, zero_add, zero_add] at e₂
  obtain ⟨b₁, b₂⟩ := iz _ _ _ _ (e₁.symm.trans e₂)
  rw [e₁, b₁, b₂, zero_smul, zero_smul, add_zero]

/-- The point labels of two points with invertible pairing, invertible
pairing of their complements and distinct colours have injective
difference. -/
theorem twist_sub_injective {x' z' : Fin 4 → R} {e' φ φ' : R} (he : symp x z * e = 1)
    (he' : symp x' z' * e' = 1) (hx : IsUnit (symp x x')) (hz : IsUnit (symp z z'))
    (hφ : IsUnit (φ - φ')) :
    Function.Injective
      (twist φ (ptA x z e) (ptB x z e) - twist φ' (ptA x' z' e') (ptB x' z' e')) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  obtain ⟨v₁, v₂⟩ := v
  rw [LinearMap.sub_apply, sub_eq_zero, twist_apply, twist_apply, Prod.mk.injEq] at hv
  simp only [ptA_apply, ptB_apply] at hv
  obtain ⟨E1, E2⟩ := hv
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + φ) • v₁ - v₂ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = v₂ - φ • v₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (1 + φ') • v₁ - v₂ := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = v₂ - φ' • v₁ := ⟨_, rfl⟩
  rw [← hc, ← hc', ← hd, ← hd'] at E1 E2
  have hx' : IsUnit (symp x' x) := by
    rw [symp_swap]
    exact hx.neg
  have hz' : IsUnit (symp z' z) := by
    rw [symp_swap]
    exact hz.neg
  have ue : IsUnit e := IsUnit.of_mul_eq_one_right _ he
  have ue' : IsUnit e' := IsUnit.of_mul_eq_one_right _ he'
  -- the common value is orthogonal to both points
  have F1 : symp x (c - (e * symp x c) • z + (e * symp c' z) • x) = 0 := by
    simp only [map_add, map_sub, map_smul, smul_eq_mul, symp_self]
    linear_combination (-(symp x c)) * he
  have F2 : symp x' (c - (e * symp x c) • z + (e * symp c' z) • x) = 0 := by
    rw [E1]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, symp_self]
    linear_combination (-(symp x' d)) * he'
  have G : (φ - φ') • (c - (e * symp x c) • z + (e * symp c' z) • x) =
      (e' * symp d' z') • x' - (e * symp c' z) • x := by
    linear_combination (norm := module) E2 - φ' • E1
  have B' : e' * symp d' z' = 0 := by
    have k := congrArg (symp x) G
    simp only [map_smul, map_sub, smul_eq_mul, symp_self, F1, mul_zero, sub_zero] at k
    exact hx.mul_left_eq_zero.mp k.symm
  have B : e * symp c' z = 0 := by
    have k := congrArg (symp x') G
    simp only [map_smul, map_sub, smul_eq_mul, symp_self, F2, mul_zero, zero_sub] at k
    exact hx'.mul_left_eq_zero.mp (neg_eq_zero.mp k.symm)
  rw [B, B', zero_smul, zero_smul, sub_zero, hφ.smul_eq_zero, add_zero] at G
  rw [B, B', zero_smul, zero_smul, add_zero, add_zero, G] at E1
  have C : symp c' z = 0 := ue.mul_right_eq_zero.mp B
  have D : symp d' z' = 0 := ue'.mul_right_eq_zero.mp B'
  have s₁ : symp v₁ z = 0 := by
    have k : v₁ = (e * symp x c) • z + c' := by
      linear_combination (norm := module) -hc - hc' + G
    rw [k, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, symp_self, C, smul_zero,
      add_zero]
  have s₂ : symp v₁ z' = 0 := by
    have k : v₁ = (e' * symp x' d) • z' + d' := by
      linear_combination (norm := module) -hd - hd' - E1
    rw [k, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, symp_self, D, smul_zero,
      add_zero]
  have H : (φ' - φ) • v₁ = (e' * symp x' d) • z' - (e * symp x c) • z := by
    linear_combination (norm := module) hc - hd - E1 - G
  have A' : e' * symp x' d = 0 := by
    have k := congrArg (fun w => symp w z) H
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      symp_self, s₁, mul_zero, sub_zero] at k
    exact hz'.mul_left_eq_zero.mp k.symm
  have A : e * symp x c = 0 := by
    have k := congrArg (fun w => symp w z') H
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      symp_self, s₂, mul_zero, zero_sub] at k
    exact hz.mul_left_eq_zero.mp (neg_eq_zero.mp k.symm)
  rw [A, A', zero_smul, zero_smul, sub_zero] at H
  have w₁ : v₁ = 0 := by
    have k : (φ - φ') • v₁ = 0 := by
      linear_combination (norm := module) -H
    exact hφ.smul_eq_zero.mp k
  rw [A, zero_smul, sub_zero] at G
  have w₂ : v₂ = 0 := by
    linear_combination (norm := module) (1 + φ) • w₁ + hc - G
  rw [w₁, w₂]
  rfl

/-- The map `x ↦ x + a ω(u', x) u + b ω(u, x) u'`. -/
def shear (u u' : Fin 4 → R) (a b : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.id + (a • symp u').smulRight u + (b • symp u).smulRight u'

theorem shear_apply (u u' : Fin 4 → R) (a b : R) (x : Fin 4 → R) :
    shear u u' a b x = x + (a * symp u' x) • u + (b * symp u x) • u' := rfl

theorem symp_shear (u u' : Fin 4 → R) (a b : R) (x y : Fin 4 → R) :
    symp x (shear u u' a b y) =
      symp x y - a * symp u x * symp u' y - b * symp u' x * symp u y := by
  rw [shear_apply]
  simp only [map_add, map_smul, smul_eq_mul, symp_swap u x, symp_swap u' x]
  ring

variable {u u' : Fin 4 → R} {a b : R}

/-- The shear preserves the symplectic form when `b - a = a b ω(u, u')`. -/
theorem shear_symp (rel : b - a = a * b * symp u u') (x y : Fin 4 → R) :
    symp (shear u u' a b x) (shear u u' a b y) = symp x y := by
  rw [symp_shear, shear_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symp_self, symp_swap u u']
  linear_combination (symp u x * symp u' y - symp u' x * symp u y) * rel

theorem shear_injective (rel : b - a = a * b * symp u u') :
    Function.Injective (shear u u' a b) :=
  (injective_iff_map_eq_zero _).mpr fun x h =>
    symp_nondeg fun y => by rw [← shear_symp rel x y, h, map_zero, LinearMap.zero_apply]

theorem shear_self (u u' : Fin 4 → R) (a b : R) (x : Fin 4 → R) :
    symp x (shear u u' a b x) = -(a + b) * (symp u x * symp u' x) := by
  rw [symp_shear, symp_self]
  ring

/-- The Gram determinant of a pair against its image under `h`. -/
def gram (h : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (y₁ y₂ : Fin 4 → R) : R :=
  symp y₁ (h y₁) * symp y₂ (h y₂) - symp y₁ (h y₂) * symp y₂ (h y₁)

/-- The Gram determinant of an isotropic pair against its shear. -/
theorem shear_gram (u u' : Fin 4 → R) (a b : R) {y₁ y₂ : Fin 4 → R} (hy : symp y₁ y₂ = 0) :
    gram (shear u u' a b) y₁ y₂ =
      -(a * b) * (symp u y₁ * symp u' y₂ - symp u y₂ * symp u' y₁) ^ 2 := by
  simp only [gram, symp_shear, symp_self, symp_swap y₁ y₂, hy]
  ring

/-- The first vector dual to the isotropic pair `y₁, y₂` inside the image
of their span under `h`; `e` inverts the Gram determinant. -/
def dual₁ (h : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (y₁ y₂ : Fin 4 → R) (e : R) : Fin 4 → R :=
  h (e • (symp y₂ (h y₂) • y₁ - symp y₂ (h y₁) • y₂))

/-- The second vector dual to the isotropic pair `y₁, y₂`. -/
def dual₂ (h : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (y₁ y₂ : Fin 4 → R) (e : R) : Fin 4 → R :=
  h (e • (symp y₁ (h y₁) • y₂ - symp y₁ (h y₂) • y₁))

variable {h : (Fin 4 → R) →ₗ[R] (Fin 4 → R)}

/-- An isotropic pair and its dual pair inside the image under a
symplectic map form a hyperbolic frame. -/
theorem hyperbolic_dual (hs : ∀ x y, symp (h x) (h y) = symp x y) (hy : symp y₁ y₂ = 0)
    (he : gram h y₁ y₂ * e = 1) :
    Hyperbolic y₁ y₂ (dual₁ h y₁ y₂ e) (dual₂ h y₁ y₂ e) where
  yy := hy
  zz := by
    have hy' : symp y₂ y₁ = 0 := by rw [symp_swap, hy, neg_zero]
    rw [dual₁, dual₂, hs]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      symp_self, hy, hy']
    ring
  d11 := by
    rw [gram] at he
    rw [dual₁]
    simp only [map_smul, map_sub, smul_eq_mul]
    linear_combination he
  d12 := by
    rw [dual₂]
    simp only [map_smul, map_sub, smul_eq_mul]
    ring
  d21 := by
    rw [dual₁]
    simp only [map_smul, map_sub, smul_eq_mul]
    ring
  d22 := by
    rw [gram] at he
    rw [dual₂]
    simp only [map_smul, map_sub, smul_eq_mul]
    linear_combination he

theorem dual_comb₁
    (he : gram h y₁ y₂ * e = 1) :
    h y₁ = symp y₁ (h y₁) • dual₁ h y₁ y₂ e + symp y₂ (h y₁) • dual₂ h y₁ y₂ e := by
  rw [gram] at he
  rw [dual₁, dual₂, ← map_smul, ← map_smul, ← map_add]
  congr 1
  linear_combination (norm := module) -(he • y₁)

theorem dual_comb₂
    (he : gram h y₁ y₂ * e = 1) :
    h y₂ = symp y₁ (h y₂) • dual₁ h y₁ y₂ e + symp y₂ (h y₂) • dual₂ h y₁ y₂ e := by
  rw [gram] at he
  rw [dual₁, dual₂, ← map_smul, ← map_smul, ← map_add]
  congr 1
  linear_combination (norm := module) -(he • y₂)

/-- Joint independence of two pairs passes to their dual pairs. -/
theorem dual_indep {y₁' y₂' : Fin 4 → R} {e' : R} (hinj : Function.Injective h)
    (he : gram h y₁ y₂ * e = 1)
    (iy : ∀ a b a' b' : R, a • y₁ + b • y₂ = a' • y₁' + b' • y₂' → a = 0 ∧ b = 0)
    (a b a' b' : R)
    (hh : a • dual₁ h y₁ y₂ e + b • dual₂ h y₁ y₂ e =
      a' • dual₁ h y₁' y₂' e' + b' • dual₂ h y₁' y₂' e') : a = 0 ∧ b = 0 := by
  rw [gram] at he
  simp only [dual₁, dual₂, ← map_smul, ← map_add] at hh
  have k := hinj hh
  obtain ⟨p₁, p₂⟩ := iy (e * (a * symp y₂ (h y₂) - b * symp y₁ (h y₂)))
    (e * (b * symp y₁ (h y₁) - a * symp y₂ (h y₁)))
    (e' * (a' * symp y₂' (h y₂') - b' * symp y₁' (h y₂')))
    (e' * (b' * symp y₁' (h y₁') - a' * symp y₂' (h y₁'))) (by
      linear_combination (norm := module) k)
  constructor
  · linear_combination (-a) * he + symp y₁ (h y₁) * p₁ + symp y₁ (h y₂) * p₂
  · linear_combination (-b) * he + symp y₂ (h y₁) * p₁ + symp y₂ (h y₂) * p₂

end Symplectic

section Labels
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Module.Finite K R]
  {P L : Type} {inc : P → L → Prop}

/-- Gluing two maps of rank one gives a map of rank at most two over `R`,
hence of rank at most `2 dim R` over `K`. -/
theorem twist_rank (φ : R) {f g : (Fin 4 → R) →ₗ[R] (Fin 4 → R)} {n m : Fin 4 → R}
    (hf : ∀ c, ∃ a : R, f c = a • n) (hg : ∀ c, ∃ a : R, g c = a • m) :
    finrank K (range ((twist φ f g).restrictScalars K)) ≤ 2 * finrank K R := by
  let G : R × R →ₗ[R] (Fin 4 → R) × (Fin 4 → R) :=
    (LinearMap.fst R R R).smulRight (n, φ • n) + (LinearMap.snd R R R).smulRight (m, (φ + 1) • m)
  have le : range ((twist φ f g).restrictScalars K) ≤ range (G.restrictScalars K) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, ha⟩ := hf ((1 + φ) • v.1 - v.2)
    obtain ⟨b, hb⟩ := hg (v.2 - φ • v.1)
    refine ⟨(a, b), ?_⟩
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, twist_apply, ha, hb]
    refine Prod.ext ?_ ?_
    · simp [G]
    · simp [G, smul_smul, mul_comm]
  refine (Submodule.finrank_mono le).trans ((G.restrictScalars K).finrank_range_le.trans_eq ?_)
  rw [Module.finrank_prod, two_mul]

/-- **Hyperbolic labels.** Give every point a vector `x`, a complement `z`
with `e ω(x, z) = 1` and a colour `φ`, and every line a hyperbolic frame.
If on flags the point lies in the first pair of the frame and its
complement in the second, while antipodal points have invertible pairings
and distinct colours and antipodal lines have jointly independent frames,
then the glued projectors form a certificate with `r = 2 dim R`. -/
def hypCert [Nontrivial R] (x z : P → Fin 4 → R) (e φ : P → R) (y₁ y₂ w₁ w₂ : L → Fin 4 → R)
    (hyp : ∀ l, Hyperbolic (y₁ l) (y₂ l) (w₁ l) (w₂ l))
    (he : ∀ p, symp (x p) (z p) * e p = 1)
    (flag : ∀ p l, inc p l → ∃ c₁ c₂ g₁ g₂ : R,
      x p = c₁ • y₁ l + c₂ • y₂ l ∧ z p = g₁ • w₁ l + g₂ • w₂ l)
    (pts : ∀ p p', (¬∃ l, inc p l ∧ inc p' l) →
      IsUnit (symp (x p) (x p')) ∧ IsUnit (symp (z p) (z p')) ∧ IsUnit (φ p - φ p'))
    (lns : ∀ l l', (¬∃ p, inc p l ∧ inc p l') →
      (∀ a b a' b' : R, a • y₁ l + b • y₂ l = a' • y₁ l' + b' • y₂ l' → a = 0 ∧ b = 0) ∧
      (∀ a b a' b' : R, a • w₁ l + b • w₂ l = a' • w₁ l' + b' • w₂ l' → a = 0 ∧ b = 0)) :
    QuadCert K inc ((Fin 4 → R) × (Fin 4 → R)) where
  Θ := Sum.elim
    (fun p => (twist (φ p) (ptA (x p) (z p) (e p)) (ptB (x p) (z p) (e p))).restrictScalars K)
    (fun l => ((half (y₁ l) (y₂ l) (w₁ l) (w₂ l)).prodMap
      (half (y₁ l) (y₂ l) (w₁ l) (w₂ l))).restrictScalars K)
  r := 2 * finrank K R
  pos := Nat.mul_pos two_pos ((finrank_pos_iff_of_free (R := K) (M := R)).mpr inferInstance)
  dim := by
    rw [Module.finrank_prod, finrank_pi_fintype]
    simp
    ring
  flag p l hpl := by
    obtain ⟨c₁, c₂, g₁, g₂, hx, hz⟩ := flag p l hpl
    have hD : (c₁ * g₁ + c₂ * g₂) * e p = 1 := by
      rw [← he p, hx, hz]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        (hyp l).d11, (hyp l).d12, (hyp l).d21, (hyp l).d22]
      ring
    have key := twist_rank (K := K) (φ p) ((hyp l).ptA_sub hx hz hD) ((hyp l).ptB_sub hx hz hD)
    rw [← twist_sub, twist_self] at key
    exact key
  pts p p' hpp := by
    obtain ⟨h₁, h₂, h₃⟩ := pts p p' hpp
    exact twist_sub_injective (he p) (he p') h₁ h₂ h₃
  lns l l' hll := by
    obtain ⟨iy, iz⟩ := lns l l' hll
    obtain ⟨iy', -⟩ := lns l' l fun ⟨p, a, b⟩ => hll ⟨p, b, a⟩
    have inj := half_sub_injective (hyp l) (hyp l') iy
      (fun a b a' b' k => iy' a' b' a b k.symm) iz
    intro v w hvw
    exact Prod.ext (inj (congrArg Prod.fst hvw)) (inj (congrArg Prod.snd hvw))

end Labels

section Geometry
open Projectivization
open scoped LinearAlgebra.Projectivization
variable {F : Type} [Field F]

/-- The points of the symplectic quadrangle `W(F)`: all points of the
projective space `PG(3, F)`. -/
abbrev WPoint (F : Type) [Field F] : Type := ℙ F (Fin 4 → F)

/-- The lines of the symplectic quadrangle `W(F)`: the totally isotropic
lines of `PG(3, F)`, as two-dimensional subspaces of `F⁴`. -/
@[ext]
structure TILine (F : Type) [Field F] where
  carrier : Submodule F (Fin 4 → F)
  exists_basis : ∃ y₁ y₂ : Fin 4 → F,
    LinearIndependent F ![y₁, y₂] ∧ symp y₁ y₂ = 0 ∧ carrier = Submodule.span F {y₁, y₂}

instance [Finite F] : Finite (TILine F) :=
  Finite.of_injective (fun l => (l.carrier : Set (Fin 4 → F))) fun _ _ h =>
    TILine.ext (SetLike.coe_injective h)

/-- The first vector of a chosen basis of a line. -/
def TILine.b₁ (l : TILine F) : Fin 4 → F := l.exists_basis.choose

/-- The second vector of a chosen basis of a line. -/
def TILine.b₂ (l : TILine F) : Fin 4 → F := l.exists_basis.choose_spec.choose

theorem TILine.indep (l : TILine F) : LinearIndependent F ![l.b₁, l.b₂] :=
  l.exists_basis.choose_spec.choose_spec.1

theorem TILine.iso (l : TILine F) : symp l.b₁ l.b₂ = 0 :=
  l.exists_basis.choose_spec.choose_spec.2.1

theorem TILine.carrier_eq (l : TILine F) : l.carrier = Submodule.span F {l.b₁, l.b₂} :=
  l.exists_basis.choose_spec.choose_spec.2.2

theorem TILine.mem_iff (l : TILine F) (x : Fin 4 → F) :
    x ∈ l.carrier ↔ ∃ a b : F, a • l.b₁ + b • l.b₂ = x := by
  rw [l.carrier_eq, Submodule.mem_span_pair]

theorem TILine.symp_eq_zero (l : TILine F) {x y : Fin 4 → F} (hx : x ∈ l.carrier)
    (hy : y ∈ l.carrier) : symp x y = 0 := by
  obtain ⟨a, b, rfl⟩ := (l.mem_iff x).mp hx
  obtain ⟨c, d, rfl⟩ := (l.mem_iff y).mp hy
  have h' : symp l.b₂ l.b₁ = 0 := by rw [symp_swap, l.iso, neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symp_self, l.iso, h']
  ring

theorem TILine.finrank_eq (l : TILine F) : finrank F l.carrier = 2 := by
  rw [l.carrier_eq, ← Matrix.range_cons_cons_empty l.b₁ l.b₂ ![], finrank_span_eq_card l.indep]
  simp

/-- The line spanned by two independent orthogonal vectors. -/
def tiLine (x y : Fin 4 → F) (li : LinearIndependent F ![x, y]) (h : symp x y = 0) : TILine F :=
  ⟨Submodule.span F {x, y}, x, y, li, h, rfl⟩

/-- Incidence in `W(F)`: the point lies on the line. -/
def wInc (p : WPoint F) (l : TILine F) : Prop := p.rep ∈ l.carrier

theorem rep_indep {p p' : WPoint F} (h : p ≠ p') : LinearIndependent F ![p.rep, p'.rep] := by
  have k := (independent_iff (K := F)).mp ((independent_pair_iff_ne p p').mpr h)
  convert k using 1
  funext i
  fin_cases i <;> rfl

theorem rep_mk (y : Fin 4 → F) (hy : y ≠ 0) : ∃ a : F, a ≠ 0 ∧ (mk F y hy).rep = a • y := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep F y hy
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem eq_mk_of_rep {p : WPoint F} {y : Fin 4 → F} (hy : y ≠ 0) {k : F} (h : p.rep = k • y) :
    p = mk F y hy := by
  rw [← p.mk_rep]
  exact (mk_eq_mk_iff' F _ _ _ hy).mpr ⟨k, h.symm⟩

theorem wInc_mk {y : Fin 4 → F} (hy : y ≠ 0) {l : TILine F} (h : y ∈ l.carrier) :
    wInc (mk F y hy) l := by
  obtain ⟨a, -, hr⟩ := rep_mk y hy
  rw [wInc, hr]
  exact l.carrier.smul_mem a h

theorem wInc_tiLine_left {p p' : WPoint F} (li : LinearIndependent F ![p.rep, p'.rep])
    (h : symp p.rep p'.rep = 0) : wInc p (tiLine p.rep p'.rep li h) :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem wInc_tiLine_right {p p' : WPoint F} (li : LinearIndependent F ![p.rep, p'.rep])
    (h : symp p.rep p'.rep = 0) : wInc p' (tiLine p.rep p'.rep li h) :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

theorem symp_nondegenerate : (symp : LinearMap.BilinForm F (Fin 4 → F)).Nondegenerate :=
  ⟨fun _ h => symp_nondeg h, fun y h => symp_nondeg fun x => by rw [symp_swap, h, neg_zero]⟩

/-- A totally isotropic line is its own orthogonal complement. -/
theorem TILine.mem_of_perp (l : TILine F) {x : Fin 4 → F} (h₁ : symp l.b₁ x = 0)
    (h₂ : symp l.b₂ x = 0) : x ∈ l.carrier := by
  have fr := LinearMap.BilinForm.finrank_orthogonal symp_nondegenerate l.carrier
  have le : l.carrier ≤ LinearMap.BilinForm.orthogonal symp l.carrier :=
    fun y hy n hn => l.symp_eq_zero hn hy
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (by rw [fr, l.finrank_eq, Module.finrank_fin_fun])
  rw [eq]
  intro n hn
  obtain ⟨a, b, rfl⟩ := (l.mem_iff n).mp hn
  change symp (a • l.b₁ + b • l.b₂) x = 0
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h₁, h₂, smul_zero, smul_zero, add_zero]

theorem map_rep_mem (W : Submodule F (Fin 4 → F)) (u : ℙ F W) :
    (Projectivization.map W.subtype W.injective_subtype u).rep ∈ W := by
  induction u using Projectivization.ind with
  | h v hv =>
    rw [map_mk]
    obtain ⟨a, -, ha⟩ := rep_mk (W.subtype v) (map_zero W.subtype ▸ W.injective_subtype.ne hv)
    rw [ha]
    exact W.smul_mem a v.2

/-- The points of `PG(3, F)` inside a subspace are the points of its own
projective space. -/
theorem card_points (W : Submodule F (Fin 4 → F)) :
    Nat.card {p : WPoint F // p.rep ∈ W} = Nat.card (ℙ F W) := by
  symm
  refine Nat.card_eq_of_bijective
    (fun u => ⟨Projectivization.map W.subtype W.injective_subtype u, map_rep_mem W u⟩) ⟨?_, ?_⟩
  · intro u u' h
    exact Projectivization.map_injective W.subtype W.injective_subtype (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    have ne : (⟨p.rep, hp⟩ : W) ≠ 0 := fun h => p.rep_ne_zero (congrArg Subtype.val h)
    exact ⟨mk F ⟨p.rep, hp⟩ ne, Subtype.ext p.mk_rep⟩

theorem wInc_on [Finite F] (l : TILine F) : Nat.card {p : WPoint F // wInc p l} = Nat.card F + 1 :=
  (card_points l.carrier).trans (card_of_finrank_two F l.carrier l.finrank_eq)

theorem wInc_eq_or_eq {p₁ p₂ : WPoint F} {l₁ l₂ : TILine F} (h₁ : wInc p₁ l₁) (h₂ : wInc p₂ l₁)
    (h₃ : wInc p₁ l₂) (h₄ : wInc p₂ l₂) : p₁ = p₂ ∨ l₁ = l₂ := by
  rw [or_iff_not_imp_left]
  intro hne
  have li := rep_indep hne
  have key (l : TILine F) (a : wInc p₁ l) (b : wInc p₂ l) :
      Submodule.span F {p₁.rep, p₂.rep} = l.carrier := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro x (rfl | rfl)
      exacts [a, b]
    · rw [l.finrank_eq, ← Matrix.range_cons_cons_empty p₁.rep p₂.rep ![],
        finrank_span_eq_card li]
      simp
  exact TILine.ext ((key l₁ h₁ h₂).symm.trans (key l₂ h₃ h₄))

/-- The foot of the perpendicular from a point off a line: the unique
point of the line orthogonal to it. -/
theorem TILine.foot (l : TILine F) {x : Fin 4 → F} (hx : x ∉ l.carrier) :
    ∃ y : Fin 4 → F, y ≠ 0 ∧ y ∈ l.carrier ∧ symp x y = 0 ∧
      ∀ w ∈ l.carrier, symp x w = 0 → ∃ k : F, w = k • y := by
  have hs : ¬(symp x l.b₁ = 0 ∧ symp x l.b₂ = 0) := fun ⟨h₁, h₂⟩ =>
    hx (l.mem_of_perp (by rw [symp_swap, h₁, neg_zero]) (by rw [symp_swap, h₂, neg_zero]))
  refine ⟨symp x l.b₂ • l.b₁ - symp x l.b₁ • l.b₂, ?_, ?_, ?_, ?_⟩
  · intro h0
    have k := LinearIndependent.pair_iff.mp l.indep (symp x l.b₂) (-symp x l.b₁)
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h0)
    exact hs ⟨neg_eq_zero.mp k.2, k.1⟩
  · exact (l.mem_iff _).mpr ⟨symp x l.b₂, -symp x l.b₁, by rw [neg_smul, sub_eq_add_neg]⟩
  · simp only [map_sub, map_smul, smul_eq_mul]
    ring
  · intro w hw hxw
    obtain ⟨α, β, rfl⟩ := (l.mem_iff w).mp hw
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hxw
    by_cases h₁ : symp x l.b₁ = 0
    · have h₂ : symp x l.b₂ ≠ 0 := fun h₂ => hs ⟨h₁, h₂⟩
      refine ⟨α / symp x l.b₂, ?_⟩
      rw [h₁, mul_zero, zero_add] at hxw
      have hβ : β = 0 := (mul_eq_zero.mp hxw).resolve_right h₂
      rw [hβ, h₁, zero_smul, add_zero, sub_zero, smul_smul, div_mul_cancel₀ _ h₂]
    · refine ⟨-β / symp x l.b₁, ?_⟩
      have e₁ : -β / symp x l.b₁ * symp x l.b₂ = α := by
        rw [div_mul_eq_mul_div, div_eq_iff h₁]
        linear_combination -hxw
      rw [smul_sub, smul_smul, smul_smul, e₁, div_mul_cancel₀ _ h₁, neg_smul, sub_neg_eq_add]

theorem wInc_proj {p : WPoint F} {l : TILine F} (hn : ¬wInc p l) :
    ∃ p' l', wInc p l' ∧ wInc p' l' ∧ wInc p' l := by
  obtain ⟨y, hy, hyl, hxy, -⟩ := l.foot hn
  have hp : wInc (mk F y hy) l := wInc_mk hy hyl
  have hne : p ≠ mk F y hy := fun e => hn (by rw [e]; exact hp)
  have hs : symp p.rep (mk F y hy).rep = 0 := by
    obtain ⟨a, -, hr⟩ := rep_mk y hy
    rw [hr, map_smul, hxy, smul_zero]
  have li := rep_indep hne
  exact ⟨mk F y hy, tiLine _ _ li hs, wInc_tiLine_left li hs, wInc_tiLine_right li hs, hp⟩

theorem wInc_uniq {p p₁ p₂ : WPoint F} {l l₁ l₂ : TILine F} (hn : ¬wInc p l) (a₁ : wInc p l₁)
    (b₁ : wInc p₁ l₁) (c₁ : wInc p₁ l) (a₂ : wInc p l₂) (b₂ : wInc p₂ l₂) (c₂ : wInc p₂ l) :
    p₁ = p₂ ∧ l₁ = l₂ := by
  obtain ⟨y, hy, -, -, hu⟩ := l.foot hn
  obtain ⟨k₁, e₁⟩ := hu _ c₁ (l₁.symp_eq_zero a₁ b₁)
  obtain ⟨k₂, e₂⟩ := hu _ c₂ (l₂.symp_eq_zero a₂ b₂)
  have e : p₁ = p₂ := (eq_mk_of_rep hy e₁).trans (eq_mk_of_rep hy e₂).symm
  subst e
  exact ⟨rfl, (wInc_eq_or_eq a₁ b₁ a₂ b₂).resolve_left fun e => hn (by rw [e]; exact c₁)⟩

theorem finrank_ker_symp {x : Fin 4 → F} (hx : x ≠ 0) :
    finrank F (LinearMap.ker (symp x)) = 3 := by
  have hr : LinearMap.range (symp x) = ⊤ := by
    obtain ⟨y, hy⟩ : ∃ y, symp x y ≠ 0 := by
      by_contra h
      exact hx (symp_nondeg fun y => by_contra fun hy => h ⟨y, hy⟩)
    refine LinearMap.range_eq_top.mpr fun c => ⟨(c / symp x y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  have k := LinearMap.finrank_range_add_finrank_ker (symp x)
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at k
  omega

theorem wInc_thru [Finite F] (p : WPoint F) :
    Nat.card {l : TILine F // wInc p l} = Nat.card F + 1 := by
  have hq : 0 < Nat.card F := Nat.card_pos
  have h₁ : Nat.card {p' : WPoint F // symp p.rep p'.rep = 0} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
    have e : Nat.card {p' : WPoint F // symp p.rep p'.rep = 0} =
        Nat.card {p' : WPoint F // p'.rep ∈ LinearMap.ker (symp p.rep)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)
    rw [e, card_points, card_of_finrank F _ (finrank_ker_symp p.rep_ne_zero)]
    simp [Finset.sum_range_succ]
    ring
  have h₂ := card_punctured (fun p' : WPoint F => symp p.rep p'.rep = 0) p (symp_self _)
  have h₃ : Nat.card (Σ l : {l : TILine F // wInc p l}, {p' : WPoint F // wInc p' l.1 ∧ p' ≠ p}) =
      Nat.card {p' : WPoint F // symp p.rep p'.rep = 0 ∧ p' ≠ p} := by
    refine Nat.card_eq_of_bijective
      (fun z => ⟨z.2.1, z.1.1.symp_eq_zero z.1.2 z.2.2.1, z.2.2.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨l, hl⟩, p', h, hne⟩ ⟨⟨m, hm⟩, p'', h', hne'⟩ e
      have e' : p' = p'' := congrArg Subtype.val e
      subst e'
      have e'' : l = m := (wInc_eq_or_eq hl h hm h').resolve_left (Ne.symm hne)
      subst e''
      rfl
    · rintro ⟨p', hs, hne⟩
      have li := rep_indep (Ne.symm hne)
      exact ⟨⟨⟨tiLine _ _ li hs, wInc_tiLine_left li hs⟩, p', wInc_tiLine_right li hs, hne⟩, rfl⟩
  have h₄ := card_sigma_const (β := fun l : {l : TILine F // wInc p l} =>
    {p' : WPoint F // wInc p' l.1 ∧ p' ≠ p}) (Nat.card F) fun l => by
      have e := card_punctured (fun p' : WPoint F => wInc p' l.1) p l.2
      rw [wInc_on] at e
      omega
  have key : Nat.card {l : TILine F // wInc p l} * Nat.card F = (Nat.card F + 1) * Nat.card F := by
    rw [← h₄, h₃, add_mul, one_mul, ← sq]
    have := h₂.trans h₁
    linarith
  exact Nat.eq_of_mul_eq_mul_right hq key

/-- **`W(F)` is a generalized quadrangle of order `(q, q)`.** -/
theorem wq_gq (F : Type) [Field F] [Finite F] :
    IsGQ (wInc (F := F)) (Nat.card F) (Nat.card F) where
  eq_or_eq := wInc_eq_or_eq
  proj := wInc_proj
  uniq := wInc_uniq
  on := wInc_on
  thru := wInc_thru

theorem symp_ne_zero_of_apart [Finite F] {p p' : WPoint F}
    (h : ¬∃ l, wInc p l ∧ wInc p' l) : symp p.rep p'.rep ≠ 0 := by
  intro hs
  by_cases e : p = p'
  · subst e
    obtain ⟨⟨l, hl⟩⟩ : Nonempty {l : TILine F // wInc p l} :=
      (Nat.card_pos_iff.mp (by rw [wInc_thru]; exact Nat.succ_pos _)).1
    exact h ⟨l, hl, hl⟩
  · have li := rep_indep e
    exact h ⟨tiLine _ _ li hs, wInc_tiLine_left li hs, wInc_tiLine_right li hs⟩

theorem indep_of_apart {l l' : TILine F} (h : ¬∃ p, wInc p l ∧ wInc p l') :
    LinearIndependent F ![l.b₁, l.b₂, l'.b₁, l'.b₂] := by
  have key (w : Fin 4 → F) (hw : w ∈ l.carrier) (hw' : w ∈ l'.carrier) : w = 0 := by
    by_contra hne
    exact h ⟨mk F w hne, wInc_mk hne hw, wInc_mk hne hw'⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have m₁ : g 0 • l.b₁ + g 1 • l.b₂ ∈ l.carrier := (l.mem_iff _).mpr ⟨_, _, rfl⟩
  have m₂ : g 0 • l.b₁ + g 1 • l.b₂ ∈ l'.carrier := by
    have e : g 0 • l.b₁ + g 1 • l.b₂ = (-g 2) • l'.b₁ + (-g 3) • l'.b₂ := by
      linear_combination (norm := module) hg
    rw [e]
    exact (l'.mem_iff _).mpr ⟨_, _, rfl⟩
  have z := key _ m₁ m₂
  have z' : g 2 • l'.b₁ + g 3 • l'.b₂ = 0 := by
    linear_combination (norm := module) hg - z
  obtain ⟨e₀, e₁⟩ := LinearIndependent.pair_iff.mp l.indep _ _ z
  obtain ⟨e₂, e₃⟩ := LinearIndependent.pair_iff.mp l'.indep _ _ z'
  intro i
  fin_cases i
  exacts [e₀, e₁, e₂, e₃]

end Geometry

section SymplecticLabels
open Projectivization
open scoped LinearAlgebra.Projectivization
variable {F K R : Type} [Field F] [Field K] [CommRing R]

theorem symp_map (ι : F →+* R) (x y : Fin 4 → F) : symp (ι ∘ x) (ι ∘ y) = ι (symp x y) := by
  simp [symp_apply]

/-- Four independent vectors over `F` stay independent over any ring that
receives `F`. -/
theorem indep_map (ι : F →+* R) {v₁ v₂ v₃ v₄ : Fin 4 → F}
    (li : LinearIndependent F ![v₁, v₂, v₃, v₄]) (a b a' b' : R)
    (h : a • (ι ∘ v₁) + b • (ι ∘ v₂) = a' • (ι ∘ v₃) + b' • (ι ∘ v₄)) : a = 0 ∧ b = 0 := by
  let A : Matrix (Fin 4) (Fin 4) F := Matrix.of ![v₁, v₂, v₃, v₄]
  have hA : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp li
  have hd : IsUnit (A.map ι).det := by
    have k := ((Matrix.isUnit_iff_isUnit_det A).mp hA).map ι
    rwa [RingHom.map_det] at k
  have inj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
  have key : Matrix.vecMul ![a, b, -a', -b'] (A.map ι) = Matrix.vecMul 0 (A.map ι) := by
    rw [Matrix.zero_vecMul]
    funext j
    have hj := congrFun h j
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hj
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, A]
    linear_combination hj
  have z := inj key
  exact ⟨by simpa using congrFun z 0, by simpa using congrFun z 1⟩

variable [Finite F] [Algebra K R] [Module.Finite K R] [Nontrivial R]

/-- **Shear labels for the symplectic quadrangle.** Over a ring `R` that
receives `F`, take a symplectic shear along two vectors `u, u'` whose
pairings with the points of `W(F)` are units and whose exterior product
is a unit on its lines. Then every point is moved off itself, every line
off itself, and the glued projectors form a certificate. -/
def shearCert (ι : F →+* R) (u u' : Fin 4 → R) (a b : R) (rel : b - a = a * b * symp u u')
    (ha : IsUnit a) (hb : IsUnit b) (hab : IsUnit (a + b))
    (hu : ∀ x : Fin 4 → F, x ≠ 0 → IsUnit (symp u (ι ∘ x)))
    (hu' : ∀ x : Fin 4 → F, x ≠ 0 → IsUnit (symp u' (ι ∘ x)))
    (hΔ : ∀ y₁ y₂ : Fin 4 → F, LinearIndependent F ![y₁, y₂] →
      IsUnit (symp u (ι ∘ y₁) * symp u' (ι ∘ y₂) - symp u (ι ∘ y₂) * symp u' (ι ∘ y₁))) :
    QuadCert K (wInc (F := F)) ((Fin 4 → R) × (Fin 4 → R)) :=
  have hy (l : TILine F) : symp (ι ∘ l.b₁) (ι ∘ l.b₂) = 0 := by
    rw [symp_map, l.iso, map_zero]
  have hg (l : TILine F) : gram (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂) *
      Ring.inverse (gram (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂)) = 1 := by
    refine Ring.mul_inverse_cancel _ ?_
    rw [shear_gram u u' a b (hy l)]
    exact (ha.mul hb).neg.mul ((hΔ _ _ l.indep).pow 2)
  have he (p : WPoint F) : symp (ι ∘ p.rep) (shear u u' a b (ι ∘ p.rep)) *
      Ring.inverse (symp (ι ∘ p.rep) (shear u u' a b (ι ∘ p.rep))) = 1 := by
    refine Ring.mul_inverse_cancel _ ?_
    rw [shear_self]
    exact hab.neg.mul ((hu _ p.rep_ne_zero).mul (hu' _ p.rep_ne_zero))
  hypCert (fun p => ι ∘ p.rep) (fun p => shear u u' a b (ι ∘ p.rep))
    (fun p => Ring.inverse (symp (ι ∘ p.rep) (shear u u' a b (ι ∘ p.rep))))
    (fun p => symp u (ι ∘ p.rep)) (fun l => ι ∘ l.b₁) (fun l => ι ∘ l.b₂)
    (fun l => dual₁ (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂)
      (Ring.inverse (gram (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂))))
    (fun l => dual₂ (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂)
      (Ring.inverse (gram (shear u u' a b) (ι ∘ l.b₁) (ι ∘ l.b₂))))
    (fun l => hyperbolic_dual (shear_symp rel) (hy l) (hg l)) he
    (fun p l hpl => by
      obtain ⟨c₁, c₂, hc⟩ := (l.mem_iff _).mp hpl
      have hx : ι ∘ p.rep = ι c₁ • (ι ∘ l.b₁) + ι c₂ • (ι ∘ l.b₂) := by
        rw [← hc]
        funext i
        simp
      have e₁ := dual_comb₁ (hg l)
      have e₂ := dual_comb₂ (hg l)
      refine ⟨ι c₁, ι c₂,
        ι c₁ * symp (ι ∘ l.b₁) (shear u u' a b (ι ∘ l.b₁)) +
          ι c₂ * symp (ι ∘ l.b₁) (shear u u' a b (ι ∘ l.b₂)),
        ι c₁ * symp (ι ∘ l.b₂) (shear u u' a b (ι ∘ l.b₁)) +
          ι c₂ * symp (ι ∘ l.b₂) (shear u u' a b (ι ∘ l.b₂)), hx, ?_⟩
      rw [hx, map_add, map_smul, map_smul]
      linear_combination (norm := module) ι c₁ • e₁ + ι c₂ • e₂)
    (fun p p' hpp => by
      have hs := symp_ne_zero_of_apart hpp
      have h₁ : IsUnit (symp (ι ∘ p.rep) (ι ∘ p'.rep)) := by
        rw [symp_map]
        exact (isUnit_iff_ne_zero.mpr hs).map ι
      refine ⟨h₁, by rwa [shear_symp rel], ?_⟩
      have e : symp u (ι ∘ p.rep) - symp u (ι ∘ p'.rep) = symp u (ι ∘ (p.rep - p'.rep)) := by
        rw [← map_sub]
        congr 1
        funext i
        simp
      rw [e]
      refine hu _ fun h0 => hs ?_
      rw [sub_eq_zero.mp h0, symp_self])
    (fun l l' hll => by
      have li := indep_of_apart hll
      exact ⟨indep_map ι li, dual_indep (shear_injective rel) (hg l) (indep_map ι li)⟩)

end SymplecticLabels

section PowerLabels
variable {F K R : Type} [Field F] [Field K] [CommRing R]

theorem sum_nine {M : Type} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- Two independent vectors have a nonzero Plücker coordinate. -/
theorem pluecker {y₁ y₂ : Fin 4 → F} (li : LinearIndependent F ![y₁, y₂])
    (h01 : y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0 = 0) (h02 : y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0 = 0)
    (h03 : y₁ 0 * y₂ 3 - y₁ 3 * y₂ 0 = 0) (h12 : y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1 = 0)
    (h13 : y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1 = 0) (h23 : y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2 = 0) : False := by
  have all (i j : Fin 4) : y₁ i * y₂ j - y₁ j * y₂ i = 0 := by
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | linear_combination h01
        | linear_combination h02
        | linear_combination h03
        | linear_combination h12
        | linear_combination h13
        | linear_combination h23
        | linear_combination -h01
        | linear_combination -h02
        | linear_combination -h03
        | linear_combination -h12
        | linear_combination -h13
        | linear_combination -h23
  have z : y₁ = 0 := by
    funext i
    exact (LinearIndependent.pair_iff.mp li (-y₂ i) (y₁ i) (by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination all i j)).2
  exact li.ne_zero 0 z

variable [Finite F] [Algebra K R] [Module.Finite K R] [Nontrivial R]

/-- **Power labels.** A ring that receives `F` together with an element
`θ` whose `F`-combinations of `1, θ, …, θ⁸` are units supplies shear
labels for `W(F)`: the vectors `u = (θ², θ³, -1, -θ)` and
`u' = (θ⁴, θ⁶, -1, -θ²)` pair with a point `x` to `∑ xᵢ θⁱ` and
`∑ xᵢ θ²ⁱ`, and their exterior product pairs with a line to a
combination of `θ, …, θ⁸` in its Plücker coordinates. -/
theorem power_cert (ι : F →+* R) (θ : R)
    (hθ : ∀ c : Fin 9 → F, c ≠ 0 → IsUnit (∑ k, ι (c k) * θ ^ (k : ℕ))) :
    ∃ c : QuadCert K (wInc (F := F)) ((Fin 4 → R) × (Fin 4 → R)), c.r = 2 * finrank K R := by
  have key (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : F) (hc : ![c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈] ≠ 0) :
      IsUnit (ι c₀ + ι c₁ * θ + ι c₂ * θ ^ 2 + ι c₃ * θ ^ 3 + ι c₄ * θ ^ 4 + ι c₅ * θ ^ 5 +
        ι c₆ * θ ^ 6 + ι c₇ * θ ^ 7 + ι c₈ * θ ^ 8) := by
    have h := hθ _ hc
    rw [sum_nine] at h
    simpa using h
  have uθ : IsUnit θ := by
    convert key 0 1 0 0 0 0 0 0 0 (fun h => one_ne_zero (congrFun h 1)) using 1
    simp only [map_zero, map_one]
    ring
  have u₁ : IsUnit (1 - θ) := by
    convert key 1 (-1) 0 0 0 0 0 0 0 (fun h => one_ne_zero (congrFun h 0)) using 1
    simp only [map_zero, map_one, map_neg]
    ring
  have u₂ : IsUnit (1 + θ) := by
    convert key 1 1 0 0 0 0 0 0 0 (fun h => one_ne_zero (congrFun h 0)) using 1
    simp only [map_zero, map_one]
    ring
  have uν : IsUnit (θ ^ 7 - θ ^ 5 + θ ^ 4 - θ ^ 2) := by
    convert key 0 0 (-1) 0 1 (-1) 0 1 0 (fun h => one_ne_zero (congrFun h 4)) using 1
    simp only [map_zero, map_one, map_neg]
    ring
  obtain ⟨n, hν⟩ : ∃ n, (θ ^ 7 - θ ^ 5 + θ ^ 4 - θ ^ 2) * n = 1 :=
    ⟨_, Ring.mul_inverse_cancel _ uν⟩
  obtain ⟨t, ht⟩ : ∃ t, θ * t = 1 := ⟨_, Ring.mul_inverse_cancel _ uθ⟩
  have un : IsUnit n := IsUnit.of_mul_eq_one_right _ hν
  have ut : IsUnit t := IsUnit.of_mul_eq_one_right _ ht
  have hs : symp ![θ ^ 2, θ ^ 3, -1, -θ] ![θ ^ 4, θ ^ 6, -1, -θ ^ 2] =
      θ ^ 7 - θ ^ 5 + θ ^ 4 - θ ^ 2 := by
    simp [symp_apply]
    ring
  have rel : (1 - θ) * t * n - (1 - θ) * n = (1 - θ) * n * ((1 - θ) * t * n) *
      symp ![θ ^ 2, θ ^ 3, -1, -θ] ![θ ^ 4, θ ^ 6, -1, -θ ^ 2] := by
    rw [hs]
    linear_combination (1 - θ) * n * ht - (1 - θ) ^ 2 * n * t * hν
  have hab : IsUnit ((1 - θ) * n + (1 - θ) * t * n) := by
    have e : (1 - θ) * n + (1 - θ) * t * n = (1 - θ) * n * t * (1 + θ) := by
      linear_combination -(1 - θ) * n * ht
    rw [e]
    exact ((u₁.mul un).mul ut).mul u₂
  refine ⟨shearCert ι ![θ ^ 2, θ ^ 3, -1, -θ] ![θ ^ 4, θ ^ 6, -1, -θ ^ 2] ((1 - θ) * n)
    ((1 - θ) * t * n) rel (u₁.mul un) ((u₁.mul ut).mul un) hab ?_ ?_ ?_, rfl⟩
  · intro x hx
    convert key (x 0) (x 1) (x 2) (x 3) 0 0 0 0 0 (fun h => hx (funext fun i => by
      fin_cases i
      exacts [congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3])) using 1
    simp [symp_apply]
    ring
  · intro x hx
    convert key (x 0) 0 (x 1) 0 (x 2) 0 (x 3) 0 0 (fun h => hx (funext fun i => by
      fin_cases i
      exacts [congrFun h 0, congrFun h 2, congrFun h 4, congrFun h 6])) using 1
    simp [symp_apply]
    ring
  · intro y₁ y₂ li
    convert key 0 (-(y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0))
      ((y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0) - (y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0))
      (-(y₁ 0 * y₂ 3 - y₁ 3 * y₂ 0))
      ((y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0) - (y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1))
      ((y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1) - (y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1))
      (y₁ 0 * y₂ 3 - y₁ 3 * y₂ 0)
      ((y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1) - (y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2))
      (y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2) (fun h => ?_) using 1
    · simp [symp_apply]
      ring
    · have h01 : y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0 = 0 := neg_eq_zero.mp (congrFun h 1)
      have h03 : y₁ 0 * y₂ 3 - y₁ 3 * y₂ 0 = 0 := congrFun h 6
      have h23 : y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2 = 0 := congrFun h 8
      have h02 : y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0 = 0 := by
        have k : y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0 - (y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0) = 0 := congrFun h 2
        linear_combination h01 - k
      have h12 : y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1 = 0 := by
        have k : y₁ 0 * y₂ 2 - y₁ 2 * y₂ 0 - (y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1) = 0 := congrFun h 4
        linear_combination h02 - k
      have h13 : y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1 = 0 := by
        have k : y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1 - (y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1) = 0 := congrFun h 5
        linear_combination h12 - k
      exact pluecker li h01 h02 h03 h12 h13 h23

end PowerLabels

section SymplecticCapacity
open Projectivization
open scoped TensorProduct LinearAlgebra.Projectivization
variable {F K : Type} [Field F] [Finite F] [Field K]

omit [Finite F] in
/-- If the minimal polynomial of `θ` has degree nine, no nonzero
combination of `1, θ, …, θ⁸` vanishes. -/
theorem power_independent {E : Type} [Field E] [Algebra F E] (θ : E)
    (hd : (minpoly F θ).natDegree = 9) (c : Fin 9 → F) (hc : c ≠ 0) :
    ∑ k, algebraMap F E (c k) * θ ^ (k : ℕ) ≠ 0 := by
  have li := linearIndependent_pow (K := F) θ
  rw [hd] at li
  intro h0
  refine hc (funext fun i => Fintype.linearIndependent_iff.mp li c ?_ i)
  simpa [Algebra.smul_def] using h0

attribute [local instance] primeChar

/-- An extension of degree nine of the finite field `F`. -/
abbrev Nonic (F : Type) [Field F] [Finite F] : Type := FiniteField.Extension F (ringChar F) 9

/-- **Every symplectic quadrangle, every coefficient field of its
characteristic.** For a finite field `F` and any field `K` of the same
characteristic there is a certificate for `W(F)` over `K`: the labels
live on two copies of `(K ⊗ F')⁴`, with `F'` of degree nine over `F` and
the tensor product taken over the prime field. -/
theorem wq_cert (F K : Type) [Field F] [Finite F] [Field K] [CharP K (ringChar F)] :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U) (_ : Module.Finite K U),
      Nonempty (QuadCert K (wInc (F := F)) U) := by
  classical
  let : Algebra (ZMod (ringChar F)) K := ZMod.algebra K (ringChar F)
  have hd : (minpoly F (Field.exists_primitive_element F (Nonic F)).choose).natDegree = 9 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _),
      (Field.exists_primitive_element F (Nonic F)).choose_spec,
      IntermediateField.finrank_top', FiniteField.finrank_extension]
  have : Nontrivial (K ⊗[ZMod (ringChar F)] Nonic F) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos
  let inc : Nonic F →ₐ[ZMod (ringChar F)] K ⊗[ZMod (ringChar F)] Nonic F :=
    Algebra.TensorProduct.includeRight
  obtain ⟨c, -⟩ := power_cert (K := K) (inc.toRingHom.comp (algebraMap F (Nonic F)))
    (inc (Field.exists_primitive_element F (Nonic F)).choose) (fun c hc => by
      have h := (isUnit_iff_ne_zero.mpr (power_independent _ hd c hc)).map inc
      rw [map_sum] at h
      simp only [map_mul, map_pow] at h
      exact h)
  exact ⟨_, _, _, inferInstance, ⟨c⟩⟩

instance : Nonempty (WPoint F) :=
  ⟨mk F (Pi.single (0 : Fin 4) (1 : F)) fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 0)⟩

variable [CharP K (ringChar F)]

/-- **Upper bound for `W(q)` over every field of its characteristic.**
A linear code over `K` on the incidence graph of the symplectic
quadrangle over `F`, sending `B` symbols between every pair of points on
no common line and every pair of lines with no common point through `M`
slots per flag, satisfies `4 q³ B ≤ (q + 1) M`. -/
theorem wq_exact {B M : ℕ} {A : WPoint F ⊕ TILine F → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (C : (quadPorts (wInc (F := F)) (Fin B) (Fin M)).LinearND A K) :
    4 * Nat.card F ^ 3 * B ≤ (Nat.card F + 1) * M := by
  obtain ⟨U, _, _, _, ⟨c⟩⟩ := wq_cert F K
  exact c.rate (wq_gq F) C

omit [CharP K (ringChar F)] in
/-- Routing along geodesics attains the bound over every field. -/
theorem wq_attains (F K : Type) [Field F] [Finite F] [Field K] :
    Nonempty ((quadPorts (wInc (F := F)) (Fin (Nat.card F + 1))
      (Fin (4 * Nat.card F ^ 3))).LinearND
        (fun _ => (Dem (wInc (F := F)) ⊕ Dem (dualInc (wInc (F := F)))) ×
          Fin (Nat.card F + 1) → K) K) :=
  quad_routing (wq_gq F) K (Nat.card_fin _) (Nat.card_fin _)

/-- **Exact linear capacity `(q + 1) / (4 q³)` of the symplectic
quadrangle `W(q)` over every field of its characteristic.** -/
theorem wq_capacity (F K : Type) [Field F] [Finite F] [Field K] [CharP K (ringChar F)] :
    (∀ (B M : ℕ) (A : WPoint F ⊕ TILine F → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)], (quadPorts (wInc (F := F)) (Fin B) (Fin M)).LinearND A K →
        4 * Nat.card F ^ 3 * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((quadPorts (wInc (F := F)) (Fin (Nat.card F + 1))
      (Fin (4 * Nat.card F ^ 3))).LinearND
        (fun _ => (Dem (wInc (F := F)) ⊕ Dem (dualInc (wInc (F := F)))) ×
          Fin (Nat.card F + 1) → K) K) :=
  ⟨fun _ _ _ _ _ C => wq_exact C, wq_attains F K⟩

/-- `wq_capacity` with the common characteristic `p` of `F` and `K` named
explicitly, so that `CharP K (ringChar F)` need not be supplied. -/
theorem wq_capacity_of_charP (F K : Type) [Field F] [Finite F] [Field K] (p : ℕ)
    [CharP F p] [CharP K p] :
    (∀ (B M : ℕ) (A : WPoint F ⊕ TILine F → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)], (quadPorts (wInc (F := F)) (Fin B) (Fin M)).LinearND A K →
        4 * Nat.card F ^ 3 * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((quadPorts (wInc (F := F)) (Fin (Nat.card F + 1))
      (Fin (4 * Nat.card F ^ 3))).LinearND
        (fun _ => (Dem (wInc (F := F)) ⊕ Dem (dualInc (wInc (F := F)))) ×
          Fin (Nat.card F + 1) → K) K) :=
  have : CharP K (ringChar F) := by rw [ringChar.eq F p]; infer_instance
  wq_capacity F K

/-- The rate form: `B / M ≤ (q + 1) / (4 q³)`. -/
theorem wq_rate {B M : ℕ} {A : WPoint F ⊕ TILine F → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (C : (quadPorts (wInc (F := F)) (Fin B) (Fin M)).LinearND A K)
    (hp : 0 < M) : (B : ℚ) / M ≤ (Nat.card F + 1) / (4 * (Nat.card F : ℚ) ^ 3) := by
  have h : (4 : ℚ) * (Nat.card F : ℚ) ^ 3 * B ≤ (Nat.card F + 1) * M := by
    exact_mod_cast wq_exact C
  have hM : (0 : ℚ) < M := by exact_mod_cast hp
  have hq : (0 : ℚ) < 4 * (Nat.card F : ℚ) ^ 3 := by
    have : (0 : ℚ) < Nat.card F := by exact_mod_cast Nat.card_pos
    positivity
  rw [div_le_div_iff₀ hM hq]
  linarith

omit [CharP K (ringChar F)] in
/-- `W(q)` has `(q + 1)(q² + 1)` points. -/
theorem wq_card_points : Nat.card (WPoint F) = (Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
  rw [card_of_finrank F (Fin 4 → F) (Module.finrank_fin_fun F)]
  simp [Finset.sum_range_succ]
  ring

omit [CharP K (ringChar F)] in
/-- `W(q)` has `(q + 1)² (q² + 1)` flags. -/
theorem wq_card_flags :
    Nat.card (Flg (wInc (F := F))) = (Nat.card F + 1) ^ 2 * (Nat.card F ^ 2 + 1) := by
  rw [(wq_gq F).card_flg, wq_card_points]
  ring

omit [CharP K (ringChar F)] in
/-- `W(q)` has `(q + 1)(q² + 1)` lines. -/
theorem wq_card_lines : Nat.card (TILine F) = (Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
  have h := (wq_gq F).dual.card_flg
  rw [card_flg_dual, wq_card_flags] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right (Nat.card F) Nat.one_pos) (by rw [← h]; ring)

omit [CharP K (ringChar F)] in
/-- `W(q)` has `q³ (q + 1)(q² + 1)` antipodal pairs: pairs of points on
no common line together with pairs of lines with no common point. -/
theorem wq_card_dem :
    Nat.card (Dem (wInc (F := F))) + Nat.card (Dem (dualInc (wInc (F := F)))) =
      Nat.card F ^ 3 * (Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
  have h := (wq_gq F).card_total
  rw [wq_card_flags] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right (Nat.card F) Nat.one_pos) (by rw [h]; ring)

/-- **Distance bound for every demand pattern on `W(q)`.** Whatever the
sources and sinks, the distances of the demands of a linear code over a
field of the characteristic of `F` sum to at most the number of slots,
`(q + 1)² (q² + 1)` flags times the slots per flag. -/
theorem wq_distance_bound {I S : Type} [Fintype I] [Finite S]
    {A : WPoint F ⊕ TILine F → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (σ τ : I → WPoint F ⊕ TILine F) (C : (quadDemand (wInc (F := F)) σ τ S).LinearND A K) :
    ∑ i, quadDist (wInc (F := F)) (σ i) (τ i) ≤
      (Nat.card F + 1) ^ 2 * (Nat.card F ^ 2 + 1) * Nat.card S := by
  obtain ⟨U, _, _, _, ⟨c⟩⟩ := wq_cert F K
  have h := c.distance_bound (wq_gq F) Nat.card_pos Nat.card_pos σ τ C
  rwa [wq_card_flags] at h

end SymplecticCapacity

end RhoFloor.LinearNetworkCapacity
