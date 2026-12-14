module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
namespace RhoFloor.Track56
noncomputable section

variable {V G : Type} [Group G]

structure SemanticHolonomyGraph (V G : Type) where
  edge : V → V → G → Prop

namespace SemanticHolonomyGraph

variable (Γ : SemanticHolonomyGraph V G)

/-- A labelled walk can traverse every labelled edge in either direction. -/
inductive Walk : V → V → G → Prop
  | nil (x) : Walk x x 1
  | step {x y g} : Γ.edge x y g → Walk x y g
  | reverse {x y g} : Walk x y g → Walk y x g⁻¹
  | join {x y z g h} : Walk x y g → Walk y z h → Walk x z (g*h)

def Sound (h : V → G) := ∀ x y g, Γ.edge x y g → h x*g*(h y)⁻¹ = 1
def Flat := ∀ x g, Γ.Walk x x g → g = 1
def component : Setoid V where
  r x y := ∃ g, Γ.Walk x y g
  iseqv := ⟨fun x => ⟨_,.nil x⟩,fun ⟨_,w⟩ => ⟨_,w.reverse⟩,
    fun ⟨_,w⟩ ⟨_,v⟩ => ⟨_,w.join v⟩⟩

theorem sound_spokes (h : V → G) :
    Γ.Sound h ↔ ∀ x y g, Γ.edge x y g → g = (h x)⁻¹*h y := by
  simp only [Sound,mul_inv_eq_one,eq_inv_mul_iff_mul_eq]

theorem sound_walk {h : V → G} (s : Γ.Sound h) {x y g} (w : Γ.Walk x y g) :
    g = (h x)⁻¹*h y := by
  induction w with
  | nil => simp
  | step e => exact (Γ.sound_spokes h).mp s _ _ _ e
  | reverse _ ih => simp [ih]
  | join _ _ i j => simp [i,j,mul_assoc]

end SemanticHolonomyGraph

theorem semantic_cone_sound_iff_flat (Γ : SemanticHolonomyGraph V G) :
    (∃ h, Γ.Sound h) ↔ Γ.Flat := by
  constructor
  · rintro ⟨h,s⟩ x g w
    simpa using Γ.sound_walk s w
  intro flat
  let q := Quotient.mk Γ.component
  let base (x : V) := (q x).out
  have paths (x : V) : ∃ g, Γ.Walk (base x) x g := Quotient.exact (Quotient.out_eq (q x))
  choose h p using paths
  refine ⟨h,?_⟩
  intro x y g e
  have a : q x = q y := Quotient.sound (show Γ.component.r x y from ⟨g,.step e⟩)
  have b : base x = base y := congrArg Quotient.out a
  have w := (p y).reverse
  rw [← b] at w
  exact flat _ _ (((p x).join (.step e)).join w)

abbrev SThree := Equiv.Perm (Fin 3)
def twistA : SThree := Equiv.swap 0 1
def twistB : SThree := Equiv.swap 1 2
def twistedCycle : SemanticHolonomyGraph (Fin 4) SThree where
  edge x y g := (x,y,g) ∈ ({(0,1,twistA),(1,2,twistB),(2,3,twistA⁻¹),(3,0,twistB⁻¹)} : Set _)

theorem twisted_c4_no_cone : ¬ ∃ h, twistedCycle.Sound h := by
  rw [semantic_cone_sound_iff_flat]
  intro flat
  have w : twistedCycle.Walk 0 0 (twistA*twistB*twistA⁻¹*twistB⁻¹) :=
    .join (.join (.join (.step (y := 1) (by simp [twistedCycle]))
      (.step (y := 2) (by simp [twistedCycle]))) (.step (y := 3) (by simp [twistedCycle])))
      (.step (by simp [twistedCycle]))
  have e := DFunLike.congr_fun (flat _ _ w) 0
  exact (by decide : (twistA*twistB*twistA⁻¹*twistB⁻¹) 0 ≠ (1 : SThree) 0) e

abbrev Bit := ZMod 2
abbrev Cube (d : ℕ) := Fin d → Bool
abbrev EdgeFee (d : ℕ) := Cube d → Fin d → Bit
abbrev Chain (d : ℕ) := EdgeFee d → Bit

variable {d m : ℕ}

def bit (b : Bool) : Bit := if b then 1 else 0
def edgeAt (x : Cube d) (i : Fin d) : Chain d := fun f => f (Function.update x i false) i
def flipAxis (x : Cube d) (i : Fin d) := Function.update x i (!(x i))

def square (x : Cube d) (p q : Fin d) : Chain d :=
  edgeAt x p + edgeAt (flipAxis x p) q + edgeAt (flipAxis x q) p + edgeAt x q

/-- At step r, all earlier coordinates have reached the endpoint. -/
def midway (x y : Cube d) (r : Fin d) : Cube d := fun i => if i < r then y i else x i

def geo (x y : Cube d) : Chain d :=
  fun f => ∑ r, if x r = y r then 0 else edgeAt (midway x y r) r f

def triangle (o u v : Cube d) := geo o u + geo u v + geo v o

def hypercubeCupCocycle (i j : Fin d) : EdgeFee d :=
  fun x r => if r = i then bit (x j) else 0

/-- The additive closure of precisely the retained square boundaries. -/
inductive Fillable (g : Fin d → G) : Chain d → Prop
  | empty : Fillable g 0
  | cell {p q} (x : Cube d) : p < q → Commute (g p) (g q) → Fillable g (square x p q)
  | add {a b} : Fillable g a → Fillable g b → Fillable g (a+b)

private theorem bitSelf (x : Bool) : bit x + bit x = 0 := by cases x <;> decide
private theorem bitOther (x : Bool) : bit x + bit (!x) = 1 := by cases x <;> decide

private theorem alphaEdge {i j : Fin d} (h : i < j) (x : Cube d) (p : Fin d) :
    edgeAt x p (hypercubeCupCocycle i j) = if p = i then bit (x j) else 0 := by
  by_cases e : p = i
  · subst p; simp [edgeAt,hypercubeCupCocycle,h.ne']
  · simp [edgeAt,hypercubeCupCocycle,e]

theorem cup_square {i j p q : Fin d} (h : i < j) (k : p < q) (x : Cube d) :
    square x p q (hypercubeCupCocycle i j) = if (p,q) = (i,j) then 1 else 0 := by
  simp only [square,Pi.add_apply,alphaEdge h]
  by_cases e : p = i
  · subst p
    by_cases f : q = j
    · subst q; simp [flipAxis,h.ne',bitOther]
    · simp [flipAxis,k.ne',f,Ne.symm f,bitSelf]
  · by_cases f : q = i
    · subst q
      simp [flipAxis,e,ne_of_gt (k.trans h),bitSelf]
    · simp [e,f]

theorem semantic_hypercube_cocycle_vanishes_on_comm (g : Fin d → G) {i j : Fin d}
    (h : i < j) (bad : ¬Commute (g i) (g j)) :
    (∀ z, Fillable g z → z (hypercubeCupCocycle i j) = 0) ∧
    (∀ x, square x i j (hypercubeCupCocycle i j) = 1) := by
  constructor
  · intro z f
    induction f with
    | empty => rfl
    | @cell p q x hp c =>
      rw [cup_square h hp,ite_eq_right]
      rintro e
      cases e; contradiction
    | add _ _ a b => simp [a,b]
  · intro x; simp [cup_square h h]

theorem cup_geo {i j : Fin d} (h : i < j) (x y : Cube d) :
    geo x y (hypercubeCupCocycle i j) = (bit (x i)+bit (y i))*bit (x j) := by
  unfold geo
  rw [Finset.sum_eq_single i]
  · simp only [alphaEdge h,midway,ite_true,ite_eq_right (not_lt_of_ge h.le)]
    cases x i <;> cases y i <;> simp [bit]
    exact fun _ => by decide
  · intro b _ e; simp [alphaEdge h,e]
  · simp

private theorem sixBits (o u v p q r : Bool) :
    (bit o+bit u)*bit p + (bit u+bit v)*bit q + (bit v+bit o)*bit r =
    (bit u+bit o+(bit v+bit o))*(bit q+bit p)+(bit v+bit o)*(bit r+bit p) := by
  revert o u v p q r
  decide

theorem cup_triangle {i j : Fin d} (h : i < j) (o u v : Cube d) :
    triangle o u v (hypercubeCupCocycle i j) =
      (bit (u i)+bit (o i)+(bit (v i)+bit (o i)))*(bit (u j)+bit (o j)) +
      (bit (v i)+bit (o i))*(bit (v j)+bit (o j)) := by
  simp only [triangle,Pi.add_apply,cup_geo h]
  exact sixBits ..

/-- A triple is stored by columns, one (origin, first, second) bit per axis. -/
abbrev Column := Bool × Bool × Bool
abbrev Triple (d : ℕ) := Fin d → Column
abbrev Pairs (m d : ℕ) := (Fin m × Bool) ↪ Fin d
def fromCols (t : Triple d) :=
  triangle (fun i => (t i).1) (fun i => (t i).2.1) (fun i => (t i).2.2)

def quad (a b : Column) : Bit :=
  (bit a.2.1+bit a.1+(bit a.2.2+bit a.1))*(bit b.2.1+bit b.1) +
    (bit a.2.2+bit a.1)*(bit b.2.2+bit b.1)

def silent (u : Column × Column) := quad u.1 u.2 = 0
instance (u : Column × Column) : Decidable (silent u) := inferInstanceAs (Decidable (_ = (0:Bit)))

theorem silent_count : Fintype.card {u // silent u} = 40 := by decide

def misses (p : Pairs m d) (t : Triple d) : Prop :=
  ∀ k, silent (t (p (k,false)),t (p (k,true)))

instance (p : Pairs m d) (t : Triple d) : Decidable (misses p t) := by
  unfold misses; infer_instance

def detected (p : Pairs m d) := Fintype.card {t // ¬ misses p t}

open scoped Classical in
private def cutAxes (p : Pairs m d) :
    ((Fin m × Bool) ⊕ {i // i ∉ Set.range p}) ≃ Fin d :=
  (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range p))

private def pack (p : Pairs m d) :
    Triple d ≃ (Fin m → Column × Column) × ({i // i ∉ Set.range p} → Column) :=
  ((cutAxes p).symm.arrowCongr (Equiv.refl Column)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
      ⟨fun f k => (f (k,false),f (k,true)),fun f x => if x.2 then (f x.1).2 else (f x.1).1,
        by intro f; funext ⟨k,b⟩; cases b <;> rfl,by intro f; rfl⟩ (Equiv.refl _)))

private def regroup {B : Type} (Z : Column × Column → Prop) :
    {f : (Fin m → Column × Column) × B // ∀ k, Z (f.1 k)} ≃
      (Fin m → {u // Z u}) × B :=
  ⟨fun f => (fun k => ⟨f.val.1 k,f.property k⟩,f.val.2),
    fun f => ⟨(fun k => (f.1 k).val,f.2),fun k => (f.1 k).property⟩,
    by intro f; rfl,by intro f; rfl⟩

private theorem pack_apply (p : Pairs m d) (t : Triple d) (k : Fin m) :
    (pack p t).1 k = (t (p (k,false)), t (p (k,true))) := rfl

private theorem packCount {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ (Fin m → Column × Column) × B) (P : A → Prop) [DecidablePred P]
    (Z : Column × Column → Prop) [DecidablePred Z] (c : Fintype.card {u // Z u} = 40)
    (h : ∀ t, P t ↔ ∀ k, Z ((e t).1 k)) :
    Fintype.card {t // P t} = 40^m * Fintype.card B := by
  let f := e.subtypeEquiv (p := P) (q := fun x => ∀ k, Z (x.1 k)) h
  have eq : Fintype.card (Fin m → {u // Z u}) = 40^m := by
    rw [Fintype.card_fun,c,Fintype.card_fin]
  let inst : Fintype {f : (Fin m → Column × Column) × B // ∀ k, Z (f.1 k)} :=
    Fintype.ofEquiv _ (regroup (m := m) (B := B) Z).symm
  exact (Fintype.card_congr f).trans ((Fintype.card_congr
    (regroup (m := m) (B := B) Z)).trans (by rw [Fintype.card_prod,eq]))

theorem disjoint_pair_count (p : Pairs m d) :
    8^m * detected p = (8^m-5^m)*(2^d)^3 := by
  classical
  have a := Fintype.card_congr (pack p)
  have b := packCount (pack p) (misses p) silent silent_count (by intro t; simp only [misses,pack_apply])
  have c : Fintype.card (Triple d) = (2^d)^3 := by
    rw [Fintype.card_fun,Fintype.card_fin,← pow_mul,mul_comm,pow_mul]
    rfl
  have k : Fintype.card (Column × Column) = 64 := by decide
  have u : Fintype.card (Fin m → Column × Column) = 64^m := by
    rw [Fintype.card_fun,k,Fintype.card_fin]
  rw [Fintype.card_prod,u] at a
  rw [detected,Fintype.card_subtype_compl,← c,a,b,Nat.mul_sub,Nat.sub_mul]
  congr 1
  rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
  rfl

def Missing (g : Fin d → G) (p : Pairs m d) :=
  ∀ k, p (k,false) < p (k,true) ∧ ¬ Commute (g (p (k,false))) (g (p (k,true)))

theorem semantic_disjoint_pairs (g : Fin d → G) (p : Pairs m d) (h : Missing g p) :
    8^m * detected p = (8^m-5^m)*(2^d)^3 ∧
      ∀ t, ¬ misses p t → ¬ Fillable g (fromCols t) := by
  refine ⟨disjoint_pair_count p,fun t f l => f (fun k => ?_)⟩
  have a := (semantic_hypercube_cocycle_vanishes_on_comm g (h k).1 (h k).2).1 _ l
  rw [fromCols,cup_triangle (h k).1] at a
  exact a

def singlePair {i j : Fin d} (h : i < j) : Pairs 1 d where
  toFun k := if k.2 then j else i
  inj' := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    have : a = c := Subsingleton.elim _ _
    cases b <;> cases e <;> simp [this,h.ne,h.ne']

/-- The historical name records the proposed invariant. Six ones among sixteen
differences give the split quadratic form (conventional Arf invariant zero). -/
theorem semantic_hypercube_canonical_triangle_arf1_and_three_eighths
    (g : Fin d → G) {i j : Fin d} (h : i < j) (bad : ¬Commute (g i) (g j)) :
    (∀ o u v, triangle o u v (hypercubeCupCocycle i j) =
      (bit (u i)+bit (o i)+(bit (v i)+bit (o i)))*(bit (u j)+bit (o j)) +
      (bit (v i)+bit (o i))*(bit (v j)+bit (o j))) ∧
    detected (singlePair h) = 3*(2^d)^3/8 ∧
    ∀ t, ¬ misses (singlePair h) t → ¬ Fillable g (fromCols t) := by
  obtain ⟨a,b⟩ := semantic_disjoint_pairs g (singlePair h) (fun _ => ⟨h,bad⟩)
  refine ⟨cup_triangle h,?_,b⟩
  norm_num at a
  omega

end
end RhoFloor.Track56
