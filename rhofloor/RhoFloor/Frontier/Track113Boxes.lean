module
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite

@[expose] public section
noncomputable section
namespace RhoFloor.Track113
open Polynomial Real

def golden : ℝ := (√5-1)/2

theorem golden_root : 0 < golden ∧ golden < 1 ∧ golden^2 = 1-golden ∧ Irrational golden := by
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have ge := sqrt_nonneg (5:ℝ)
  unfold golden
  refine ⟨by nlinarith,by nlinarith,by nlinarith,?_⟩
  rintro ⟨q,e⟩
  have irrational : Irrational (√5) := by norm_num
  apply irrational.ne_rat (2*q+1)
  push_cast
  linarith

theorem unique_golden (x : ℝ) (pos : 0 < x) (eq : x^2 = 1-x) :
    x = golden ∧ Irrational x := by
  have u : (x-golden)*(x+golden+1) = 0 := by nlinarith [golden_root.2.2.1]
  have e := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (by linarith [golden_root.1]))
  exact ⟨e,e.symm ▸ golden_root.2.2.2⟩

-- The indices on each box below are local. The first line is active, the
-- second private. Transpose C and F when interpreting the local indices.
abbrev Panel := ℕ → ℕ → ℝ
def RankOne (A : Panel) := ∀ i j k l, A i k * A j l = A i l * A j k
def Anchored (A : Panel) (n : ℕ) := RankOne A ∧ ∀ j < n, A 1 j = 1

theorem active_constant {A : Panel} {n : ℕ} (h : Anchored A n) (i j : ℕ)
    (hi : i < n) (hj : j < n) : A 0 i = A 0 j := by
  have e := h.1 0 1 i j
  rwa [h.2 _ hi,h.2 _ hj,mul_one,mul_one] at e

def SevenBoxes (A B C D E F G : Panel) :=
  RankOne A ∧ A 0 0 = 1 ∧ 0 < A 0 1 ∧
  Anchored B 3 ∧ Anchored C 2 ∧ Anchored D 2 ∧
  Anchored E 2 ∧ Anchored F 2 ∧ Anchored G 2 ∧
  A 0 1 + B 0 0 = 1 ∧ B 0 1 + C 0 0 = 1 ∧ C 0 1 + D 0 0 = 1 ∧ D 0 1 + A 1 0 = 1 ∧
  B 0 2 + E 0 0 = 1 ∧ E 0 1 + F 0 0 = 1 ∧ F 0 1 + G 0 0 = 1 ∧ G 0 1 + A 1 1 = 1

theorem fixed_support (A B C D E F G : Panel) (h : SevenBoxes A B C D E F G) :
    A 0 1 = golden ∧ Irrational (A 0 1) := by
  obtain ⟨a,one,pos,b,c,d,e,f,g,u,v,w,x,y,z,r,s⟩ := h
  have bb := active_constant b 0 1 (by decide) (by decide)
  have bc := active_constant b 0 2 (by decide) (by decide)
  have cc := active_constant c 0 1 (by decide) (by decide)
  have dd := active_constant d 0 1 (by decide) (by decide)
  have ee := active_constant e 0 1 (by decide) (by decide)
  have ff := active_constant f 0 1 (by decide) (by decide)
  have gg := active_constant g 0 1 (by decide) (by decide)
  have a10 : A 1 0 = A 0 1 := by linarith
  have a11 : A 1 1 = 1 - A 0 1 := by linarith
  have eq := a 0 1 0 1
  rw [one,a11,a10,one_mul,← pow_two] at eq
  exact unique_golden _ pos eq.symm

def lineBox (x : ℝ) : Panel := fun i _ => if i = 0 then x else 1
def cornerBox (x : ℝ) : Panel := fun i j =>
  (if i = 0 then 1 else x)*(if j = 0 then 1 else x)

theorem golden_layout :
    SevenBoxes (cornerBox golden) (lineBox (1-golden)) (lineBox golden)
      (lineBox (1-golden)) (lineBox golden) (lineBox (1-golden)) (lineBox golden) := by
  have l (x : ℝ) (n) : Anchored (lineBox x) n := ⟨fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  have a : RankOne (cornerBox golden) := by intros i j k m; unfold cornerBox; ring
  refine ⟨a,by simp [cornerBox],by simpa [cornerBox] using golden_root.1,
    l _ _,l _ _,l _ _,l _ _,l _ _,l _ _,?_⟩
  simp [lineBox,cornerBox,← pow_two,golden_root.2.2.1]

theorem irrational_local (A B C D E F G : Panel) (h : SevenBoxes A B C D E F G)
    (p q : ℚ) : A 0 1 ≠ (p:ℝ)*q := by
  simpa using (fixed_support _ _ _ _ _ _ _ h).2.ne_rat (p*q)

theorem link_path (x u v s : ℝ) (a : x+u = 1) (b : u+v = 1) (c : v+s = 1) :
    x = 1-s := by linarith

theorem pin_half (u v s : ℝ) (a : u = s) (b : v = s) (c : u+v = 1) :
    2*s = 1 ∧ 1-s = 1/2 := by constructor <;> linarith

theorem ladder_step (t s : ℝ) : 1*s = t*t ↔ s = t^2 := by rw [one_mul,pow_two]

theorem ladder_cost (k : ℕ) :
    k+(k+1)+2*(3*k)+4 = 8*k+5 ∧ 3*(3*k)+5 = 9*k+5 := by omega

theorem squaring_ladder {K : Type} [Monoid K] (t : ℕ → K) (k : ℕ)
    (step : ∀ i < k, t (i+1) = t i ^ 2) : t k = t 0 ^ (2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [step _ (by omega),ih (fun i hi => step _ (by omega)),pow_succ 2 k,pow_mul]

theorem forced_denominator (t : ℕ → ℚ) (k : ℕ) (pin : t 0 = 1/2)
    (step : ∀ i < k, t (i+1) = t i ^ 2) :
    t k = 1/(2^(2^k)) ∧ (t k).den = 2^(2^k) := by
  rw [squaring_ladder t k step,pin,div_pow,one_pow]
  simp

theorem eisenstein_two (n : ℕ) (hn : 0 < n) : Irreducible ((X : ℚ[X])^n-C 2) := by
  have mon := monic_X_pow_sub_C (2:ℤ) hn.ne'
  have ir : Irreducible ((X : ℤ[X])^n-C 2) := by
    apply irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr Int.prime_two)
      _ _ _ _ mon.isPrimitive
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]
      norm_num
    · intro j h
      rw [degree_X_pow_sub_C hn] at h
      have lt : j < n := WithBot.coe_lt_coe.mp h
      rw [coeff_sub,coeff_X_pow,ite_eq_right lt.ne,coeff_C,Ideal.mem_span_singleton]
      split <;> norm_num
    · rw [degree_X_pow_sub_C hn]
      exact_mod_cast hn
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,
        ite_eq_right hn.ne,coeff_C_zero]
      norm_num
  simpa [map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp ir

theorem joint_degree {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (t : ℕ → K) (k : ℕ) (pin : t k = (algebraMap ℚ K 2)⁻¹)
    (step : ∀ i < k, t (i+1) = t i ^ 2) : 2^k ≤ Module.finrank ℚ K := by
  let n := 2^k
  have hn : 0 < n := by unfold n; positivity
  have root : aeval (t 0)⁻¹ ((X : ℚ[X])^n-C 2) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,inv_pow,← squaring_ladder _ k step,pin,inv_inv,sub_self]
  have eq := minpoly.eq_of_irreducible_of_monic (eisenstein_two n hn) root (monic_X_pow_sub_C _ hn.ne')
  have b := minpoly.natDegree_le (A := ℚ) (t 0)⁻¹
  rw [← eq,natDegree_X_pow_sub_C] at b
  exact b


-- The local coordinates are (line, position), with a transpose on C and F.
abbrev CellRef := ℕ × ℕ × ℕ

def contributions (a b : ℕ) : List CellRef :=
  let place := fun (m : ℕ) (rows cols : List ℕ) (i j : ℕ) =>
    if i ∈ rows ∧ j ∈ cols then [(m,rows.idxOf i,cols.idxOf j)] else []
  place 0 [0,1] [0,1] a b ++ place 1 [0,2] [1,2,3] a b ++
    place 2 [2,4] [0,1] b a ++ place 3 [1,3] [2,0] a b ++
    place 4 [0,4] [3,5] a b ++ place 5 [5,6] [0,1] b a ++ place 6 [1,5] [5,1] a b

def occupied : List (List CellRef) :=
  [[(0,0,0)],
   [(0,0,1),(1,0,0)],
   [(0,1,0),(3,0,1)],
   [(0,1,1),(6,0,1)],
   [(1,0,1),(2,0,0)],
   [(1,0,2),(4,0,0)],
   [(1,1,0)],
   [(1,1,1)],
   [(1,1,2)],
   [(2,1,0)],
   [(2,0,1),(3,0,0)],
   [(2,1,1)],
   [(3,1,0)],
   [(3,1,1)],
   [(4,0,1),(5,0,0)],
   [(4,1,0)],
   [(4,1,1)],
   [(5,1,0)],
   [(5,0,1),(6,0,0)],
   [(5,1,1)],
   [(6,1,0)],
   [(6,1,1)]]

theorem all_cells :
    (∀ i j : Fin 8, contributions i j = [] ∨ contributions i j ∈ occupied) ∧
    (∀ l ∈ occupied, ∃ i j : Fin 8, contributions i j = l) ∧
    occupied.length = 22 ∧ (occupied.filter (fun l => l.length == 2)).length = 8 := by
  unfold occupied
  decide +kernel

def cellTotal (B : ℕ → Panel) (l : List CellRef) : ℝ :=
  (l.map fun x => B x.1 x.2.1 x.2.2).sum

def UnionTable (B : ℕ → Panel) :=
  ∀ i j : Fin 8, cellTotal B (contributions i j) = if contributions i j = [] then 0 else 1

theorem union_table_iff (B : ℕ → Panel) :
    UnionTable B ↔ ∀ l ∈ occupied, cellTotal B l = 1 := by
  have nz : ∀ l ∈ occupied, l ≠ [] := by unfold occupied; decide
  constructor
  · intro h l hl
    obtain ⟨i,j,e⟩ := all_cells.2.1 l hl
    have s := h i j
    rwa [e,ite_eq_right (nz l hl)] at s
  intro h i j
  rcases all_cells.1 i j with a|a
  · rw [a]; simp [cellTotal]
  rw [ite_eq_right (nz _ a)]
  exact h _ a

theorem union_forces_root (B : ℕ → Panel) (rank : ∀ j < 7, RankOne (B j))
    (pos : 0 < B 0 0 1) (table : UnionTable B) :
    B 0 0 1 = golden ∧ Irrational (B 0 0 1) := by
  rw [union_table_iff] at table
  simp [occupied,cellTotal] at table
  apply fixed_support (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6)
  unfold SevenBoxes Anchored
  have r (i : ℕ) (hi : i < 7) := rank i hi
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩ := table
  refine ⟨r 0 (by decide),by assumption,pos,⟨r 1 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ⟨r 2 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ⟨r 3 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ⟨r 4 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ⟨r 5 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ⟨r 6 (by decide),fun j hj => by interval_cases j <;> assumption⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | assumption | rwa [add_comm]

def examplePanels : ℕ → Panel
  | 0 => cornerBox golden
  | 1 | 3 | 5 => lineBox (1-golden)
  | _ => lineBox golden

theorem all_golden_cells : UnionTable examplePanels := by
  rw [union_table_iff]
  simp [occupied,cellTotal,examplePanels,lineBox,cornerBox,← pow_two,golden_root.2.2.1]

-- Each occurrence has two separately chosen link values. A pin uses
-- two more length-two paths meeting in the last cell.
def Linked {K : Type} [Field K] (a s : K) :=
  ∃ u v, a+u = 1 ∧ u+v = 1 ∧ v+s = 1

def Ladder {K : Type} [Field K] (s : ℕ → K) (k pin : ℕ) :=
  (∀ i < k, ∃ a b c : K, Linked a (s i) ∧ Linked b (s i) ∧ Linked c (s (i+1)) ∧
    1*c = a*b) ∧ ∃ x y u v, s pin+x = 1 ∧ x+u = 1 ∧ s pin+y = 1 ∧ y+v = 1 ∧ u+v = 1

theorem linked_value {K : Type} [Field K] (a s : K) : Linked a s ↔ a = 1-s := by
  constructor
  · rintro ⟨u,v,eq₁,eq₂,eq₃⟩
    linear_combination eq₁ - eq₂ + eq₃
  rintro rfl
  exact ⟨s,1-s,by ring,by ring,by ring⟩

theorem ladder_equations {K : Type} [Field K] (s : ℕ → K) (k pin : ℕ) :
    Ladder s k pin ↔ (∀ i < k, 1-s (i+1) = (1-s i)^2) ∧ 2*s pin = 1 := by
  simp only [Ladder,linked_value,one_mul]
  constructor
  · rintro ⟨steps,x,y,u,v,e,f,g,h,j⟩
    refine ⟨fun i hi => ?_,?_⟩
    · obtain ⟨a,b,c,rfl,rfl,rfl,eq⟩ := steps i hi
      rw [pow_two]; exact eq
    linear_combination e - f + g - h + j
  rintro ⟨step,half⟩
  refine ⟨fun i hi => ⟨_,_,_,rfl,rfl,rfl,by rw [step i hi,pow_two]⟩,
    1-s pin,1-s pin,s pin,s pin,by ring,by ring,by ring,by ring,?_⟩
  linear_combination half

theorem linked_degree {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (s : ℕ → K) (k : ℕ) (layout : Ladder s k k) : 2^k ≤ Module.finrank ℚ K := by
  obtain ⟨step,pin⟩ := (ladder_equations _ _ _).mp layout
  apply joint_degree (fun i => 1-s i) k _ step
  have h : (2:K) ≠ 0 := by intro bad; simp [bad] at pin
  rw [map_ofNat]
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h]
  linear_combination -pin

theorem linked_denominator (s : ℕ → ℚ) (k : ℕ) (layout : Ladder s k 0) :
    (1-s k).den = 2^(2^k) := by
  obtain ⟨step,pin⟩ := (ladder_equations _ _ _).mp layout
  exact (forced_denominator (fun i => 1-s i) k (by linarith) step).2

end RhoFloor.Track113
