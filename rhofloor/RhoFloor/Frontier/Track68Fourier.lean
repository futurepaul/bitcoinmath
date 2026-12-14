module

public import RhoFloor.Frontier.Track68Orbit
public import RhoFloor.Frontier.Track68Formula
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Character projectors on the output of the stacked map.
All frequencies are constrained on the same binary witness. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

abbrev Cyc (m : ℕ) := Multiplicative (ZMod m)
abbrev Col (n : ℕ) := Fin n × Input n

variable {m n : ℕ} [NeZero m] (ρ : Action (Cyc m) n)
variable {E : Type} [Field E] (φ : Bit →+* E) (χ : AddChar (ZMod m) E)

def turn (a : ZMod m) := move ρ (Multiplicative.ofAdd a)

omit [NeZero m] in
@[simp] theorem turn_zero (x : Input n) : turn ρ 0 x = x := move_one ρ x

omit [NeZero m] in
theorem turn_add (a b : ZMod m) (x : Input n) :
    turn ρ (a+b) x = turn ρ a (turn ρ b x) := move_mul ρ _ _ x

def columnTurn (h : ZMod m) (j : Col n) : Col n :=
  (ρ (Multiplicative.ofAdd h) j.1, turn ρ h j.2)

def block (P : Kernel n) (a : ZMod m) : Matrix (Input n) (Col n) E :=
  of fun x j => ∑ g, χ (a*g) * φ (P j.1 (turn ρ g x) j.2)

def peak (P : Kernel n) := Finset.univ.sup fun a => (block ρ φ χ P a).rank

theorem fourier_sum (hm : Odd m) (hc : χ.IsPrimitive) (P : Kernel n)
    (x : Input n) (j : Col n) :
    ∑ a, block ρ φ χ P a x j = φ (stack P x j) := by
  have h : (m : E) = 1 := by simpa using congrArg φ (odd_cast hm)
  simp only [block, of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, fun g => AddChar.sum_mulShift g hc]
  simp [ZMod.card, h, ite_mul, stack]

theorem peak_lower (hm : Odd m) (hc : χ.IsPrimitive) (P : Kernel n) :
    (stack P).rank ≤ m * peak ρ φ χ P := by
  let M := block ρ φ χ P
  choose U V h using fun a => rank_factor (M a)
  let I := Σ a : ZMod m, Fin (M a).rank
  have bound : Fintype.card I ≤ m * peak ρ φ χ P := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    calc
      _ ≤ ∑ _ : ZMod m, peak ρ φ χ P :=
        Finset.sum_le_sum fun a ha => Finset.le_sup (f := fun a => (M a).rank) ha
      _ = _ := by simp [ZMod.card]
  rw [← rank_extend (stack P) φ]
  refine (rank_bound _ (fun x (i : I) => U i.1 x i.2) (fun i => V i.1 i.2) ?_).trans bound
  intro x j
  rw [map_apply, ← fourier_sum ρ φ χ hm hc, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (h a) x) j

/-- Reindex the row rotation independently of the column rotation. -/
theorem separate_sum (a : ZMod m) (u v : ZMod m → E) :
    (∑ g, χ (a*g) * ∑ h, u (h+g) * v h) =
    (∑ g, χ (a*g) * u g) * ∑ h, χ (a*(-h)) * v h := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  refine Fintype.sum_equiv (Equiv.addLeft h) _ _ ?_
  intro g
  change χ (a*g) * (u (h+g) * v h) = χ (a*(h+g)) * u (h+g) * (χ (a*(-h)) * v h)
  have he : χ (a*(h+g)) * χ (a*(-h)) = χ (a*g) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← he]
  ring

theorem average_entry (P : Kernel n) (x : Input n) (j : Col n) :
    stack (average ρ P) x j = ∑ h, stack P (turn ρ h x) (columnTurn ρ h j) :=
  (Equiv.sum_comp (Multiplicative.ofAdd : ZMod m ≃ Cyc m)
    (fun h => P (ρ h j.1) (move ρ h x) (move ρ h j.2))).symm

theorem block_factor {r : ℕ} (P : Kernel n)
    (U : Matrix (Input n) (Fin r) Bit) (V : Matrix (Fin r) (Col n) Bit)
    (he : stack P = U * V) (a : ZMod m) (x : Input n) (j : Col n) :
    block ρ φ χ (average ρ P) a x j =
    ∑ i, (∑ g, χ (a*g) * φ (U (turn ρ g x) i)) *
      (∑ h, χ (a*(-h)) * φ (V i (columnTurn ρ h j))) := by
  change (∑ g, χ (a*g) * φ (stack (average ρ P) (turn ρ g x) j)) = _
  simp only [average_entry, ← turn_add, he, Matrix.mul_apply, map_sum, map_mul]
  calc
    _ = ∑ i, ∑ g, χ (a*g) *
        ∑ h, φ (U (turn ρ (h+g) x) i) * φ (V i (columnTurn ρ h j)) := by
      rw [Finset.sum_comm (f := fun i g => χ (a*g) *
        ∑ h, φ (U (turn ρ (h+g) x) i) * φ (V i (columnTurn ρ h j)))]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum, Finset.sum_comm (f := fun i h =>
        φ (U (turn ρ (h+g) x) i) * φ (V i (columnTurn ρ h j)))]
    _ = _ := Finset.sum_congr rfl fun i _ => separate_sum χ a
      (fun g => φ (U (turn ρ g x) i)) (fun h => φ (V i (columnTurn ρ h j)))

theorem peak_upper (P : Kernel n) : peak ρ φ χ (average ρ P) ≤ (stack P).rank := by
  obtain ⟨U,V,he⟩ := rank_factor (stack P)
  apply Finset.sup_le
  intro a _
  exact (rank_bound _ (fun x i => ∑ g, χ (a*g) * φ (U (turn ρ g x) i))
    (fun i j => ∑ h, χ (a*(-h)) * φ (V i (columnTurn ρ h j)))
    (block_factor ρ φ χ P U V he a)).trans (Fintype.card_fin _).le

def coupled (f : Input n → Bit) :=
  sInf {r | ∃ P ∈ MKW f, Invariant ρ P ∧ peak ρ φ χ P = r}

theorem sandwich (hm : Odd m) (hc : χ.IsPrimitive) {f : Input n → Bit} (hf : Preserves ρ f) :
    rkKW f ≤ m * coupled ρ φ χ f ∧ coupled ρ φ χ f ≤ rkKW f := by
  have hg : Odd (Fintype.card (Cyc m)) := by simpa [Cyc, ZMod.card]
  obtain ⟨P,hP,e⟩ := rkKW_attained f
  let S := {r | ∃ Q ∈ MKW f, Invariant ρ Q ∧ peak ρ φ χ Q = r}
  have ha : peak ρ φ χ (average ρ P) ∈ S :=
    ⟨_, average_member ρ hg hf hP, average_invariant ρ _, rfl⟩
  obtain ⟨Q,hQ,_,hq⟩ := Nat.sInf_mem (s := S) ⟨_,ha⟩
  constructor
  · exact (rkKW_le hQ).trans ((peak_lower ρ φ χ hm hc Q).trans_eq (congrArg (m * ·) hq))
  · exact (Nat.sInf_le ha).trans ((peak_upper ρ φ χ P).trans_eq e)

/-- The splitting field and all m characters are available for every odd order. -/
def cyclicRank (hm : Odd m) (f : Input n → Bit) :=
  let c := AddChar.primitiveZModChar ⟨m,NeZero.pos m⟩ Bit
    (show (m : Bit) ≠ 0 by rw [odd_cast hm]; exact one_ne_zero)
  coupled ρ (algebraMap Bit (CyclotomicField (c.n : ℕ) Bit)) c.char f

theorem cyclic_sandwich (hm : Odd m) {f : Input n → Bit} (hf : Preserves ρ f) :
    rkKW f ≤ m * cyclicRank ρ hm f ∧ cyclicRank ρ hm f ≤ rkKW f := by
  let c := AddChar.primitiveZModChar ⟨m,NeZero.pos m⟩ Bit
    (show (m : Bit) ≠ 0 by rw [odd_cast hm]; exact one_ne_zero)
  exact sandwich ρ (algebraMap Bit (CyclotomicField (c.n : ℕ) Bit)) c.char hm c.prim hf

end RhoFloor.Track68
