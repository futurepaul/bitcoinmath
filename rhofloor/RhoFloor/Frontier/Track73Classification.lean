module

public import RhoFloor.Frontier.Track73Coverage
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
namespace RhoFloor.Track73.Atlas
noncomputable section

/-- Retain the union and check that each new mask is disjoint from that union. -/
def assemble : List Row → ℕ × Bool
  | [] => (0,true)
  | r :: rs =>
    let a := assemble rs
    let b := orbit r.rep
    (a.1 ||| b,a.2 && (a.1 &&& b == 0))

theorem partition : assemble rows = (full,true) := by decide +kernel

theorem hit_count (rs : List Row) (t : ℕ) (h : (assemble rs).2 = true) :
    (rs.filter fun r => (orbit r.rep).testBit t).length =
      ((assemble rs).1.testBit t).toNat := by
  induction rs with
  | nil => simp [assemble]
  | cons r rs ih =>
    simp only [assemble,Bool.and_eq_true,beq_iff_eq] at h
    have e := congrArg (fun m : ℕ => m.testBit t) h.2
    simp only [Nat.testBit_and,Nat.zero_testBit] at e
    rw [List.filter_cons]
    simp only [assemble,Nat.testBit_or]
    specialize ih h.1
    cases ha : (assemble rs).1.testBit t <;> cases hb : (orbit r.rep).testBit t <;>
      simp_all

theorem unique_hit (t : ℕ) (ht : t < 65536) :
    (rows.filter fun r => (orbit r.rep).testBit t).length = 1 := by
  rw [hit_count rows t (by rw [partition]),partition]
  have mask (n i : ℕ) : ((1 <<< n : ℕ) - 1).testBit i = decide (i < n) := by
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  exact (congrArg Bool.toNat ((mask 65536 t).trans (decide_eq_true ht)))

theorem NPN.symm {f g : Four → Bool} (h : NPN f g) : NPN g f := by
  obtain ⟨p,z,b,hp⟩ := h
  refine ⟨p.symm,z ∘ p.symm,b,fun x => ?_⟩
  have he : rewire p z (rewire p.symm (z ∘ p.symm) x) = x := by
    funext i
    simp [rewire]
  simp [hp,he]

def slotIndex (i : Slot) := i.elim 0 (fun j => 2^j.val : Fin 4 → ℕ)

def pairCol (i j : Slot) := character (slotIndex i ^^^ slotIndex j)

theorem pair_column (i j : Slot) :
    pairCol i j ∈ quadratic ∧ ∀ x : Four, table (pairCol i j) x = (bit x i ^^ bit x j) := by
  revert i j
  decide +kernel

/-- Reverse the Walsh decoding even for repeated slots and arbitrary term lists. -/
theorem ptf_to_threshold {L t : ℕ} (h : PTF L (table t)) : Threshold t quadratic L := by
  obtain ⟨p,hc,hm⟩ := h
  let term (z : ℚ × Slot × Slot) := (pairCol z.2.1 z.2.2,z.1)
  refine ⟨p.map term,?_,by simpa only [cost,List.map_map,Function.comp_def,term] using hc,?_⟩
  · intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact (pair_column _ _).1
  intro n hn
  have hh : points.all (fun i => encode (fun j => i.testBit j.val) == i) = true := by
    decide +kernel
  let x : Four := fun j => n.testBit j.val
  have hx : encode x = n := eq_of_beq (List.all_eq_true.mp hh n hn)
  rw [← hx]
  apply (hm x).trans_eq
  simp only [margin,value,List.map_map,Function.comp_def,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  have e (i : Slot) : sign (bit x i) = liftSign x i := by cases i <;> rfl
  have eq := (pair_column z.2.1 z.2.2).2 x
  unfold table at *
  simp only [term,Nat.testBit_xor,signed_xor,eq,e]
  ring

theorem exact_class (r : Row) (hr : r ∈ rows) {g : Four → Bool}
    (h : NPN (table r.rep) g) :
    (uac r.rep = true ↔ UAC g) ∧ (r.quad = true ↔ Biased g) ∧
    (r.hard = true → ¬ UAC g ∧ ¬ DegreeTwo g ∧ PTF3 g 7) := by
  have hu := (uac_exact r hr).trans ⟨npn_uac h,npn_uac h.symm⟩
  have hq : r.quad = true ↔ DegreeTwo g := by
    constructor
    · intro e
      obtain ⟨p,_,hm⟩ := npn_ptf h (certified_ptf r hr e)
      exact ⟨p,hm⟩
    rintro ⟨p,hp⟩
    obtain ⟨L,hL⟩ := exists_nat_gt (cost p)
    exact (representative r hr).1.mpr ⟨L,ptf_to_threshold (npn_ptf h.symm ⟨p,hL.le,hp⟩)⟩
  refine ⟨hu,hq.trans (tightness g).symm,fun hh => ⟨?_,?_,hard_cubic r hr hh h⟩⟩
  · intro hf
    simp [Row.hard,Row.covered,hu.mpr hf] at hh
  · intro hf
    simp [Row.hard,Row.covered,hq.mpr hf] at hh
