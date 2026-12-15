module

public import RhoFloor.Frontier.Track82Idempotence

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open LinearMap Track72
variable {n : ℕ}

def weight (m : ℕ) := ((List.range m.log2.succ).filter m.testBit).length
def topDegree (p : List ℕ) := (p.map weight).foldl max 0
def leading (p : List ℕ) := p.filter fun i => weight i == topDegree p

/-- Each row gives the coefficient of the face s after contraction. -/
def face (n : ℕ) (p : List ℕ) (s : ℕ) :=
  (List.finRange n).filter fun i => !s.testBit i.val && p.contains (s ||| 2^i.val)

def contraction (n : ℕ) (p : List ℕ) : Cube n →ₗ[B] Word ℕ :=
  LinearMap.pi fun s => ((face n p s).map fun i =>
    (LinearMap.proj i : Cube n →ₗ[B] B)).sum

def essential (n : ℕ) (p : List ℕ) := finrank B (contraction n (leading p)).range

private theorem contract_apply (p : List ℕ) (x : Cube n) (s : ℕ) :
    contraction n p x s = ((face n p s).map x).sum := by
  change (((face n p s).map fun i => (LinearMap.proj i : Cube n →ₗ[B] B)).sum) x = _
  induction face n p s with
  | nil => rfl
  | cons i l ih => simp [ih]

def fourth := [71,15,43,77,99,83,23]
def fifth := [327,271,299,333,47,355,103,339,279,87]

theorem masks_four : gateD.Nodup ∧ (∀ i ∈ gateD, i < 128) ∧
    topDegree gateD = 4 ∧ leading gateD = fourth := by decide +kernel

theorem masks_five : gateE.Nodup ∧ (∀ i ∈ gateE, i < 512) ∧
    topDegree gateE = 5 ∧ leading gateE = fifth := by decide +kernel

private theorem kernel_fourth : ker (contraction 7 fourth) = ⊥ := by
  apply le_antisymm
  · intro x hx
    have h (s : ℕ) : ((face 7 fourth s).map x).sum = 0 := by
      rw [← contract_apply,mem_ker.mp hx]; rfl
    have h0 : x 0 = 0 := by
      have q := h 14
      rw [show face 7 fourth 14 = [0] by decide +kernel] at q
      simpa using q
    have h1 : x 1 = 0 := by
      have q := h 21
      rw [show face 7 fourth 21 = [1] by decide +kernel] at q
      simpa using q
    have h2 : x 2 = 0 := by
      have q := h 73
      rw [show face 7 fourth 73 = [2] by decide +kernel] at q
      simpa using q
    have h3 : x 3 = 0 := by
      have q := h 69
      rw [show face 7 fourth 69 = [1,3] by decide +kernel] at q
      simpa [h1] using q
    have h5 : x 5 = 0 := by
      have q := h 11
      rw [show face 7 fourth 11 = [2,5] by decide +kernel] at q
      simpa [h2] using q
    have h6 : x 6 = 0 := by
      have q := h 13
      rw [show face 7 fourth 13 = [1,6] by decide +kernel] at q
      simpa [h1] using q
    have h4 : x 4 = 0 := by
      have q := h 67
      rw [show face 7 fourth 67 = [2,4,5] by decide +kernel] at q
      simpa [h2,h5] using q
    rw [mem_bot]
    ext i; fin_cases i <;> assumption
  · exact bot_le

private theorem kernel_fifth : ker (contraction 9 fifth) = B ∙ Pi.single 7 1 := by
  apply le_antisymm
  · intro x hx
    have h (s : ℕ) : ((face 9 fifth s).map x).sum = 0 := by
      rw [← contract_apply,mem_ker.mp hx]; rfl
    have h0 : x 0 = 0 := by
      have q := h 270
      rw [show face 9 fifth 270 = [0] by decide +kernel] at q
      simpa using q
    have h1 : x 1 = 0 := by
      have q := h 277
      rw [show face 9 fifth 277 = [1] by decide +kernel] at q
      simpa using q
    have h2 : x 2 = 0 := by
      have q := h 329
      rw [show face 9 fifth 329 = [2] by decide +kernel] at q
      simpa using q
    have h3 : x 3 = 0 := by
      have q := h 325
      rw [show face 9 fifth 325 = [1,3] by decide +kernel] at q
      simpa [h1] using q
    have h5 : x 5 = 0 := by
      have q := h 267
      rw [show face 9 fifth 267 = [2,5] by decide +kernel] at q
      simpa [h2] using q
    have h6 : x 6 = 0 := by
      have q := h 269
      rw [show face 9 fifth 269 = [1,6] by decide +kernel] at q
      simpa [h1] using q
    have h4 : x 4 = 0 := by
      have q := h 323
      rw [show face 9 fifth 323 = [2,4,5] by decide +kernel] at q
      simpa [h2,h5] using q
    have h8 : x 8 = 0 := by
      have q := h 77
      rw [show face 9 fifth 77 = [8] by decide +kernel] at q
      simpa using q
    apply mem_span_singleton.mpr
    refine ⟨x 7,?_⟩
    ext i; fin_cases i <;> norm_num [Pi.single_apply,h0,h1,h2,h3,h4,h5,h6,h8]
  · rw [span_singleton_le_iff_mem,mem_ker]
    ext s
    rw [contract_apply]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have ne : i ≠ 7 := by
      rintro rfl
      have q : (s ||| 128) ∈ fifth := by
        simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2).2
      have z := (show ∀ m ∈ fifth, m.testBit 7 = false by decide) _ q
      simp [Nat.testBit_or,show Nat.testBit 128 7 = true by decide] at z
    simp [ne]

theorem four_failure :
    Cheap (inputs 7) 4 (anf 7 gateD) ∧ topDegree gateD = 4 ∧
    essential 7 gateD = 7 ∧ 2*4-4+2 < essential 7 gateD := by
  obtain ⟨T,p,_,h⟩ := leading_program (n := 7) le_rfl
  have q := (contraction 7 fourth).finrank_range_add_finrank_ker
  rw [kernel_fourth,finrank_bot,add_zero] at q
  have he : essential 7 gateD = 7 := by
    rw [essential,masks_four.2.2.2,q]
    simp [Cube,Word]
  exact ⟨⟨_,le_rfl,T,p,h⟩,masks_four.2.2.1,he,by omega⟩

theorem five_failure :
    Cheap (inputs 9) 5 (anf 9 gateE) ∧ topDegree gateE = 5 ∧
    essential 9 gateE = 8 ∧ 2*5-5+2 < essential 9 gateE := by
  have q := (contraction 9 fifth).finrank_range_add_finrank_ker
  have hn : (Pi.single 7 1 : Cube 9) ≠ 0 := by
    intro h; simpa using congrFun h 7
  rw [kernel_fifth,finrank_span_singleton hn] at q
  have he : essential 9 gateE = 8 := by
    rw [essential,masks_five.2.2.2]
    simp [Cube,Word] at q
    omega
  exact ⟨five_program,masks_five.2.2.1,he,by omega⟩

end RhoFloor.Track82
