module

public import RhoFloor.Frontier.Track87LP

@[expose] public section
noncomputable section
namespace RhoFloor.Track87

def term (x : ℕ → ℝ) (r : ℕ) := ((r/256%32 : ℕ) : ℝ)*x (r%256)

def rowHolds (x : ℕ → ℝ) (r : ℕ) :=
  term x r + term x (r/8192) ≤
    term x (r/67108864) + term x (r/549755813888) + ((r/4503599627370496 : ℕ) : ℝ)

def feasible (x : ℕ → ℝ) := ∀ r ∈ lpRows, rowHolds x r

def primal (i : ℕ) : ℝ := score i / 256

theorem primal_feasible : feasible primal := by
  intro r hr
  have h := of_decide_eq_true (List.all_eq_true.mp primal_check.2 r hr)
  have hh : (termNat r : ℝ) + termNat (r/8192) ≤
      termNat (r/67108864) + (termNat (r/549755813888) : ℝ) + ((r/4503599627370496 : ℕ) : ℝ)*256 := by
    exact_mod_cast h
  have he (a) : term primal a = termNat a / (256:ℝ) := by
    simp [term,termNat,primal,mul_div_assoc]
  unfold rowHolds
  simp only [he]
  linarith

theorem heawood_dual (x : ℕ → ℝ)
    (h₁ : x 21 + x 86 ≤ x 46 + x 48)
    (h₂ : 4*x 0 + x 48 ≤ 2*x 15)
    (h₃ : x 86 + x 126 ≤ x 109 + x 125)
    (h₄ : 4*x 0 + x 27 ≤ x 1 + x 6)
    (h₅ : x 6 + x 46 ≤ 2*x 21)
    (h₆ : 28*x 0 ≤ x 27)
    (h₇ : x 46 + x 125 ≤ 2*x 86)
    (h₈ : x 145 ≤ 28*x 0)
    (h₉ : x 11 + 4*x 15 ≤ x 145 + 12)
    (h₁₀ : 28*x 0 ≤ x 131)
    (h₁₁ : x 109 + x 131 ≤ 2*x 126)
    (h₁₂ : x 48 + x 109 ≤ 2*x 86)
    (h₁₃ : x 1 + x 15 ≤ 2*x 11)
    (h₁₄ : 14*x 1 ≤ x 145 + 21) : x 0 ≤ 9/32 := by
  linear_combination h₁/16 + 3*h₂/64 + h₃/32 + h₄/32 + h₅/32 + h₆/32 + h₇/32 +
    5*h₈/224 + h₉/48 + h₁₀/64 + h₁₁/64 + h₁₂/64 + h₁₃/96 + h₁₄/672

theorem lp_ceiling (x : ℕ → ℝ) (h : feasible x) : x 0 ≤ 9/32 := by
  have rows (r : ℕ) (hr : r ∈ dualRows) : rowHolds x r :=
    h r (List.mem_append_left _ hr)
  have h1 := rows 167146037100821 (by decide +kernel)
  have h2 := rows 35368862720 (by decide +kernel)
  have h3 := rows 209481462956374 (by decide +kernel)
  have h4 := rows 144053272536064 (by decide +kernel)
  have h5 := rows 35771498758 (by decide +kernel)
  have h6 := rows 18991815680 (by decide +kernel)
  have h7 := rows 40134222126 (by decide +kernel)
  have h8 := rows 481036337553 (by decide +kernel)
  have h9 := rows 54043222447612171 (by decide +kernel)
  have h10 := rows 25971137536 (by decide +kernel)
  have h11 := rows 42818625901 (by decide +kernel)
  have h12 := rows 40134091056 (by decide +kernel)
  have h13 := rows 35100156161 (by decide +kernel)
  have h14 := rows 94575619085438465 (by decide +kernel)
  norm_num [rowHolds,term] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact heawood_dual x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

theorem heawood_optimum :
    IsGreatest {b : ℝ | ∃ x, feasible x ∧ x 0 = b} (9/32) ∧
    primal 0 = 9/32 ∧ primal 145 = 63/8 ∧ primal 1 = 33/16 ∧
    primal 11 = 25/8 ∧ primal 15 = 67/16 ∧
    (1/48:ℝ)*12 + (1/672:ℝ)*21 = 9/32 ∧ (9/32:ℝ) < 1/3 := by
  have p0 : primal 0 = 9/32 := by rw [primal,show score 0 = 72 by decide +kernel]; norm_num
  refine ⟨⟨⟨_,primal_feasible,p0⟩,?_⟩,p0,?_⟩
  · rintro _ ⟨x,h,rfl⟩; exact lp_ceiling x h
  norm_num [primal,show score 145 = 2016 by decide +kernel,show score 1 = 528 by decide +kernel,
    show score 11 = 800 by decide +kernel,show score 15 = 1072 by decide +kernel]

def incidence (i j : ℕ) : Bool :=
  let a := (i+1) &&& (j+1)
  a == 0 || a == 3 || a == 5 || a == 6

def heawoodPairs (edge : Bool) := ((List.range 7).flatMap fun i =>
  (List.range 7).map fun j => (i,j)).filter (fun ij => incidence ij.1 ij.2 == edge)

def heawoodCut (edge : Bool) (s : ℕ) := (heawoodPairs edge).countP fun ij =>
  s.testBit ij.1 != s.testBit (7+ij.2)

def cutBand (j : ℕ) := (List.range 512).all fun i =>
  let s := 512*j+i
  decide (heawoodCut false s ≤ 3*heawoodCut true s)

theorem heawood_graph :
    (heawoodPairs true).length = 21 ∧ (heawoodPairs false).length = 28 ∧
    ((heawoodPairs false).all fun ij => (List.range 7).any fun j =>
      (List.range 7).any fun i => incidence ij.1 j && incidence i j && incidence i ij.2) = true ∧
    heawoodCut true 1419 = 6 ∧ heawoodCut false 1419 = 18 := by decide +kernel

end RhoFloor.Track87
