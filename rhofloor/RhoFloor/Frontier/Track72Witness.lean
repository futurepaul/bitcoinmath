module

public import RhoFloor.Frontier.Track72Normalize
public import RhoFloor.Frontier.Track72Collapse

/-! Exact batch costs, including padded batches, and concrete strict inequalities. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

/-- Unused input rows in the final group are zero. -/
theorem padded (F : Cube n → Cube m) (h : k ≤ b*2^n) :
    Cost (inputs (k*n)) (aff (coords (copies k F))) (b * gates n m) := by
  let groupRows := fun i l => rows k n (2^n*i+l)
  have r (l : ℕ) : Seen id (rows k n l) (inputs (k*n)) := by
    by_cases hl : l < k
    · exact inputs_ready _ hl
    intro i
    simp only [rows,dite_eq_right hl]
    exact zero_mem _
  have run : Build (inputs (k*n)) (b*gates n m)
      (fun T => ∀ i < b, Ready F (2^n) (groupRows i) T) := by
    apply many _ _ _ (fun i => Ready F (2^n) (groupRows i))
    · exact fun _ _ _ l a => a.up l
    exact fun i _ P hp => lookup F _ ((aff_one _).trans hp) (fun j _ => (r _).up hp)
  obtain ⟨P,p,hp⟩ := run
  apply copies_cost
  refine ⟨_,p,fun i hi => ?_⟩
  have pos : 0 < 2^n := by positivity
  have good := hp (i/2^n) ((Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_le h)) (i%2^n)
    (Nat.mod_lt _ pos)
  simpa only [groupRows,Nat.div_add_mod] using good

def groups (n k : ℕ) := (k-1)/2^n+1

theorem any_power (F : Cube n → Cube m) (r : ℕ) :
    Cost (inputs (2^r*n)) (aff (coords (copies (2^r) F))) (groups n (2^r)*gates n m) := by
  apply padded
  unfold groups
  rw [mul_comm]
  have := Nat.lt_mul_div_succ (2^r-1) (by positivity : 0 < 2^n)
  omega

theorem clean_power (F : Equiv.Perm (Cube n)) (r : ℕ) :
    ∃ C : CleanToffoliCircuit (2^r*n), C.computes (permCopies (2^r) F) ∧
      C.toffolis ≤ 4*(groups n (2^r)*gates n n) := by
  obtain ⟨C,hc,ht⟩ := cleanup (F := permCopies (2^r) F) (any_power F r) (any_power F.symm r)
  exact ⟨C,hc,by omega⟩

theorem simple_debit :
    gates 2 1 = 100 ∧ gates 3 1 = 390 ∧ gates 2 2 = 130 := by decide

theorem scalar_witness27 :
    ∃ f : Cube 27 → B, amort (costAt f) ≤ 22551/2 ∧
      (22551/2 : ℝ) < 11560 ∧ 11560 ≤ MC₁ f := by
  obtain ⟨f,hf⟩ := normalized27
  refine ⟨f,(scalar_ceiling f).trans ?_,by norm_num,hf⟩
  norm_num [poly,cubic4]

theorem scalar_witness40 :
    ∃ f : Cube 40 → B, amort (costAt f) ≤ 35033 ∧ (35033 : ℝ) < 1048538 ∧
      1048538 ≤ MC₁ f := by
  obtain ⟨f,hf⟩ := normalized40
  refine ⟨f,(scalar_ceiling f).trans ?_,by norm_num,hf⟩
  norm_num [poly,cubic4]

theorem clean_witness28 :
    ∃ F : Equiv.Perm (Cube 28), amort (cleanAt F) ≤ 76832 ∧
      (76832 : ℝ) < 84398 ∧ 84398 ≤ Tclean F := by
  obtain ⟨F,hF⟩ := clean28
  refine ⟨F,(clean_ceiling F).trans ?_,by norm_num,hF⟩
  norm_num [reversible]

theorem clean_witness40 :
    ∃ F : Equiv.Perm (Cube 40), amort (cleanAt F) ≤ 213920 ∧
      (213920 : ℝ) < 6511034 ∧ 6511034 ≤ Tclean F := by
  obtain ⟨F,hF⟩ := clean40
  refine ⟨F,(clean_ceiling F).trans ?_,by norm_num,hF⟩
  norm_num [reversible]

end RhoFloor.Track72
