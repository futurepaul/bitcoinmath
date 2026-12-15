module

public import RhoFloor.Frontier.Track72Parallel
public import RhoFloor.Frontier.Track72Spectrum
public import Mathlib.Analysis.Subadditive

/-! Fekete limits and the single-copy comparison. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

open Filter
open scoped Topology

theorem rate_limit (c : ℕ → ℕ) (h : ∀ i j, c (i+j) ≤ c i + c j) :
    Tendsto (fun k : ℕ => (c k : ℝ) / k) atTop (𝓝 (amort c)) := by
  have sub : Subadditive (fun i => (c i : ℝ)) := fun i j => by dsimp; exact_mod_cast h i j
  have eq : sub.lim = amort c := by
    rw [Subadditive.lim,Set.image_eq_range]
    rfl
  rw [← eq]
  apply sub.tendsto_lim
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  positivity

theorem scalar_limit (f : Cube n → B) :
    Tendsto (fun k : ℕ => (costAt f k : ℝ) / k) atTop (𝓝 (amort (costAt f))) :=
  rate_limit _ (mc_subadd (scalar f))

theorem clean_limit (F : Equiv.Perm (Cube n)) :
    Tendsto (fun k : ℕ => (cleanAt F k : ℝ) / k) atTop (𝓝 (amort (cleanAt F))) :=
  rate_limit _ (clean_subadd F)

def oneBank (n s : ℕ) : Wires n s ⊕ Empty ≃ Wires (1*n) s :=
  (Equiv.sumEmpty _ _).trans
    (((Equiv.uniqueProd (Fin n) (Fin 1)).symm.trans finProdFinEquiv).sumCongr (Equiv.refl _))

def singleInput (x : Cube (1*n)) := splitBlocks 1 n x 0

theorem one_clean (F : Cube n → Cube n) (s : ℕ) :
    embedReg (oneBank n s) (restrictReg singleInput (clean F)) 0 = clean (copies 1 F) := by
  funext i x
  obtain ⟨(a|a)|a,rfl⟩ := (oneBank n s).surjective i
  · simp only [embedReg,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    exact (block_eval F x 0 a).symm
  · simp only [embedReg,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  exact a.elim

theorem clean_one (F : Equiv.Perm (Cube n)) : cleanAt F 1 ≤ Tclean F := by
  classical
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  have p := C.trace
  rw [show C.result = _ from hc] at p
  obtain ⟨_,⟨q⟩⟩ := p.restrict singleInput
  have g := enlarge_path (oneBank n C.scratch) 0 q
  rw [one_clean,one_clean,copies_id] at g
  obtain ⟨A,ha,hle,_⟩ := from_clean g
  exact (Nat.find_min' (clean_exists (permCopies 1 F)) ⟨A,ha,rfl⟩).trans (hle.trans ht.le)

theorem clean_min (F : Equiv.Perm (Cube n)) :
    amort (cleanAt F) ≤ min (Tclean F : ℝ) (reversible n : ℝ) := by
  apply le_min _ (clean_ceiling F)
  have h : amort (cleanAt F) ≤ cleanAt F 1 := by
    simpa using rate_le (cleanAt F) (k := 1) (by decide)
  exact h.trans (by exact_mod_cast clean_one F)

theorem composition_limit (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ha : ∀ k, 0 ≤ a k) (start : a 0 = 0)
    (step : ∀ k, a (k+1) ≤ a 1 + n*a k) {L : ℝ}
    (lim : Tendsto (fun k => a k ^ ((k : ℝ)⁻¹)) atTop (𝓝 L)) : L ≤ n :=
  lim.limsup_eq.symm.le.trans (composition_ceiling a n hn ha start step)

theorem no_exp_subadditivity :
    ¬ ∀ i j, (2 : ℕ)^costAt (@conjunction 2) (i+j) ≤
      2^costAt (@conjunction 2) i + 2^costAt (@conjunction 2) j := by
  intro h
  have h₂ := h 2 1
  simp only [and_direct_sum] at h₂
  exact (by decide : ¬ (2 : ℕ)^((2+1)*(2-1)) ≤ 2^(2*(2-1)) + 2^(1*(2-1))) h₂

end RhoFloor.Track72
