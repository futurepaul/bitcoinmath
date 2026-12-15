module

public import RhoFloor.Frontier.Track74Discount
public import RhoFloor.Frontier.Track74Polar
public import RhoFloor.Frontier.Track74Seeds

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open Module
variable {n s : ℕ}

/-- For an invertible affine output block, the only information needed
for inversion is the contribution of the s opened wires. -/
structure OpenMap (n s : ℕ) where
  A : Cube n ≃ₗ[F] Cube n
  B : Cube s →ₗ[F] Cube n
  c : Cube n
  trace : Cube n → Cube s

def OpenMap.forward (f : OpenMap n s) (x : Cube n) := f.A x + f.B (f.trace x) + f.c

def OpenMap.branch (f : OpenMap n s) (g : Cube s) (y : Cube n) :=
  f.A.symm (y + f.c + f.B g)

theorem OpenMap.affine (f : OpenMap n s) (g : Cube s) : Aff (f.branch g) := by
  intro u
  refine ⟨f.A.symm u,fun x => ?_⟩
  unfold branch
  rw [add_right_comm x u _,add_right_comm _ u _,map_add]

theorem OpenMap.recover (f : OpenMap n s) (x : Cube n) :
    f.branch (f.trace x) (f.forward x) = x := by
  simp [branch,forward]

theorem OpenMap.cover (f : OpenMap n s) (y : Cube n) :
    y ∈ Set.range f.forward ↔ ∃ g, f.forward (f.branch g y) = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, by rw [f.recover]⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,hg⟩

theorem branch_budget (n s : ℕ) :
    Fintype.card (Cube s) < Fintype.card (Cube n) ↔ s < n := by
  rw [cube_size,cube_size,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]

theorem small_space_strict (hn : 3 ≤ n) : finrank F (RM2 n) < 2^n := by
  rw [(polar_dimensions n (0 : Fin 1)).2.2]
  induction hn with
  | refl => decide
  | @step n hn ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right,pow_succ]
    have h : n + 1 < 2^n := by
      induction hn with
      | refl => decide
      | step _ ih' => rw [pow_succ]; omega
    change n + n.choose 2 + (n+1) + 1 < 2^n * 2
    omega

/-- The singleton property fails every fixed exponential density threshold
2^(-k*n) at sufficiently large lengths. -/
theorem singleton_density (k : ℕ) (hn : 16 ≤ n) (hk : k ≤ n) (p : Table n) :
    ({p} : Finset (Table n)).card * 2^(k*n) < Fintype.card (Table n) := by
  rw [card_singleton,one_mul]
  unfold Table
  rw [Fintype.card_fun,cube_size,ZMod.card]
  apply Nat.pow_lt_pow_right (by decide)
  have ht : n*n < n^4 := by
    rw [← sq]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  exact (Nat.mul_le_mul_right _ hk).trans_lt (ht.trans_le (fourth_le_exp hn))

theorem singleton_useful (d : ℕ) (W : ℕ → ℕ) (L : Language) (h : L ∉ Unlimited d W) :
    ∀ N, ∃ n ≥ N, ∀ C : Top n d (W n), C.eval ∉ ({L n} : Finset (Table n)) := by
  intro N
  by_contra! hn
  apply h
  refine ⟨N,fun n hN => ?_⟩
  obtain ⟨C,hc⟩ := hn n hN
  exact ⟨C,mem_singleton.mp hc⟩

/-- The two targets are already separated if the source classes contain
conjunction. No succinct-verifier hypothesis is needed for this route. -/
theorem membership_bridge (ENP NEXP : Set Language) (he : conjunction ∈ ENP)
    (hn : conjunction ∈ NEXP) (d : ℕ) :
    (¬ ENP ⊆ Unlimited 1 widthOne) ∧ (¬ NEXP ⊆ PolynomialMC d (widthDeep d)) :=
  ⟨fun h => (direct_separation d).1 (h he),fun h => (direct_separation d).2 (h hn)⟩

end RhoFloor.Track74
