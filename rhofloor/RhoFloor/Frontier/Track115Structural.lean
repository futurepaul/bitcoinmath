module
public import RhoFloor.Frontier.Track115Correction
public import RhoFloor.Frontier.Track115Forest

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

theorem exact_structural {f : V → Bit} {s F J H k : ℕ} {P : Prop}
    (h : Compiled f s F J H P) (hard : Disperses f k) (K : ℕ) :
    2*finrank Bit V ≤ s+J+s/oddSize K+2*(k-1+weight (k-1) (K+1)) := by
  obtain ⟨_,_,_,S,t,_,⟨g,deg,eq⟩,c,d⟩ := shared_restriction h K (by simp)
  have le : dim S ≤ k-1+weight (k-1) (K+1) := by
    by_contra! large
    have b := degree_map (degree_shift _ _ deg S.1) S.2.subtype (map_add _)
    obtain ⟨W,u,same⟩ := common_zero (fun _ : Fin 1 => fun x : S.2 => g (x.val+S.1))
      (fun _ => b) k (by rw [one_mul]; exact large)
    obtain ⟨y,hy,ne⟩ := hard S.1 S.2 W u
    apply ne
    rw [eq _ (by simp [pts]),eq _ (anchor S)]
    simpa using same 0 y hy
  have div := (Nat.le_div_iff_mul_le (show 0 < oddSize K by unfold oddSize; omega)).mpr
    (show t * oddSize K ≤ s by rwa [mul_comm])
  simp [dim] at c le
  omega

/-- The projected image of any common flat with the pinned output is
a forbidden flat in the original cube. -/
theorem projected_bound {a k N s K : ℕ} (p : Fin (a+1) → V → Bit)
    (degree : ∀ j, Degree (K+1) (p j))
    (budget : N+a ≤ finrank Bit V+(s+s/oddSize K)/2)
    (π : V →ₗ[Bit] Cube N) (f : Cube N → Bit) (base : Cube N)
    (unique : ∀ x y, (∀ j, p j x = p j 0) → (∀ j, p j y = p j 0) → π x = π y → x = y)
    (output : ∀ x, (∀ j, p j x = p j 0) → f (π x+base) = f base)
    (hard : ∀ U : Submodule Bit (Cube N), finrank Bit U = k → ∃ y ∈ U, f (y+base) ≠ f base) :
    N+a ≤ (s+s/oddSize K)/2+(k-1)+(a+1)*weight (k-1) (K+1) := by
  apply correction_bound p degree budget
  intro U r same
  have rank := correction_rank π U (fun x hx y hy => unique x y
    (fun j => same j x hx) (fun j => same j y hy))
  obtain ⟨_,⟨u,rfl⟩,ne⟩ := hard _ (rank.trans r)
  exact ne (output u (fun j => same j u u.property))

theorem alternating_obstruction (B : V →ₗ[Bit] Dual Bit V) (regular : Function.Injective B)
    (U : Submodule Bit V) (isotropic : ∀ x ∈ U, ∀ y ∈ U, B x y = 0) :
    2*finrank Bit U ≤ finrank Bit V := by
  let f : U →ₗ[Bit] U.dualAnnihilator := (B.comp U.subtype).codRestrict _
    (fun x => (Submodule.mem_dualAnnihilator _).mpr (fun y hy => isotropic x x.property y hy))
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (regular (congrArg Subtype.val e))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

theorem wide_seal (b : ℕ) (large : 2 ≤ b) :
    surcharge 0 b = b-1 ∧ (b+1)+surcharge 0 b = 2*b := by
  unfold surcharge
  omega

theorem rank_tradeoff (s N a c : ℕ)
    (bound : N+a ≤ (s+s/oddSize 3)/2+c) : 5*N+5*a ≤ 3*s+5*c := by
  norm_num [oddSize] at bound
  omega

open Filter

theorem uniform_correction (a k s : ℕ → ℕ)
    (fit : ∀ K : ℕ, 0 < K → ∀ᶠ N : ℕ in atTop,
      N+a N ≤ (s N+s N/oddSize K)/2+(k N-1)+(a N+1)*weight (k N-1) (K+1))
    (small : ∀ K L : ℕ, ∀ᶠ N : ℕ in atTop,
      L*((k N-1)+(a N+1)*weight (k N-1) (K+1)) ≤ N) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, L*(2*N) ≤ L*s N+N := by
  filter_upwards [fit (4*L+1) (by omega),small (4*L+1) (4*L)] with N h g
  by_cases high : 2*N ≤ s N
  · exact (Nat.mul_le_mul_left L high).trans (by omega)
  have t := Nat.div_mul_le_self (s N) (oddSize (4*L+1))
  have step := Nat.mul_le_mul_left (s N/oddSize (4*L+1))
    (show 4*L ≤ oddSize (4*L+1) by unfold oddSize; omega)
  have d : 2*N ≤ s N+s N/oddSize (4*L+1)+
      2*((k N-1)+(a N+1)*weight (k N-1) (4*L+1+1)) := by omega
  nlinarith [Nat.mul_le_mul_left L d]

end
end RhoFloor.Track115
