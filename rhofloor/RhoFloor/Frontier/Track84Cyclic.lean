module

public import RhoFloor.Frontier.Track84Witness

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

variable {I J C : Type} {m k : ℕ}

theorem rectangles [Fintype I] [Fintype J] [Nonempty J] [DecidableEq J]
    {P : Space (Word I)} (p : Program (vars I) k P)
    (u v w z : J → Word I) (he : ∀ j, u j + v j = w j + z j)
    (hf : ∀ i, ∃ f ∈ P, ∀ j, f (u j) + f (v j) + (f (w j) + f (z j)) =
      if j = i then 1 else 0) : Fintype.card J ≤ k := by
  classical
  let D : Word (Word I) →ₗ[B] Word J := LinearMap.funLeft B B u + LinearMap.funLeft B B v +
    (LinearMap.funLeft B B w + LinearMap.funLeft B B z)
  apply detector (d := 0) (aff_one _) p D _ hf
  rw [zero_add,pow_one]
  have hl : vars I ≤ D.ker := by
    apply aff_le
    · rw [Submodule.one_le,LinearMap.mem_ker]
      change (1 : Word J) + 1 + (1 + 1) = 0
      simp
    intro i
    rw [LinearMap.mem_ker]
    funext j
    change u j i + v j i + (w j i + z j i) = 0
    rw [show u j i + v j i = _ from congrFun (he j) i]
    exact twice _
  exact fun _ h => hl h

variable [NeZero m]

theorem cycle_forward [Fintype C] {μ : Word C → Cube m} (h : Computes (cycleMap μ) k)
    (hn : ∀ i, ∃ a b, μ a i + μ b i = 1) : m ≤ k := by
  classical
  choose a b he using hn
  let e (i : Fin m) : Cube m := Pi.single (i+1) 1
  let z (f : Fin m → Word C) (x : Fin m → Cube m) (i : Fin m) : PairBits C m :=
    Sum.elim (f i) (x i)
  obtain ⟨P,p,hp⟩ := h
  rw [← Fintype.card_fin m]
  refine rectangles p (z a 0) (z a e) (z b 0) (z b e) ?_ ?_
  · intro j
    ext (i|i) <;> simp [z]
  intro i
  refine ⟨_,hp (aff_mem _ (Sum.inr i)),fun j => ?_⟩
  have eq : ∀ l u v : B, (l + u) + (l + v) = u + v := by decide
  simp only [coords,cycleMap,z,dataBit,Sum.elim_inr,Pi.zero_apply,
    mul_zero,zero_add,eq,← add_mul]
  by_cases hij : j = i
  · subst j; simp [e]; exact he i
  simp [e,hij,Ne.symm hij]

omit [NeZero m] in
theorem pin_aff (b i : Fin m) (s : Finset (Fin m)) (j : Fin m) :
    coords (pin b i s) j ∈ vars _ := by
  unfold coords pin
  by_cases h : j = b ∨ distance b i < distance b j
  · simp only [ite_eq_left h]; exact zero_mem _
  simp only [ite_eq_right h]
  by_cases hj : j ∈ s
  · simp only [dite_eq_left hj]; exact aff_mem (coords (id : Word (Option ↥s) → _)) (some ⟨j,hj⟩)
  simp only [dite_eq_right hj]
  exact one_le.mp (aff_one _)

def cyclic (m : ℕ) [NeZero m] := cycleMap (id : Cube m → Cube m)

theorem cyclic_exact (hm : 2 ≤ m) :
    Exact (cyclic m) m ∧ SectionOf (cyclic m) (twoPass id) ∧
    Computes (twoPass (id : Cube m → Cube m)) (2*m-2) ∧
    ∀ G, SectionOf (cyclic m) G → ∀ j, Computes G j → 2*m-2 ≤ j := by
  have h : Computes (id : Cube m → Cube m) 0 := ⟨_,.start,le_rfl⟩
  obtain ⟨hf,hg⟩ := cycle_cost h
  rw [zero_add] at hf hg
  refine ⟨⟨hf,fun _ hk => cycle_forward hk (fun _ => ⟨0,1,zero_add _⟩)⟩,
    twoPass_section _,hg,?_⟩
  intro G hG j hj
  let b (i : Fin m) := i-1
  let s (i : Fin m) := univ.erase (b i)
  have hb (i) : distance (b i) i = m-1 := by
    rw [distance,show b i-i = (0 : Fin m) - 1 by unfold b; ring,Fin.val_sub,
      Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),add_zero,Nat.mod_eq_of_lt (by omega)]
  have hne (i) : i ≠ b i := mt (dist_zero _ _).mpr (by rw [hb]; omega)
  have hl := cycle_lower (d := m-2) (μ := id) hG hj id b Function.injective_id s
    (fun i => mem_erase.mpr ⟨hne i,mem_univ _⟩)
    (fun i => by simp [s]; omega)
    (fun i l h => ⟨(mem_erase.mp h).1,by
      change distance (b i) l ≤ distance (b i) i
      rw [hb]; exact Nat.le_sub_one_of_lt (b i-l).isLt⟩)
    (fun i => pin (b i) i (s i)) (fun i => pin_aff (b i) i (s i)) (fun _ _ => rfl)
  rw [Fintype.card_fin] at hl
  omega

end RhoFloor.Track84
