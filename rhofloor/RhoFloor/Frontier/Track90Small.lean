module

public import RhoFloor.Frontier.Track90Quotient

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {X : Type} {n s : ℕ}

def triple (p : X → Cube 3) := coords p 0 * coords p 1 * coords p 2

def readyThree (p : X → Cube 3) (P : Space X) : Prop :=
  1 ≤ P ∧ (∀ i, coords p i ∈ P) ∧
    coords p 0 * coords p 1 ∈ P ∧ coords p 0 * coords p 2 ∈ P ∧ coords p 1 * coords p 2 ∈ P

theorem interpolate_three (p : X → Cube 3) {P : Space X} (h : readyThree p P) (f : Signal 3)
    (hf : ∑ x, f x = 0 ∨ triple p ∈ P) : f ∘ p ∈ P := by
  obtain ⟨ho,hp,hab,hac,hbc⟩ := h
  let g (y : Cube 3) (x : X) : B := (if p x = y then 1 else 0) + triple p x
  have hg (y : Cube 3) : g y ∈ P := by
    let a := 1 + y 0
    let b := 1 + y 1
    let c := 1 + y 2
    have e : g y = (a*b*c) • (1 : Word X) + (b*c) • coords p 0 + (a*c) • coords p 1 +
        (a*b) • coords p 2 + c • (coords p 0 * coords p 1) + b • (coords p 0 * coords p 2) +
        a • (coords p 1 * coords p 2) := by
      have test : ∀ z y : Cube 3,
          (if z = y then (1 : B) else 0) + z 0 * z 1 * z 2 =
          (1+y 0)*(1+y 1)*(1+y 2) + ((1+y 1)*(1+y 2))*z 0 + ((1+y 0)*(1+y 2))*z 1 +
          ((1+y 0)*(1+y 1))*z 2 + (1+y 2)*(z 0*z 1) + (1+y 1)*(z 0*z 2) +
          (1+y 0)*(z 1*z 2) := by decide +kernel
      ext x
      simpa only [a,b,c,triple,coords,Pi.mul_apply,g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using test (p x) y
    rw [e]
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (smul_mem _ _ (one_le.mp ho)) (smul_mem _ _ (hp _))) (smul_mem _ _ (hp _)))
        (smul_mem _ _ (hp _))) (smul_mem _ _ hab)) (smul_mem _ _ hac)) (smul_mem _ _ hbc)
  have eq : f ∘ p = (∑ y, f y • g y) + (∑ y, f y) • triple p := by
    ext x
    simp [g,mul_add,sum_add_distrib,← sum_mul,add_assoc]
  rw [eq]
  apply add_mem (sum_mem fun y _ => smul_mem _ _ (hg y))
  rcases hf with hf|hf
  · simp [hf]
  exact smul_mem _ _ hf

theorem prepare_three (p : X → Cube 3) (S : Space X) (ho : 1 ≤ S)
    (hp : ∀ i, coords p i ∈ S) :
    ∃ P, Program S 3 P ∧ readyThree p P := by
  have h₁ := Program.gate .start (hp 0) (hp 1)
  have h₂ := h₁.gate (h₁.le (hp 0)) (h₁.le (hp 2))
  have h₃ := h₂.gate (h₂.le (hp 1)) (h₂.le (hp 2))
  exact ⟨_,h₃,ho.trans h₃.le,fun i => h₃.le (hp i),mem_sup_left (mem_sup_left (new_mem _ _)),
    mem_sup_left (new_mem _ _),new_mem _ _⟩

theorem pad_observations [Fintype X] (V : Space X) (h : dim V ≤ n) :
    ∃ p : X → Cube n, (∀ i, coords p i ∈ V) ∧ seenBy (observes V) ≤ seenBy p := by
  let p := fun (x : X) (i : Fin n) => if hi : i.val < dim V then observes V x ⟨i,hi⟩ else 0
  refine ⟨p,?_,?_⟩
  · intro i
    by_cases hi : i.val < dim V
    · have he : coords p i = basisRows V ⟨i,hi⟩ := by ext; simp [p,coords,hi,observes]
      rw [he]; exact (finBasis B V _).property
    have he : coords p i = 0 := by ext; simp [p,coords,hi]
    rw [he]; exact zero_mem _
  intro w hw x y he
  apply hw
  ext i
  simpa [p,i.isLt] using congrFun he (Fin.castLE h i)

theorem small_support [Fintype X] {V S : Space X} (ho : 1 ≤ S) (hv : V ≤ S) :
    (dim V ≤ 1 → seenBy (observes V) ≤ S) ∧
    (dim V ≤ 3 → Cost S (S ⊔ seenBy (observes V)) 4) := by
  constructor
  · intro hd
    obtain ⟨p,hp,he⟩ := pad_observations V hd
    intro w hw
    obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff w).mp (he hw)
    have hh : f ∘ p = f 0 • (1 : Word X) + (f 1 + f 0) • coords p 0 := by
      have test : ∀ z : Cube 1, z = 0 ∨ z = 1 := by decide +kernel
      ext x
      rcases test (p x) with e|e <;> simp [coords,e,add_comm,← add_assoc]
    rw [hh]
    exact add_mem (smul_mem _ _ (one_le.mp ho)) (smul_mem _ _ (hv (hp 0)))
  intro hd
  obtain ⟨p,hp,he⟩ := pad_observations V hd
  obtain ⟨P,hg,hr⟩ := prepare_three p S ho (fun i => hv (hp i))
  have h := hg.gate hr.2.2.1 (hr.2.1 2)
  refine ⟨_,h,sup_le h.le ?_⟩
  intro w hw
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff w).mp (he hw)
  exact interpolate_three p ⟨ho.trans h.le,fun i => h.le (hv (hp i)),mem_sup_left hr.2.2.1,
    mem_sup_left hr.2.2.2.1,mem_sup_left hr.2.2.2.2⟩ f (.inr (new_mem _ _))

theorem inverse_cost {F : Equiv.Perm (Cube n)} (h : Cost (outputs F) (inputs n) s) :
    MC F.symm ≤ s := by
  classical
  apply Nat.find_min' (cost_exists _)
  have hf : F ∘ F.symm = id := funext F.apply_symm_apply
  simpa [hf] using h.pull F.symm

theorem best_trace (F : Equiv.Perm (Cube n)) :
    ∃ (u : Network n (MC F)) (W U : Space (Cube n)), traceOK u W ∧
      directSpan u W U ∧ dim W = dim (outputs F) + MC F ∧ outputs F ≤ W ∧ inputs n ≤ W := by
  classical
  obtain ⟨W,hp,hy⟩ := MC_spec F
  obtain ⟨u,U,ht,hu⟩ := extract_network hp
  obtain ⟨j,hj,hd⟩ := hp.compact
  have hle : MC F ≤ j := Nat.find_min' (cost_exists _) (show Cost _ _ j from ⟨_,hj,hy⟩)
  have he : dim (outputs F) = dim (inputs n) :=
    (aff_dim F.surjective).trans (aff_dim Function.surjective_id).symm
  have := hp.cost
  exact ⟨u,W,U,ht,hu,by omega,hy,hp.le⟩

theorem inverse_alternative (F : Equiv.Perm (Cube n)) :
    MC F.symm ≤ MC F ∨ ∃ V : Space (Cube n), V ≤ lin (coords F) ∧ dim V < 2 * MC F ∧
      inputs n ≤ outputs F ⊔ seenBy (observes V) := by
  obtain ⟨u,W,U,ht,hu,hd,hy,hx⟩ := best_trace F
  rcases hu.2.1.eq_or_lt with h|h
  · obtain ⟨_,_,P,hp,hw⟩ := acyclic_inverse ht hy (independent_pairs hu h) hd
    exact .inl (inverse_cost ⟨_,hp,hx.trans hw⟩)
  have hf : lin (coords F) ≤ linearInputs n ⊔ seenBy (observes U) :=
    le_trans (show lin (coords F) ≤ outputs F from le_sup_right)
      (hy.trans (hu.2.2.2.1.trans (sup_le_sup_left (sup_le (seen_one _) hu.2.2.2.2) _)))
  obtain ⟨V,hv,he,_,hi⟩ := common_quotient F U hu.1 hf
  exact .inr ⟨V,hv,by omega,hi⟩

theorem two_gate_inverse (F : Equiv.Perm (Cube n)) (hs : MC F ≤ 2) :
    MC F.symm ≤ 2 * MC F := by
  rcases inverse_alternative F with h|⟨V,hv,hd,hi⟩
  · omega
  obtain ⟨ha,hb⟩ := small_support (aff_one (coords F)) (hv.trans le_sup_right)
  by_cases he : MC F = 2
  · obtain ⟨P,hp,h⟩ := hb (by omega)
    have := inverse_cost (F := F) (s := 4) ⟨P,hp,hi.trans h⟩
    omega
  have := inverse_cost (F := F) (s := 0) ⟨_,.start,hi.trans (sup_le le_rfl (ha (by omega)))⟩
  omega

end RhoFloor.Track90
