module

public import RhoFloor.Frontier.Track58BoundaryCertsAndTeleportation

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {V : Type} [AddCommGroup V] {d r A : ℕ}

theorem cube_vanish {f : BoolFn V} (hf : f ∈ RM V d) (y : Fin (d+1) → V) :
    cube (d+1) y f = 0 := by
  change cube d _ (diff _ f) = _
  rw [cube_diff]
  funext x
  rw [diff_apply,hf _ (x + _),hf _ x,sub_self]; rfl

theorem RM_mono {s : ℕ} (h : s ≤ d) : RM V s ≤ RM V d := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    intro f hf y x
    rw [cube_vanish (ih hf)]; rfl

theorem RM_mul {s t : ℕ} {f g : BoolFn V} (hf : f ∈ RM V s) (hg : g ∈ RM V t) :
    f*g ∈ RM V (s+t) := by
  induction s generalizing f g t with
  | zero =>
    rw [zero_add,show f*g = f 0 • g by
      funext x; exact congrArg (fun c => c * g x) (show f x = f 0 from hf Fin.elim0 x)]
    exact smul_mem _ _ hg
  | succ s ih =>
    induction t generalizing g with
    | zero =>
      rw [Nat.add_zero, mul_comm,show g*f = g 0 • f by
        funext x; exact congrArg (fun c => c * f x) (show g x = g 0 from hg Fin.elim0 x)]
      exact smul_mem _ _ hf
    | succ t ih' =>
      rw [Nat.add_succ,rm_succ]
      intro a
      have hd := rm_succ.mp hf a
      have he := rm_succ.mp hg a
      rw [show diff a (f*g) = diff a f * g + f * diff a g + diff a f * diff a g by
        funext x; simp only [diff_apply,Pi.add_apply,Pi.mul_apply]; ring]
      exact add_mem (add_mem (RM_mono (by omega : s+(t+1) ≤ s+1+t) (ih hd hg)) (ih' he))
        (RM_mono (by omega : s+t ≤ s+1+t) (ih hd he))

theorem wire_one (l : List (Gate V)) : (1 : BoolFn V) ∈ wires l := by
  induction l with
  | nil => intro y x; simp [cube]
  | cons _ _ ih => exact mem_sup_left ih

omit [AddCommGroup V] in
theorem product_mono {B D E F : Wires V} (h : B ≤ D) (k : E ≤ F) : B*E ≤ D*F :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h hx) (k hy)

omit [AddCommGroup V] in
theorem one_gate_square (W : Wires V) (h1 : (1 : BoolFn V) ∈ W) (z : BoolFn V) :
    (W ⊔ Bit ∙ z)*(W ⊔ Bit ∙ z) ≤ W*(W ⊔ Bit ∙ z) := by
  rw [Submodule.sup_mul]
  refine sup_le le_rfl ?_
  rw [Submodule.mul_sup]
  refine sup_le ?_ ?_
  · rw [mul_comm]
    exact product_mono le_rfl le_sup_right
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
  have hz : z*z = z := by
    funext i
    rcases bit_cases (z i) with h|h <;> simp [h]
  rw [smul_mul_assoc,mul_smul_comm,hz]
  have h : z ∈ W*(W ⊔ Bit ∙ z) := by
    simpa using Submodule.mul_mem_mul h1 (show z ∈ W ⊔ Bit ∙ z from
      mem_sup_right (mem_span_singleton_self _))
  exact smul_mem _ _ (smul_mem _ _ h)

omit [AddCommGroup V] in
theorem one_gate_products (W : Wires V) (h1 : (1 : BoolFn V) ∈ W)
    {z : BoolFn V} (hz : z ∈ W*W) (k : ℕ) :
    (W ⊔ Bit ∙ z)^(k+1) ≤ W^(k+2) := by
  induction k with
  | zero =>
    rw [pow_one,sq]
    exact sup_le (fun x hx => by simpa using Submodule.mul_mem_mul h1 hx)
      ((span_singleton_le_iff_mem _ _).mpr hz)
  | succ k ih =>
    rw [pow_succ,pow_succ _ k,mul_assoc,pow_succ _ (k+2)]
    refine le_trans (product_mono le_rfl (one_gate_square W h1 z)) ?_
    rw [mul_left_comm,← pow_succ,mul_comm W]
    exact product_mono ih le_rfl

/-- After peeling k newest gates every wire is a sum of products of at
most k+1 older wires. Idempotence saves one factor at each step. -/
theorem peel_products (l : List (Gate V)) (hl : Legal l) (k j : ℕ) :
    wires l ^ (j+1) ≤ wires (l.drop k) ^ (j+k+1) := by
  induction k generalizing l j with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil =>
      simp only [List.drop_nil]
      rw [show j+(k+1)+1 = j+1+(k+1) by omega,pow_add _ (j+1)]
      intro x hx
      have h1 : (1 : BoolFn V) ∈ wires (V := V) [] ^ (k+1) := by
        simpa using (Submodule.pow_mem_pow _ (wire_one (V := V) []) (k+1))
      simpa using Submodule.mul_mem_mul hx h1
    | cons g l =>
      rw [wires,List.drop_succ_cons,show j+(k+1)+1 = (j+1)+k+1 by omega]
      exact (one_gate_products _ (wire_one l) (Submodule.mul_mem_mul hl.2.1 hl.2.2) j).trans
        (ih l hl.1 (j+1))

theorem affine_products (k : ℕ) : RM V 1 ^ k ≤ RM V k := by
  induction k with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,span_singleton_le_iff_mem]
    intro y x; rfl
  | succ k ih =>
    rw [pow_succ,Submodule.mul_le]
    exact fun _ hx _ hy => RM_mul (ih hx) hy

theorem wire_degree (l : List (Gate V)) (hl : Legal l) : wires l ≤ RM V (l.length+1) := by
  have h := peel_products l hl l.length 0
  rw [pow_one,List.drop_length,wires,zero_add] at h
  exact h.trans (affine_products _)

theorem drop_legal (l : List (Gate V)) (hl : Legal l) (k : ℕ) : Legal (l.drop k) := by
  induction k generalizing l with
  | zero => exact hl
  | succ k ih =>
    cases l with
    | nil => exact True.intro
    | cons _ l => exact ih _ hl.1

variable [Fintype V]

theorem top_cost (l : List (Gate V)) (k : ℕ) :
    ∃ D : Wires V, finrank Bit D ≤ k ∧ wires l ≤ wires (l.drop k) ⊔ D := by
  induction k generalizing l with
  | zero => exact ⟨⊥,by simp,by simp⟩
  | succ k ih =>
    cases l with
    | nil => exact ⟨⊥,by simp,by simp⟩
    | cons g l =>
      obtain ⟨D,hd,he⟩ := ih l
      let z := g.1*g.2
      have hz : finrank Bit (Bit ∙ z) ≤ 1 := by
        simpa using finrank_span_le_card (R := Bit) ({z} : Set (BoolFn V))
      refine ⟨D ⊔ Bit ∙ z,(sum_dim _ _).trans (Nat.add_le_add hd hz),?_⟩
      rw [List.drop_succ_cons,← sup_assoc,wires]
      exact sup_le_sup_right he _


/-- The codimension of the low-degree part of the actual wire space. -/
def capacity (W : Wires V) (d : ℕ) :=
  finrank Bit (W ⧸ (RM V (d-1)).submoduleOf W)

theorem capacity_eq (W : Wires V) :
    capacity W d + finrank Bit (W ⊓ RM V (d-1) : Wires V) = finrank Bit W := by
  rw [← ((RM V (d-1)).submoduleOfEquivInf W).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem wireSpace_degreeCapacity_le (C : Circuit V) (hd : 2 ≤ d) :
    capacity (wires C.gates) d ≤ C.mcSize + 2 - d := by
  let k := C.mcSize + 2 - d
  obtain ⟨D,hD,hW⟩ := top_cost C.gates k
  have hl : wires (C.gates.drop k) ≤ RM V (d-1) := by
    refine (wire_degree _ (drop_legal _ C.legal k)).trans (RM_mono ?_)
    rw [List.length_drop]
    unfold k Circuit.mcSize
    omega
  let B := RM V (d-1)
  have hh := finrank_sup_add_finrank_inf_eq (wires C.gates) B
  have he := capacity_eq (d := d) (wires C.gates)
  have h : wires C.gates ⊔ B ≤ B ⊔ D := sup_le
    (hW.trans (sup_le_sup_right hl _)) le_sup_left
  have hi := (finrank_mono h).trans (sum_dim _ _)
  unfold B at hh hi
  change _ ≤ k
  omega

theorem unrestricted_multiOutput_degree_lb (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : O ⊓ RM V (d-1) = ⊥) :
    r + d - 2 ≤ C.mcSize := by
  let B := RM V (d-1)
  have hi := finrank_mono (sup_le ho (show wires C.gates ⊓ B ≤ wires C.gates from inf_le_left))
  have hh := finrank_sup_add_finrank_inf_eq O (wires C.gates ⊓ B)
  have hz : O ⊓ (wires C.gates ⊓ B) = ⊥ :=
    bot_unique ((inf_le_inf_left _ inf_le_right).trans hg.le)
  rw [hz,finrank_bot,add_zero,hrank] at hh
  have he := capacity_eq (d := d) (wires C.gates)
  have hc := wireSpace_degreeCapacity_le C hd
  unfold B at hi hh
  omega

end
end RhoFloor.Track61
