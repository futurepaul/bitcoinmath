module

public import RhoFloor.Frontier.Track61Teleportation

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {V : Type} [AddCommGroup V] [Module Bit V]

def linearPart (f : BoolFn V) (h : f ∈ RM V 1) : Dual Bit V where
  toFun x := f x - f 0
  map_add' x y := by
    have hh : f (x+y) - f x = f y - f 0 := by simpa [cube] using h (fun _ => y) x
    rw [← hh]; abel
  map_smul' c x := by rcases bit_cases c with rfl|rfl <;> simp

theorem affine_dim [FiniteDimensional Bit V] :
    finrank Bit (RM V 1) = finrank Bit V + 1 := by
  let L : RM V 1 →ₗ[Bit] Dual Bit V × Bit := {
    toFun f := (linearPart f f.property, f.val 0)
    map_add' f g := by
      refine Prod.ext ?_ rfl
      ext x
      simp [linearPart,add_sub_add_comm]
    map_smul' c f := by
      refine Prod.ext ?_ rfl
      ext x
      simp [linearPart,mul_sub] }
  have hb : Function.Bijective L := by
    constructor
    · intro x y h
      have h0 : x.val 0 = y.val 0 := congrArg Prod.snd h
      apply Subtype.ext
      funext a
      have ha : x.val a - x.val 0 = y.val a - y.val 0 := DFunLike.congr_fun (congrArg Prod.fst h) a
      rw [h0] at ha
      exact sub_left_inj.mp ha
    · rintro ⟨l,c⟩
      refine ⟨⟨fun x => l x + c,?_⟩,?_⟩
      · intro y x
        simp [cube]
      · apply Prod.ext
        · ext x; simp [L,linearPart]
        · simp [L]
  rw [(LinearEquiv.ofBijective L hb).finrank_eq,Module.finrank_prod,
    Subspace.dual_finrank_eq,Module.finrank_self]

variable {n t w : ℕ}
abbrev Reg (n : ℕ) := Wires (Cube n)

/-- Registers are represented up to free invertible affine layers.
A protected bank A stores a basis modulo 1. One additional physical target
changes from z to z + u*v. Both controls are affine reads of the bank.
The last index records the span of all values ever live. -/
inductive Run (w : ℕ) : Reg n → Reg n → ℕ → Reg n → Prop
  | free {A : Reg n} (ha : finrank Bit A ≤ w+1) : Run w A A 0 A
  | gate (A : Reg n) (u v z : BoolFn (Cube n))
      (h1 : 1 ∈ A) (hu : u ∈ A) (hv : v ∈ A) (ha : finrank Bit A ≤ w) :
      Run w (A ⊔ Bit ∙ z) (A ⊔ Bit ∙ (z + u*v)) 1
        ((A ⊔ Bit ∙ z) ⊔ (A ⊔ Bit ∙ (z + u*v)))
  | seq {A B C H K : Reg n} {i j : ℕ} :
      Run w A B i H → Run w B C j K → Run w A C (i+j) (H ⊔ K)

variable {A B H : Reg n}

private theorem plus_one (A : Reg n) (z : BoolFn (Cube n)) :
    finrank Bit (A ⊔ Bit ∙ z : Reg n) ≤ finrank Bit A + 1 := by
  have h := finrank_span_le_card (R := Bit) ({z} : Set (BoolFn (Cube n)))
  simp at h
  exact (sum_dim _ _).trans (Nat.add_le_add_left h _)

theorem Run.reverse (h : Run w A B t H) : Run w B A t H := by
  induction h with
  | free ha => exact .free ha
  | gate D u v z h1 hu hv ha =>
    have he : z + u*v + u*v = z := by funext x; simp [add_assoc]
    rw [sup_comm (D ⊔ Bit ∙ z) (D ⊔ Bit ∙ (z+u*v))]
    simpa only [he] using Run.gate D u v (z + u*v) h1 hu hv ha
  | seq _ _ h k => rw [add_comm,sup_comm]; exact .seq k h

theorem Run.bounds (h : Run w A B t H) :
    A ≤ H ∧ B ≤ H ∧ finrank Bit H ≤ finrank Bit A + t ∧
      finrank Bit H ≤ finrank Bit B + t := by
  induction h with
  | free _ => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | gate D u v z _ _ _ _ =>
    have he (x y : BoolFn (Cube n)) :
        finrank Bit ((D ⊔ Bit ∙ x) ⊔ (D ⊔ Bit ∙ y) : Reg n) ≤
          finrank Bit (D ⊔ Bit ∙ x : Reg n) + 1 := by
      rw [← sup_assoc,sup_eq_left.mpr (show D ≤ D ⊔ Bit ∙ x from le_sup_left)]
      exact plus_one _ _
    exact ⟨le_sup_left,le_sup_right,he _ _,by rw [sup_comm]; exact he _ _⟩
  | @seq A B C H K i j _ _ h k =>
    have h₁ := finrank_mono (le_inf h.2.1 k.1)
    have h₂ := finrank_sup_add_finrank_inf_eq H K
    exact ⟨h.1.trans le_sup_left,k.2.1.trans le_sup_right,by omega,by omega⟩

/-- The rank inequality is inherited by both halves of every cut.
At a gate, its protected bank lies in the intersection of the endpoints. -/
theorem Run.resize (h : Run w A B t H) (r : ℕ)
    (hb : finrank Bit A + finrank Bit B + t ≤ r+1 + finrank Bit H) :
    Run r A B t H := by
  induction h with
  | free _ => exact .free (by omega)
  | gate D u v z h1 hu hv _ =>
    refine .gate _ _ _ _ h1 hu hv ?_
    have hi := finrank_mono (show D ≤ (D ⊔ Bit ∙ z) ⊓ (D ⊔ Bit ∙ (z+u*v)) from
      le_inf le_sup_left le_sup_left)
    have hh := finrank_sup_add_finrank_inf_eq (D ⊔ Bit ∙ z) (D ⊔ Bit ∙ (z+u*v))
    omega
  | @seq A B C H K i j f g ih ig =>
    have hi := finrank_mono (le_inf f.bounds.2.1 g.bounds.1)
    have hh := finrank_sup_add_finrank_inf_eq H K
    have hf := f.bounds.2.2.1
    have hg := g.bounds.2.2.2
    exact .seq (ih (by omega)) (ig (by omega))

def readBack (F : Perm (Cube n)) : BoolFn (Cube n) ≃ₗ[Bit] BoolFn (Cube n) :=
  LinearEquiv.funCongrLeft Bit Bit F

abbrev input (n : ℕ) := RM (Cube n) 1
def output (F : Perm (Cube n)) := (input n).map (readBack F).toLinearMap

theorem input_rank (n : ℕ) : finrank Bit (input n) = n+1 := by
  simp [input,affine_dim,Cube]

theorem output_rank (F : Perm (Cube n)) : finrank Bit (output F) = n+1 :=
  ((input n).equivMapOfInjective _ (readBack F).injective).finrank_eq.symm.trans (input_rank n)

/-- Both endpoints use the standard data register with all spare bits zero. -/
def Clean (F : Perm (Cube n)) (a t : ℕ) (H : Reg n) :=
  Run (n+a) (input n) (output F) t H

theorem clean_cut_rank {F : Perm (Cube n)} {i j L : ℕ} {K : Reg n}
    (f : Run w (input n) B i H) (g : Run w B (output F) j K)
    (hL : n+1+L ≤ finrank Bit (H ⊔ K : Reg n)) :
    finrank Bit (H ⊓ K : Reg n) ≤ n+1+(i+j-L) := by
  have hf := f.bounds.2.2.1
  have hg := g.bounds.2.2.2
  rw [input_rank] at hf
  rw [output_rank] at hg
  have he := finrank_sup_add_finrank_inf_eq H K
  omega

theorem cleanToffoli_scratch_compression {F : Perm (Cube n)} {a L : ℕ}
    (h : Clean F a t H) (hL : n+1+L ≤ finrank Bit H) :
    ∃ a' ≤ t-L, ∃ t' ≤ t, ∃ D, Clean F a' t' D := by
  refine ⟨_,le_rfl,t,le_rfl,H,Run.resize h _ ?_⟩
  rw [input_rank,output_rank]
  omega

def spanCost (F : Perm (Cube n)) : ℕ∞ :=
  ⨅ a, ⨅ t, ⨅ H, ⨅ _ : Clean F a t H, ((finrank Bit H - (n+1) : ℕ) : ℕ∞)

def mc (F : Perm (Cube n)) : ℕ∞ :=
  ⨅ C : Circuit (Cube n), ⨅ _ : output F ≤ wires C.gates, (C.mcSize : ℕ∞)

private theorem expand_gate (h : finrank Bit A ≤ w) (h1 : 1 ∈ A)
    {u v : BoolFn (Cube n)} (hu : u ∈ A) (hv : v ∈ A) :
    Run w A (A ⊔ Bit ∙ (u*v)) 1 (A ⊔ Bit ∙ (u*v)) := by
  simpa using Run.gate A u v 0 h1 hu hv h

private theorem expand_program (e : BoolFn (Cube n) ≃ₗ[Bit] BoolFn (Cube n))
    (he : e 1 = 1) (hm : ∀ x y, e (x*y) = e x * e y)
    (l : List (Gate (Cube n))) (hl : Legal l) (h : (input n).map e.toLinearMap ≤ A)
    (hw : finrank Bit A + l.length ≤ w) :
    let B := A ⊔ (wires l).map e.toLinearMap
    Run w A B l.length B ∧ finrank Bit B ≤ finrank Bit A + l.length := by
  induction l with
  | nil =>
    unfold input at h
    rw [wires,List.length_nil,sup_eq_left.mpr h]
    exact ⟨.free (by omega),le_rfl⟩
  | cons g l ih =>
    rw [List.length_cons] at hw
    obtain ⟨hr,hd⟩ := ih hl.1 (by omega)
    let B := A ⊔ (wires l).map e.toLinearMap
    have mem (x) (hx : x ∈ wires l) : e x ∈ B := mem_sup_right ⟨_,hx,rfl⟩
    have h1 : 1 ∈ B := he ▸ mem _ (wire_one l)
    have hg := expand_gate (w := w) (by unfold B; omega) h1 (mem _ hl.2.1) (mem _ hl.2.2)
    rw [List.length_cons,wires,Submodule.map_sup,Submodule.map_span,Set.image_singleton,
      LinearEquiv.coe_coe,hm,← sup_assoc]
    have hh : Run w A B l.length B := hr
    exact ⟨by simpa only [sup_eq_right.mpr (show B ≤ B ⊔ Bit ∙ (e g.1 * e g.2) from le_sup_left)]
      using hh.seq hg, (plus_one _ _).trans (by omega)⟩

private theorem extend_both (e f : BoolFn (Cube n) ≃ₗ[Bit] BoolFn (Cube n))
    (he : e 1 = 1) (hm : ∀ x y, e (x*y) = e x * e y)
    (hf : f 1 = 1) (hn : ∀ x y, f (x*y) = f x * f y)
    (C D : Circuit (Cube n)) (ha : A = (input n).map e.toLinearMap)
    (hb : (input n).map f.toLinearMap ≤ (wires C.gates).map e.toLinearMap)
    (hw : finrank Bit A + C.mcSize + D.mcSize ≤ w) :
    let H := (wires C.gates).map e.toLinearMap ⊔ (wires D.gates).map f.toLinearMap
    Run w A H (C.mcSize + D.mcSize) H ∧
      finrank Bit H ≤ finrank Bit A + C.mcSize + D.mcSize := by
  unfold Circuit.mcSize at *
  obtain ⟨h,hd⟩ := expand_program e he hm C.gates C.legal ha.ge (by omega : _ ≤ w)
  have hh : A ≤ (wires C.gates).map e.toLinearMap := by
    rw [ha]; apply Submodule.map_mono
    generalize C.gates = l
    induction l with
    | nil => exact le_rfl
    | cons g l ih => exact ih.trans le_sup_left
  rw [sup_eq_right.mpr hh] at h hd
  obtain ⟨k,hk⟩ := expand_program f hf hn D.gates D.legal hb (by omega : _ ≤ w)
  have h' := h.seq k
  rw [← sup_assoc,sup_idem] at h'
  exact ⟨h',hk.trans (Nat.add_le_add_right hd _)⟩

theorem bennett_span_le_mc_add_mc_inv (F : Perm (Cube n)) :
    spanCost F ≤ mc F + mc F⁻¹ := by
  unfold mc
  rw [add_comm,ENat.add_iInf]
  refine le_iInf fun C => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun hc => ?_
  rw [add_comm,ENat.add_iInf]
  refine le_iInf fun D => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun hd => ?_
  let e := LinearEquiv.refl Bit (BoolFn (Cube n))
  let f := readBack F
  let a := 1 + C.mcSize + D.mcSize
  have ha : input n = (input n).map e.toLinearMap := by simp [e]
  have h₁ : (input n).map f.toLinearMap ≤ (wires C.gates).map e.toLinearMap := by
    simpa [e] using (show (input n).map f.toLinearMap ≤ wires C.gates from hc)
  have h₂ : (input n).map e.toLinearMap ≤ (wires D.gates).map f.toLinearMap := by
    rw [← ha]
    intro x hx
    exact ⟨_,hd (show readBack F⁻¹ x ∈ output F⁻¹ from ⟨_,hx,rfl⟩),
      funext fun y => congrArg x (F.symm_apply_apply y)⟩
  obtain ⟨h,hh⟩ := extend_both e f rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
    C D ha h₁ (by rw [input_rank]; unfold a; omega : _ ≤ n+a)
  obtain ⟨k,_⟩ := extend_both f e rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
    D C (rfl : output F = _) h₂ (by rw [output_rank]; unfold a; omega : _ ≤ n+a)
  rw [sup_comm] at k
  have hs := h.seq k.reverse
  rw [sup_idem] at hs
  rw [input_rank] at hh
  unfold spanCost
  refine iInf_le_of_le a (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hs ?_)))
  rw [← Nat.cast_add,Nat.cast_le]
  omega

end
end RhoFloor.Track64
