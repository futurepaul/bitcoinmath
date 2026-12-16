module

public import RhoFloor.Frontier.Track96Moments

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}
variable {L : I → Fin k → Bit} {τ : Signs I}

def onGate (p : Pin I) (w : Wire I) := w.elim (fun i => Inc i p) (fun q => q = p)

omit [Fintype I] [DecidableEq I] [AddCommGroup I] in
theorem apart_far {a b : Pin I} {w : Wire I} (h : Apart a b) (hw : onGate a w) : Far b w := by
  rcases w with i|p
  · change ¬ Inc i b
    change Inc i a at hw
    rcases hw with rfl|rfl <;> simp [Inc,h.1,h.2]
  change p = a at hw
  subst p
  exact ⟨h.1.symm,h.2.symm⟩

private theorem preserved {u v w : Wire I} {x : ℝ} (h : Request L τ u v w x)
    (p : Pin I) (hp : Order3 (fun a b _ => onGate p a ∧ onGate p b) u v w) :
    x = base u v w := by
  obtain ⟨a,b,c,rfl,rfl,g,rfl⟩ := h
  obtain ⟨_,_,hab,hbc,hca,_⟩ := g
  rcases hp with ⟨ha,hb⟩|⟨hb,hw⟩|⟨hw,ha⟩
  · have e : a = b := (show a = p from ha).trans (show b = p from hb).symm
    exact (hab.1 (congrArg Prod.fst e)).elim
  · change b = p at hb
    subst p
    rw [disjoint_pair _ _ (apart_far hbc hw),mul_zero]
    exact (disjoint_triple a (.inr b) w hab (apart_far (show Apart b a from ⟨hab.1.symm,hab.2.symm⟩) hw)).symm
  change a = p at ha
  subst p
  have hac : Apart a c := ⟨hca.1.symm,hca.2.symm⟩
  rw [disjoint_pair _ _ (apart_far hac hw),mul_zero]
  have e : base (.inr a) (.inr b) w = base (.inr b) (.inr a) w := by
    simp only [base,mul_comm (spin (.inr a) _) (spin (.inr b) _)]
  rw [e]
  exact (disjoint_triple b (.inr a) w (show Apart b a from ⟨hab.1.symm,hab.2.symm⟩) (apart_far hab hw)).symm

theorem product_multiple (L : I → Fin k → Bit) (τ : Signs I) (p : Pin I)
    (u v w : Wire I) (hu : onGate p u) (hv : onGate p v) :
    moment L τ u v w = base u v w := by
  rcases moment_spec L τ u v w with (h|h|h)|h
  · exact preserved h p (Or.inl ⟨hu,hv⟩)
  · rw [preserved h p (Or.inr (Or.inr ⟨hu,hv⟩))]
    unfold base; congr 1; funext z; ring
  · rw [preserved h p (Or.inr (Or.inl ⟨hu,hv⟩))]
    unfold base; congr 1; funext z; ring
  exact h.1

theorem boolean_multiple (L : I → Fin k → Bit) (τ : Signs I) (u w : Wire I) :
    moment L τ u u w = mean w := by
  have h : ∃ p : Pin I, onGate p u := by
    rcases u with (i|j)|p
    · exact ⟨(i,i),Or.inl rfl⟩
    · exact ⟨(j,j),Or.inr rfl⟩
    exact ⟨p,rfl⟩
  obtain ⟨p,hp⟩ := h
  rw [product_multiple L τ p _ _ _ hp hp]
  simp only [base,← sq,spin_sq,one_mul,mean]

theorem xor_equations (inj : Function.Injective L) (τ : Signs I) {a b c : Pin I}
    (h : Line L a b c) (w : Wire I) :
    pair (.inr a) (.inr b) = τ {a,b,c} * mean (.inr c) ∧
    moment L τ (.inr a) (.inr b) w = τ {a,b,c} * pair (.inr c) w ∧
    moment L τ (.inr a) (.inr b) (.inr c) = τ {a,b,c} := by
  rw [pin_fair,disjoint_pair a (.inr b) h.2.2.1,xor_multiple inj h,xor_multiple inj h,pair_self]
  simp

def affineWire (c : ℝ) (a b : I → ℝ) (v : Pin I → ℝ) (x : Sample I) :=
  c + (∑ i, a i * bit (.inl i) x) + (∑ j, b j * bit (.inr j) x) +
    ∑ i, ∑ j, v (i,j) * bit (.inl i) x * bit (.inr j) x

omit [AddCommGroup I] in
theorem positive_gram (c : ℝ) (a b : I → ℝ) (v : Pin I → ℝ)
    (hne : c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0) :
    0 < avg (fun x => affineWire c a b v x ^ 2) := by
  have exists_x : ∃ x, affineWire c a b v x ≠ 0 := by
    by_contra! hz
    have hc : c = 0 := by simpa [affineWire,bit] using hz (fun _ => false)
    have ha : a = 0 := by
      funext i
      simpa [affineWire,bit,hc,mul_ite] using
        hz (Sum.elim (fun j => decide (j = i)) (fun _ => false))
    have hb : b = 0 := by
      funext i
      simpa [affineWire,bit,hc,mul_ite] using
        hz (Sum.elim (fun _ => false) (fun j => decide (j = i)))
    have hv : v = 0 := by
      funext p
      rcases p with ⟨i,j⟩
      simpa [affineWire,bit,hc,ha,hb,mul_ite,ite_mul] using
        hz (Sum.elim (fun z => decide (z = i)) (fun z => decide (z = j)))
    simp [hc,ha,hb,hv] at hne
  obtain ⟨x,hx⟩ := exists_x
  exact sum_pos' (fun y _ => mul_nonneg (density_pos y).le (sq_nonneg _))
    ⟨x,mem_univ _,mul_pos (density_pos x) (sq_pos_of_ne_zero hx)⟩
