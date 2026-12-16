module
public import RhoFloor.Frontier.Track116Crossings
public import RhoFloor.Frontier.Track112Consequences

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105 Module
variable {B g q : ℕ}

theorem test_projection (φ : Cube B →ₗ[Bit] Bit) (onto : Function.Surjective φ)
    (fit : q ≤ B) :
    2^q * #{w : Fin B → Cube B | ∀ i : Fin q, φ (w (i.castLE fit)) = 0} =
      Fintype.card (Fin B → Cube B) := by
  let f := fun w : Fin B → Cube B => fun i : Fin q => φ (w (i.castLE fit))
  have h : Function.Surjective f := by
    intro y
    choose u hu using onto
    refine ⟨fun i => u (if h : i.val < q then y ⟨i.val,h⟩ else 0),?_⟩
    funext i
    simp [f,hu]
  have e := uniform_projection f (by intros; funext; simp [f]) h {0}
  simpa [f,funext_iff,Cube,Bit] using e

def fails (π : Cube B →ₗ[Bit] Cube g) (fit : q ≤ B) :=
  univ.filter fun w : Fin B → Cube B =>
    Submodule.span Bit (Set.range fun i : Fin q => π (w (i.castLE fit))) ≠ ⊤

theorem packet_failure (π : Cube B →ₗ[Bit] Cube g) (full : Function.Surjective π)
    (fit : q ≤ B) :
    2^q * #(fails π fit) ≤ 2^g * Fintype.card (Fin B → Cube B) := by
  let _ : Fintype (Dual Bit (Cube g)) := Fintype.ofInjective (fun f => ⇑f) (fun _ _ e => LinearMap.ext (congrFun e))
  let D := univ.erase (0 : Dual Bit (Cube g))
  let bad := fun χ : Dual Bit (Cube g) =>
    univ.filter fun w : Fin B → Cube B => ∀ i : Fin q, χ (π (w (i.castLE fit))) = 0
  have sub : fails π fit ⊆ D.biUnion bad := by
    intro w hw
    obtain ⟨χ,ne,h⟩ := Submodule.exists_le_ker_of_lt_top _
      (lt_top_iff_ne_top.mpr (mem_filter.mp hw).2)
    exact mem_biUnion.mpr ⟨χ,by simp [D,ne],mem_filter.mpr ⟨mem_univ _,fun i =>
      h (Submodule.subset_span (Set.mem_range_self i))⟩⟩
  have each (χ) (hχ : χ ∈ D) : 2^q * #(bad χ) = Fintype.card (Fin B → Cube B) := by
    have ne : χ ≠ 0 := (mem_erase.mp hχ).1
    have onto : Function.Surjective χ := by
      have ex : ∃ u, χ u ≠ 0 := by
        by_contra! h
        exact ne (LinearMap.ext h)
      obtain ⟨u,hu⟩ := ex
      intro x
      exact ⟨(x / χ u) • u,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]⟩
    exact test_projection (χ.comp π) (onto.comp full) fit
  have cnt : #D ≤ 2^g := by
    apply (card_le_card (erase_subset ..)).trans
    rw [card_univ,Module.card_eq_pow_finrank (K := Bit),Subspace.dual_finrank_eq]
    simp [Cube,Bit]
  apply (Nat.mul_le_mul_left (2^q) ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum,sum_congr rfl each,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ cnt

-- Each π is the map into the newly gained quotient space, in basis coordinates.
theorem simultaneous_masks {I : Type} [Fintype I] (d B : ℕ)
    (gain : I → ℕ) (π : ∀ i, Cube B →ₗ[Bit] Cube (gain i))
    (full : ∀ i, Function.Surjective (π i)) (few : Fintype.card I < 2^(2*d))
    (fit : ∀ i, gain i+2*d ≤ B) :
    ∃ w : Fin B → Cube B, ∀ i, Submodule.span Bit
      (Set.range fun j : Fin (gain i+2*d) => π i (w (j.castLE (fit i)))) = ⊤ := by
  let F := fun i => fails (π i) (fit i)
  let W := Fintype.card (Fin B → Cube B)
  have count (i) : 2^(2*d) * #(F i) ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(gain i) by positivity)
    rw [← mul_assoc,← pow_add]
    exact packet_failure _ (full i) (fit i)
  by_contra! no
  have cover : univ ⊆ univ.biUnion F := by
    intro w _
    obtain ⟨i,h⟩ := no w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have b := Nat.mul_le_mul_left (2^(2*d)) ((card_le_card cover).trans card_biUnion_le)
  rw [card_univ,mul_sum] at b
  have c := b.trans (sum_le_sum (fun i _ => count i))
  rw [sum_const,card_univ,smul_eq_mul] at c
  exact (Nat.mul_lt_mul_of_pos_right few (show 0 < W from Fintype.card_pos)).not_ge c

theorem lift_packet {X : Type} [AddCommGroup X] [Module Bit X]
    (old chosen packet : Submodule Bit X)
    (same : packet.map old.mkQ = chosen.map old.mkQ) :
    old ⊔ packet = old ⊔ chosen := by
  have h := congrArg (Submodule.comap old.mkQ) same
  simpa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_comm] using h

def overhead (A P B d L : ℕ) :=
  2*A+2*P+2*d+P*(4*B+d)+2*B^2+2*((B+L-1)/L)*L*2^L+3*A

theorem library_price (A P B d L t s : ℕ) (pos : 1 ≤ L)
    (rank : t ≤ s*(L-1)) (slack : overhead A P B d L*L + A*(2*d) ≤ s) :
    overhead A P B d L + (t+A*(2*d)+L-1)/L ≤ s := by
  have le : overhead A P B d L ≤ s :=
    (Nat.le_mul_of_pos_right _ pos).trans ((Nat.le_add_right ..).trans slack)
  apply Nat.add_le_of_le_sub' le
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos]
  rw [Nat.mul_sub,mul_one] at rank
  rw [Nat.succ_mul (s - _),Nat.sub_mul]
  have := Nat.mul_le_mul_right L le
  have := Nat.le_mul_of_pos_right s pos
  omega

theorem routed_depth (d : ℕ) (stages : Fin 6 → ℕ) (budget : ∀ i, stages i ≤ d+2) :
    (∑ i, stages i) ≤ 6*(d+2) := by
  simpa using sum_le_sum (s := univ) fun i _ => budget i

theorem routed_width {P : ℕ} {V : Type} (gates : Finset V) (block : V → Fin P)
    (live : ℕ → V → Prop) :
    extra gates (fun i v => i = (block v).val ∧ live i v) P = 0 :=
  free_crossing _ _ _ (fun _ _ _ _ _ a b => a.1.trans b.1.symm)
    (fun _ v h => h.1.symm ▸ (block v).isLt)

end RhoFloor.Track118
