module

public import RhoFloor.Frontier.Track68Compression

/-! The proposed universal decoupled collapse fails even for a regular prime cycle. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {p r : ℕ} [NeZero p]

def necklace (x : Input p) := Set.range fun g : Cyc p => move (regular p) g x

def Necklaces (p : ℕ) [NeZero p] :=
  Set.range fun x : Sample p => necklace x.val

theorem necklace_move (x : Input p) (a : Cyc p) :
    necklace (move (regular p) a x) = necklace x := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*a,move_mul _ _ _ _⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b*a⁻¹,by dsimp only; rw [← move_mul,inv_mul_cancel_right]⟩

open scoped Classical in
def paint (z : Necklaces p → Bit) (x : Input p) :=
  if h : necklace x ∈ Necklaces p then z ⟨_,h⟩ else 0

theorem paint_invariant (z : Necklaces p → Bit) : Preserves (regular p) (paint z) := by
  intro a x
  classical
  let read := fun s : Set (Input p) => if h : s ∈ Necklaces p then z ⟨s,h⟩ else 0
  exact congrArg read (necklace_move x a)

theorem paint_sample (z : Necklaces p → Bit) (x : Sample p) :
    paint z x.val = z ⟨necklace x.val,⟨x,rfl⟩⟩ := by
  exact dite_eq_left (show necklace x.val ∈ Necklaces p from ⟨x,rfl⟩)

theorem necklace_count [Fintype (Necklaces p)] (ho : Odd p) :
    2^p ≤ 2 * (Fintype.card (Necklaces p) * p + 1) := by
  have ne : ∀ a : Necklaces p, ∃ x : Sample p, necklace x.val = a.val :=
    fun a => a.property
  choose repr hr using ne
  let value : Option (Necklaces p × Cyc p) → Input p
    | none => 1
    | some (a,g) => move (regular p) g (repr a).val
  let decode := fun (z : Bit × Option (Necklaces p × Cyc p)) (i : Fin p) => z.1 + value z.2 i
  have surj : Function.Surjective decode := by
    intro x
    let b := (∑ i, x i) + 1
    let y := fun i => b + x i
    have hy : ∑ i, y i = 1 := by
      simp only [y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, odd_cast ho, one_mul, b]
      rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    have rep : ∃ a, value a = y := by
      by_cases hz : ∃ i, y i = 0
      · let s : Sample p := ⟨y,hy,hz⟩
        let a : Necklaces p := ⟨necklace y,⟨s,rfl⟩⟩
        have mem : y ∈ necklace (repr a).val := by
          rw [hr]
          exact ⟨1,move_one _ _⟩
        obtain ⟨g,hg⟩ := mem
        exact ⟨some (a,g),hg⟩
      · push Not at hz
        exact ⟨none,funext fun i => ((bit_cases _).resolve_left (hz i)).symm⟩
    obtain ⟨a,ha⟩ := rep
    refine ⟨(b,a),funext fun i => ?_⟩
    change b + value a i = x i
    rw [ha]
    exact (add_assoc b b (x i)).symm.trans (by rw [CharTwo.add_self_eq_zero,zero_add])
  simpa [Cyc,Input,Bit,ZMod.card] using Fintype.card_le_of_surjective _ surj

theorem code_count [Fintype (Necklaces p)]
    (h : ∀ z : Necklaces p → Bit, ∃ B : Code p r, ∀ y : Sample p,
      Checks B y.val ↔ paint z y.val = 0) :
    Fintype.card (Necklaces p) ≤ (p * (p * (p * (r * 2))) + 1)^2 := by
  classical
  choose B hB using h
  have inj : Function.Injective B := by
    intro z w e
    funext a
    obtain ⟨x,hx⟩ := a.property
    have ez : z a = 0 ↔ w a = 0 := by
      have hh := (hB z x).symm.trans ((congrArg (fun b => Checks b x.val) e).to_iff.trans
        (hB w x))
      rw [paint_sample,paint_sample] at hh
      have he : (⟨necklace x.val,⟨x,rfl⟩⟩ : Necklaces p) = a := Subtype.ext hx
      rwa [he] at hh
    rcases bit_cases (z a) with h0|h1
    · exact h0.trans (ez.mp h0).symm
    · exact h1.trans ((bit_cases (w a)).resolve_left fun h0 => one_ne_zero (h1.symm.trans
        (ez.mpr h0))).symm
  let e : Code p r ≃ (Index p r × Index p r → Bit) :=
    (Matrix.of : (Index p r → Index p r → Bit) ≃ _).symm.trans (Equiv.curry _ _ _).symm
  have bound := Fintype.card_le_of_injective _ (e.injective.comp inj)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_option, Index, Fintype.card_fin,
    Fintype.card_bool, Bit, ZMod.card] at bound
  rw [sq]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

variable [Fact p.Prime] {E : Type} [Field E] (φ : Bit →+* E) (χ : AddChar (ZMod p) E)

theorem counting_obstruction (ho : Odd p) (gen : IsPrimitiveRoot (2 : ZMod p) (p-1))
    (hc : χ.IsPrimitive) (large : 2 * ((p * (p * (p * (p * 2 * 2))) + 1)^2 * p + 1) < 2^p) :
    ∃ f, Preserves (regular p) f ∧
      ∀ P ∈ MKW f, ¬ SmallNontrivial (regular p) φ χ P := by
  classical
  by_contra! hn
  have bound : Fintype.card (Necklaces p) ≤ (p * (p * (p * (p * 2 * 2))) + 1)^2 := by
    apply code_count (r := p*2)
    intro z
    obtain ⟨P,hP,hs⟩ := hn _ (paint_invariant z)
    exact compress gen (paint_invariant z) hP (residual_rank _ φ χ ho hc hs)
  exact large.not_ge ((necklace_count ho).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)))

theorem decoupling_fails (ι : Bit →+* E) (ψ : AddChar (ZMod 101) E) (hc : ψ.IsPrimitive) :
    ∃ f, Preserves (regular 101) f ∧ HasFixed (regular 101) f ∧
      ∀ P ∈ MKW f, ¬ SmallNontrivial (regular 101) ι ψ P := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  obtain ⟨f,hf,h⟩ := counting_obstruction ι ψ (by decide) generator101 hc (by decide)
  exact ⟨f,hf,odd_fixed _ (by simp [Cyc,ZMod.card]; decide) hf,h⟩

end RhoFloor.Track68
