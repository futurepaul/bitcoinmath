module

public import RhoFloor.Frontier.Track95Slices
public import RhoFloor.Frontier.Track95Influence

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open Module Filter

variable {n s : ℕ}

def triangularOffset (p : Fin s → Cube s → F) :=
  ∀ i, Deg 1 (p i) ∧ ∀ u v, (∀ j, j < i → u j = v j) → p i u = p i v

def mc (n s : ℕ) (f : Cube n → F) :=
  ∃ (a b : Cube n →ₗ[F] Cube s) (l r : Fin s → Cube s → F)
    (Y : Cube n → Cube s) (o : Cube s → F) (t : Cube n →ₗ[F] F),
    triangularOffset l ∧ triangularOffset r ∧ Deg 1 o ∧
    (∀ x i, Y x i = (a x i+l i (Y x))*(b x i+r i (Y x))) ∧
    ∀ x, f x = o (Y x)+t x

private theorem carve (K : Submodule F (Cube n)) (d : ℕ) (hd : d ≤ finrank F K) :
    ∃ U : Submodule F (Cube n), U ≤ K ∧ finrank F U = d := by
  let b := finBasis F K
  let v := K.subtype ∘ b ∘ Fin.castLE hd
  have li : LinearIndependent F v :=
    (b.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)).map'
      _ (Submodule.ker_subtype _)
  refine ⟨Submodule.span F (Set.range v),Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩; exact (b _).property
  rw [finrank_span_eq_card li,Fintype.card_fin]

theorem below_half {f : Cube n → F} (hf : mc n s f) :
    ∃ (K U V : Submodule F (Cube n)) (t : Cube n →ₗ[F] F),
      n-2*s ≤ finrank F K ∧ U ≤ K ∧ finrank F U = min (n-2*s) (n/2) ∧
      IsCompl U V ∧ n/2 ≤ finrank F V ∧ ∀ u ∈ U, ∀ x, f (x+u) = f x+t u := by
  obtain ⟨a,b,l,r,Y,o,t,hl,hr,_,gate,out⟩ := hf
  let K := (a.prod b).ker
  have hK : n-2*s ≤ finrank F K := by
    have h := (a.prod b).finrank_range_add_finrank_ker
    have h' := (a.prod b).range.finrank_le
    rw [show finrank F (Cube n) = n by simp [Cube]] at h
    rw [finrank_prod,show finrank F (Cube s) = s by simp [Cube]] at h'
    unfold K; omega
  obtain ⟨U,hu,du⟩ := carve K (min (n-2*s) (n/2)) ((min_le_left ..).trans hK)
  obtain ⟨V,hv⟩ := U.exists_isCompl
  refine ⟨K,U,V,t,hK,hu,du,hv,?_,?_⟩
  · have h := Submodule.finrank_add_eq_of_isCompl hv
    rw [show finrank F (Cube n) = n by simp [Cube]] at h
    omega
  intro u h x
  have hp := LinearMap.mem_ker.mp (hu h)
  have ha : a u = 0 := congrArg Prod.fst hp
  have hb : b u = 0 := congrArg Prod.snd hp
  have eq : Y (x+u) = Y x := by
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [gate,gate x i,map_add,map_add,ha,hb,add_zero,add_zero,
        (hl i).2 _ _ ih,(hr i).2 _ _ ih]
  rw [out,out x,map_add,eq,add_assoc]

/-- One theorem for the two choices of guessed object. For slices the numerical
function may be exact. For circuits the supplied solver estimates one influence. -/
theorem williams_transfer (useSlices : Bool)
    (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop) (hierarchy : ¬Fast H)
    (N L K J Q : ℕ → ℕ) (ENP : ((n : ℕ) → Cube n → F) → Prop)
    (W : (n : ℕ) → Cube n → F) (canon : ENP W) (grows : Tendsto N atTop atTop)
    (A : (m : ℕ) → Fin (Q m) → Cube (N m) → F → Cube (N m))
    (a : (m : ℕ) → Fin (Q m) → ℝ) (c : ℕ → ℝ) :
    let allowed := fun n => if useSlices then sharedBasis n else mc n (3*n)
    let z := fun m (C : Cube (N m) → F) (i : Fin (Q m)) =>
      influence (fun y t => C (A m i y t))
    (∀ᶠ m in atTop, 0 < budget (L m) (K m) (J m) ∧
      (∑ i, |a m i| ≤ budget (L m) (K m) (J m)) ∧
      (H m → tally (a m) (z m (W (N m))) (c m) = 0) ∧
      (¬H m → ∀ C, 1/2 ≤ tally (a m) (z m C) (c m))) →
    ∀ estimate : (m : ℕ) → {C // allowed (N m) C} → Fin (Q m) → ℝ,
    (∀ᶠ m in atTop, ∀ C i, |estimate m C i - z m C.val i| ≤ 1/(8*budget (L m) (K m) (J m))) →
    ∀ bill : ℕ → ℕ, (∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m)) →
    (∀ U : ℕ → Prop, (∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m)) →
      (∀ᶠ m in atTop, U m ↔ ∃ C, tally (a m) (estimate m C) (c m) < 1/4) → Fast U) →
    ¬∀ f, ENP f → ∀ᶠ n in atTop, allowed n (f n) := by
  intro allowed z
  exact word_transfer H Fast hierarchy N L K J Q allowed ENP W canon grows A a c z
    (fun _ _ _ => rfl)

end RhoFloor.Track95
