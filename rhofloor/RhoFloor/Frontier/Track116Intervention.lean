module
public import RhoFloor.Frontier.Track116Branches

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {n m : ℕ}

def fixedOff (F : Finset (Fin n)) (x : Row n) := ∀ i ∉ F, x i = false
def restrictBits (F : Finset (Fin n)) (x : F → Bool) : Row n :=
  fun i => if h : i ∈ F then x ⟨i,h⟩ else false

theorem restrict_injective (F : Finset (Fin n)) : Function.Injective (restrictBits F) := by
  intro x y h
  ext i
  simpa [restrictBits,i.property] using congrFun h i.val

def fiber (F : Finset (Fin n)) (H : Finset (Fin m)) (run : Row n → Row m) (y : Row n) :=
  univ.filter fun x => fixedOff F x ∧ ∀ v ∈ H, run x v = run y v

theorem heaviest (F : Finset (Fin n)) (H : Finset (Fin m)) (run : Row n → Row m)
    (l : ℕ) (gain : #H+l ≤ #F) :
    ∃ y, fixedOff F y ∧ 2^l ≤ #(fiber F H run y) := by
  let key := fun x : F → Bool => fun j : H => run (restrictBits F x) j
  have avg : ∃ z : H → Bool, 2^l ≤ #{x | key x = z} := by
    by_contra! bad
    have h := sum_lt_sum_of_nonempty univ_nonempty (fun z _ => bad z)
    rw [sum_const,smul_eq_mul] at h
    have e : (∑ z, #{x | key x = z}) = 2^#F := by
      simpa using (sum_fiberwise univ key (fun _ => (1:ℕ)))
    rw [e,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_add] at h
    exact (Nat.pow_le_pow_right (by decide) gain).not_gt h
  obtain ⟨z,hz⟩ := avg
  obtain ⟨u,hu⟩ := card_pos.mp ((show 0 < 2^l by positivity).trans_le hz)
  have off (x) : fixedOff F (restrictBits F x) := fun i hi => by simp [restrictBits,hi]
  refine ⟨_,off u,hz.trans (card_le_card_of_injOn (restrictBits F) ?_ (restrict_injective F).injOn)⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,off x,fun j hj => congrFun
    ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm) ⟨j,hj⟩⟩

-- A guessed value is used on outgoing occurrences only. Equations at the
-- boundary still recompute their left hand sides.
def checks (F : Finset (Fin n)) (U H : Finset (Fin m)) (base : Row m)
    (update : Fin m → Row n → Row m → Bool) :=
  univ.filter fun x => fixedOff F x ∧ ∃ z : Row m, (∀ i ∉ U, z i = base i) ∧
    ∀ i ∈ U ∪ H, z i = update i x z

def Local (read : Fin n → Fin m) (ports : Fin m → Finset (Fin m))
    (update : Fin m → Row n → Row m → Bool) :=
  ∀ i x y z w, (∀ j, read j = i → x j = y j) →
    (∀ j, i ∈ ports j → j < i ∧ z j = w j) → update i x z = update i y w

theorem head_intervention (read : Fin n → Fin m) (ports : Fin m → Finset (Fin m))
    (update : Fin m → Row n → Row m → Bool) (run : Row n → Row m)
    (eq : ∀ x i, run x i = update i x (run x)) (loc : Local read ports update)
    (ordered : ∀ i j, i ∈ ports j → j < i)
    (F : Finset (Fin n)) (U H : Finset (Fin m)) (dis : Disjoint U H)
    (reads : F.image read ⊆ U ∪ H) (heads : ends ports U ⊆ U ∪ H)
    (y : Row n) (off : fixedOff F y) :
    checks F U H (run y) update = fiber F H run y ∧
    ∀ x ∈ fiber F H run y, ∀ o ∉ U, run x o = run y o := by
  have stable (x : Row n) (fx : fixedOff F x)
      (z : Row m) (fixed : ∀ i ∉ U, z i = run y i)
      (valid : ∀ i ∈ U ∪ H, z i = update i x z) : z = run x := by
    funext i
    induction i using WellFounded.induction (show WellFounded ((· < ·) : Fin m → Fin m → Prop) from wellFounded_lt) with
    | h i ih =>
      rw [eq x i]
      by_cases keep : i ∈ U ∪ H
      · rw [valid i keep]
        exact loc i x x _ _ (fun _ _ => rfl)
          (fun j hj => ⟨ordered i j hj,ih j (ordered i j hj)⟩)
      rw [fixed i (fun hu => keep (mem_union_left _ hu)),eq y i]
      apply loc
      · intro j hj
        have m : j ∉ F := fun jf => keep (hj ▸ reads (mem_image_of_mem _ jf))
        rw [off j m,fx j m]
      intro j hj
      have m : j ∉ U := fun ju => keep (heads (mem_biUnion.mpr ⟨_,ju,hj⟩))
      exact ⟨ordered i j hj,(fixed j m).symm.trans (ih j (ordered i j hj))⟩
  have agree (x) (hx : x ∈ fiber F H run y) (i) (iu : i ∉ U) : run x i = run y i := by
    obtain ⟨_,fx,matchesH⟩ := mem_filter.mp hx
    induction i using WellFounded.induction (show WellFounded ((· < ·) : Fin m → Fin m → Prop) from wellFounded_lt) with
    | h i ih =>
      by_cases test : i ∈ H
      · exact matchesH i test
      have outside : i ∉ U ∪ H := by simp [test,iu]
      rw [eq x i,eq y i]
      apply loc
      · intro j hj
        have m : j ∉ F := fun jf => outside (hj ▸ reads (mem_image_of_mem _ jf))
        rw [fx j m,off j m]
      intro j hj
      exact ⟨ordered i j hj,ih j (ordered i j hj) (fun ju =>
        outside (heads (mem_biUnion.mpr ⟨_,ju,hj⟩)))⟩
  refine ⟨?_,agree⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_,fx,z,fixed,valid⟩ := mem_filter.mp hx
    rw [stable x fx z fixed valid] at fixed
    exact mem_filter.mpr ⟨mem_univ _,fx,fun i h => fixed i (disjoint_right.mp dis h)⟩
  intro hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1,run x,agree x hx,fun i _ => eq x i⟩

end RhoFloor.Track116
