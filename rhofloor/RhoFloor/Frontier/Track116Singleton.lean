module
public import RhoFloor.Frontier.Track116Crossings

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

-- Each order and budget vector supplies one box. Local code words may
-- repeat. The list index, rather than the word, identifies the code.
structure Box (P : ℕ) where
  block : ℕ → Fin P
  codes : Fin P → List (ℕ → Bool)

variable {P : ℕ}
def fits (a : Box P) (j : Fin P) (x : List Bool) (w : ℕ → Bool) :=
  ∀ i, ∀ h : i < x.length, a.block i = j → x[i] = w i

def localMass (a : Box P) (x : List Bool) (j : Fin P) :=
  #{i : Fin (a.codes j).length | fits a j x ((a.codes j).get i)}

def boxMass (a : Box P) (x : List Bool) := ∏ j, localMass a x j

def combined (family : List (Box P)) (x : List Bool) :=
  ∑ i : Fin family.length, boxMass (family.get i) x

theorem fits_step (a : Box P) (x : List Bool) (b : Bool) (j : Fin P) (w : ℕ → Bool) :
    fits a j (x++[b]) w ↔ fits a j x w ∧ (a.block x.length = j → b = w x.length) := by
  constructor
  · intro h
    refine ⟨fun i hi e => ?_,fun e => ?_⟩
    · have he := h i (by simp; omega) e
      rw [List.getElem_append_left hi] at he
      exact he
    simpa using h x.length (by simp) e
  rintro ⟨h,k⟩ i hi e
  by_cases l : i < x.length
  · rw [List.getElem_append_left l,h i l e]
  simp at hi
  have : i = x.length := by omega
  subst i
  simpa using k e

theorem box_split (a : Box P) (x : List Bool) :
    boxMass a (x++[false]) + boxMass a (x++[true]) = boxMass a x := by
  let t := a.block x.length
  have step : localMass a (x++[false]) t + localMass a (x++[true]) t = localMass a x t := by
    simp only [localMass,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [fits_step,t,true_implies]
    cases ((a.codes (a.block x.length)).get i) x.length <;> simp
  have splitAt (b : Bool) : boxMass a (x++[b]) =
      (∏ j ∈ univ.erase t, localMass a x j) * localMass a (x++[b]) t := by
    unfold boxMass
    rw [← prod_erase_mul _ _ (mem_univ t)]
    congr 1
    apply prod_congr rfl
    intro j hj
    have ne : a.block x.length ≠ j := (mem_erase.mp hj).1.symm
    simp [localMass,fits_step,ne]
  rw [splitAt,splitAt,← mul_add,step,prod_erase_mul _ _ (mem_univ _)]
  rfl

theorem combined_split (family : List (Box P)) (x : List Bool) :
    combined family (x++[false]) + combined family (x++[true]) = combined family x := by
  unfold combined
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => box_split ..

theorem initial_box (a : Box P) (u : Fin P → ℕ) (q c h B : ℕ)
    (budget : ∑ j, u j ≤ B)
    (counts : ∀ j, (a.codes j).length ≤ 2^(u j*(q+c)+h)) :
    boxMass a [] ≤ 2^(B*(q+c)+P*h) := by
  have e (j) : localMass a [] j = (a.codes j).length := by simp [localMass,fits]
  simp only [boxMass,e]
  apply le_trans (prod_le_prod (s := univ) (fun j _ => counts j))
  rw [prod_pow_eq_pow_sum,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.pow_le_pow_right (by decide) (by gcongr)

def covered (a : Box P) (x : List Bool) := ∀ j, ∃ w ∈ a.codes j, fits a j x w

theorem counted (family : List (Box P)) (a : Box P) (x : List Bool)
    (ha : a ∈ family) (h : covered a x) : 0 < combined family x := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp ha
  unfold combined
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i,mem_univ _,?_⟩
  rw [e]
  apply prod_pos
  intro j _
  obtain ⟨w,hw,hf⟩ := h j
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hw
  exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hf⟩⟩

def printWord (family : List (Box P)) (M : ℕ) := descend (combined family) M

theorem fixed_orders (family : List (Box P)) (M q c h B T : ℕ)
    (index : family.length ≤ 2^T)
    (small : T+B*(q+c)+P*h < M)
    (localCodes : ∀ a ∈ family, ∃ u : Fin P → ℕ, (∑ j, u j) ≤ B ∧
      ∀ j, (a.codes j).length ≤ 2^(u j*(q+c)+h)) :
    (printWord family M).length = M ∧ ∀ a ∈ family, ¬ covered a (printWord family M) := by
  have start : combined family [] < 2^M := by
    apply lt_of_le_of_lt (b := 2^T * 2^(B*(q+c)+P*h))
    · have each (i : Fin family.length) : boxMass (family.get i) [] ≤ 2^(B*(q+c)+P*h) := by
        obtain ⟨u,hu,hc⟩ := localCodes _ (List.get_mem ..)
        exact initial_box _ u _ _ _ _ hu hc
      apply (sum_le_sum (s := univ) fun i _ => each i).trans
      simpa using Nat.mul_le_mul_right (2^(B*(q+c)+P*h)) index
    rw [← pow_add,← add_assoc]
    exact Nat.pow_lt_pow_right (by decide) small
  obtain ⟨len,e⟩ := prefix_walk _ M (fun x _ => combined_split family x) start
  exact ⟨len,fun a ha h => (counted family a _ ha h).ne' e⟩

-- The enumeration function is bound before the printer. Its index
-- includes both the order and the local budget vector.
theorem uniform_families (blocks M q c h B T : ℕ → ℕ)
    (enumerate : ∀ N, List (Box (blocks N)))
    (family : ∀ᶠ N in Filter.atTop, (enumerate N).length ≤ 2^(T N) ∧
      T N + B N*(q N+c N)+blocks N*h N < M N ∧
      ∀ a ∈ enumerate N, ∃ u : Fin (blocks N) → ℕ, (∑ j, u j) ≤ B N ∧
        ∀ j, (a.codes j).length ≤ 2^(u j*(q N+c N)+h N)) :
    ∃ print : ℕ → List Bool, ∀ᶠ N in Filter.atTop, (print N).length = M N ∧
      ∀ a ∈ enumerate N, ¬ covered a (print N) := by
  refine ⟨fun N => printWord (enumerate N) (M N),?_⟩
  filter_upwards [family] with N hN
  exact fixed_orders _ _ _ _ _ _ _ hN.1 hN.2.1 hN.2.2

end RhoFloor.Track116
