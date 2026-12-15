module

public import RhoFloor.Frontier.Track83Walsh

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

open scoped Classical
variable {ι J : Type}

def linearSpin (p : ι) (e : Option ι) (x : Cube ι) :=
  sign (x p) * sign (e.elim false x)

private theorem lift_edge (p : J → ι) (e : J → Option ι)
    (A : Finset J) (a b : ι) (h : ∀ x : Cube ι, x a = x b →
      ∏ i ∈ A, linearSpin (p i) (e i) x = 1) :
    (∀ x, ∏ i ∈ A, linearSpin (p i) (e i) x = 1) ∨
    (∀ x, linearSpin a (some b) x * ∏ i ∈ A, linearSpin (p i) (e i) x = 1) := by
  let P (x : Cube ι) := ∏ i ∈ A, linearSpin (p i) (e i) x
  have mul (x y : Cube ι) : P (fun i => x i ^^ y i) = P x * P y := by
    unfold P
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases e i <;> simp only [linearSpin,Option.elim_none,Option.elim_some,
      Atlas.signed_xor,show sign false = 1 from rfl] <;> ring
  by_cases hx : ∀ x : Cube ι, P x = 1
  · exact .inl hx
  push Not at hx
  obtain ⟨x,hx⟩ := hx
  have hn : x a ≠ x b := fun he => hx (h x he)
  have hs : P x = -1 := (sq_eq_one_iff.mp (show P x ^ 2 = 1 by
    unfold P linearSpin; rw [← prod_pow]; simp [mul_pow,sign_square])).resolve_left hx
  right
  intro y
  change sign (y a)*sign (y b)*P y = 1
  by_cases he : y a = y b
  · rw [show P y = 1 from h _ he,he,← sq,sign_square,one_mul]
  have hl : (x a ^^ y a) = (x b ^^ y b) := by
    revert hn he
    generalize x a = w; generalize x b = z; generalize y a = u; generalize y b = v
    revert w z u v; decide
  have hu : P (fun i => x i ^^ y i) = 1 := h _ hl
  rw [mul,hs] at hu
  have ht : sign (y a)*sign (y b) = -1 := by
    cases l : y a <;> cases r : y b <;> simp_all [sign]
  rw [ht]; exact hu

/-- Contract an edge until there is a loop or two tags at one vertex.
Lifting a contraction adds that edge exactly when its parity is needed. -/
theorem forest_collision (A : Finset J) (V : Finset ι) (p : J → ι) (e : J → Option ι)
    (hp : ∀ i ∈ A, p i ∈ V) (he : ∀ i ∈ A, ∀ v, e i = some v → v ∈ V)
    (hn : V.card < A.card) :
    ∃ S ⊆ A, S.Nonempty ∧ (∀ x, ∏ i ∈ S, linearSpin (p i) (e i) x = 1) ∧
      ((S.filter (fun i => e i = none)) = ∅ ∨
       ∃ i j, i ≠ j ∧ (S.filter (fun i => e i = none)) = {i,j}) := by
  induction A using Finset.strongInductionOn generalizing V p e
  case _ A ih =>
    by_cases edge : ∃ i ∈ A, ∃ b, e i = some b
    · obtain ⟨i,hi,b,hb⟩ := edge
      by_cases h : p i = b
      · refine ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,fun x => ?_,.inl ?_⟩
        · rw [prod_singleton,linearSpin,hb,h,Option.elim_some,← sq,sign_square]
        simp [hb]
      let f := Function.update id (p i) b
      have hf (v) (hv : v ∈ V) : f v ∈ V.erase (p i) := by
        by_cases hh : v = p i
        · simp [f,hh,Ne.symm h,he i hi b hb]
        simp [f,hh,hv]
      have hcard : (V.erase (p i)).card < (A.erase i).card := by
        rw [card_erase_of_mem (hp _ hi),card_erase_of_mem hi]
        have := card_pos.mpr (show V.Nonempty from ⟨_,hp _ hi⟩)
        omega
      obtain ⟨S,sub,hs,hl,ht⟩ := ih (A.erase i) (erase_ssubset hi) _ (f ∘ p)
        (fun j => (e j).map f) (fun j hj => hf _ (hp j (mem_erase.mp hj).2))
        (fun j hj v hv => by
          obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
          exact hf _ (he j (mem_erase.mp hj).2 w hw)) hcard
      simp only [Option.map_eq_none_iff] at ht
      have hsub := sub.trans (erase_subset _ _)
      have hh (x : Cube ι) (hx : x (p i) = x b) :
          ∏ j ∈ S, linearSpin (p j) (e j) x = 1 := by
        have eq (v) : x (f v) = x v := by
          by_cases hv : v = p i <;> simp [f,hv,hx]
        refine (prod_congr rfl ?_).trans (hl x)
        intro j _
        cases h : e j <;> simp [linearSpin,eq]
      rcases lift_edge p e S _ _ hh with hl'|hl'
      · exact ⟨S,hsub,hs,hl',ht⟩
      refine ⟨insert i S,insert_subset hi hsub,insert_nonempty ..,fun x => ?_,?_⟩
      · rw [prod_insert (fun h => notMem_erase _ _ (sub h)),hb]; exact hl' x
      simpa [filter_insert,hb] using ht
    push Not at edge
    have hz (i) (hi : i ∈ A) : e i = none := by
      cases h : e i with
      | none => rfl
      | some v => exact False.elim (edge i hi v h)
    obtain ⟨i,hi,j,hj,hij,hp'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hn hp
    refine ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),insert_nonempty ..,fun x => ?_,.inr ⟨i,j,hij,?_⟩⟩
    · rw [prod_pair hij,linearSpin,linearSpin,hp',hz i hi,hz j hj,← sq,mul_pow,
        sign_square,sign_square,one_mul]
    exact filter_eq_self.mpr (fun k hk => hz k ((insert_subset hi (singleton_subset_iff.mpr hj)) hk))
