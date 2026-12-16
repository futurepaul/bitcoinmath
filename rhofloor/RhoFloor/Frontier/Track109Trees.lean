module
public import RhoFloor.Frontier.Track109Tables

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset

/-- The two states of the edge above a pair of siblings. -/
def ComplexEdge {I J : Type} (M : I → J → ℝ) :=
  ∃ a b : I → ℂ, ∃ c d : J → ℂ, ∀ i j, (M i j : ℂ) = a i*c j + b i*d j

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]

omit [Fintype I] [Nonempty I] in
private theorem line_identity {M : I → J → ℝ} (h : ComplexEdge M)
    (u v w : I) (j k : J) :
    let s := fun i => ∑ l, M i l
    (s u * M v k - s v * M u k) * M w j =
     (s w * M v k - s v * M w k) * M u j +
     (s u * M w k - s w * M u k) * M v j := by
  intro s
  unfold s
  simp only [sum_mul,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  obtain ⟨a,b,c,d,E⟩ := h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,E]
  ring

theorem positive_edge (M : I → J → ℝ) (h : ComplexEdge M) (pos : ∀ i j, 0 ≤ M i j) :
    ∃ u v : I, ∃ a b : I → ℝ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
      ∀ i j, M i j = a i*M u j + b i*M v j := by
  let s := fun i => ∑ j, M i j
  have ns (i) : 0 ≤ s i := sum_nonneg fun j _ => pos i j
  have zero (i) (hi : ¬0 < s i) (j) : M i j = 0 :=
    le_antisymm ((single_le_sum (f := M i) (fun j _ => pos i j) (mem_univ j)).trans
      (le_of_not_gt hi)) (pos i j)
  let S := univ.filter (fun i => 0 < s i)
  have mem (i) : i ∈ S ↔ 0 < s i := by simp [S]
  by_cases existsRow : S.Nonempty
  case neg =>
    obtain ⟨u⟩ := ‹Nonempty I›
    exact ⟨u,u,fun _ => 0,fun _ => 0,by simp,fun i j => by
      rw [zero i (fun hi => existsRow ⟨i,(mem i).mpr hi⟩)]; simp⟩
  let slope := fun j i => M i j/s i
  by_cases varies : ∃ k u v, u ∈ S ∧ v ∈ S ∧ slope k u < slope k v
  case neg =>
    obtain ⟨u,hu⟩ := existsRow
    have pu := (mem u).mp hu
    refine ⟨u,u,fun i => s i/s u,fun _ => 0,fun i => ⟨div_nonneg (ns i) pu.le,le_rfl⟩,?_⟩
    intro i j
    by_cases hi : 0 < s i
    · have eq : slope j i = slope j u := le_antisymm
        (le_of_not_gt fun e => varies ⟨j,u,i,hu,(mem i).mpr hi,e⟩)
        (le_of_not_gt fun e => varies ⟨j,i,u,(mem i).mpr hi,hu,e⟩)
      unfold slope at eq
      field_simp at eq ⊢
      linarith
    have he := le_antisymm (le_of_not_gt hi) (ns i)
    simp [zero i hi,he]
  obtain ⟨k,l,r,hl,hr,hlt⟩ := varies
  obtain ⟨u,hu,lo⟩ := exists_min_image S (slope k) existsRow
  obtain ⟨v,hv,hi⟩ := exists_max_image S (slope k) existsRow
  let det := fun x y => s x * M y k - s y * M x k
  have bound (x y) (hx : x ∈ S) (hy : y ∈ S) (le : slope k x ≤ slope k y) : 0 ≤ det x y := by
    have := (div_le_div_iff₀ ((mem x).mp hx) ((mem y).mp hy)).mp le
    unfold det
    linarith
  have hd : 0 < det u v := by
    have := (div_lt_div_iff₀ ((mem u).mp hu) ((mem v).mp hv)).mp
      ((lo l hl).trans_lt (hlt.trans_le (hi r hr)))
    unfold det
    linarith
  refine ⟨u,v,fun i => det i v / det u v,fun i => det u i / det u v,?_,?_⟩
  · intro i
    by_cases hp : 0 < s i
    · have e := (mem i).mpr hp
      exact ⟨div_nonneg (bound i v e hv (hi i e)) hd.le,
        div_nonneg (bound u i hu e (lo i e)) hd.le⟩
    have he := le_antisymm (le_of_not_gt hp) (ns i)
    simp [det,he,zero i hp]
  intro i j
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd.ne',mul_comm]
  exact line_identity h u v i j k

/-- A peeling schedule specifies the sibling grouping at each step.
The edge test must hold after pinning either of two sibling rows at each
previous step. This is contraction by a deterministic local table. -/
def Peel (positive : Bool) : ℕ → (X : Type) → (X → ℝ) → Prop :=
  Nat.rec (motive := fun _ => (X : Type) → (X → ℝ) → Prop)
    (fun X _ => Nonempty (X ↪ (Bool × Bool × Bool)))
    (fun _ rest X T => ∃ (Y : Type) (_ : Fintype Y) (e : (Bool × Bool) × Y ≃ X),
      let M := fun i j => T (e (i,j))
      if positive then
        ∃ u v : Bool × Bool, ∃ a b : Bool × Bool → ℝ,
          (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧ (∀ i j, M i j = a i*M u j + b i*M v j) ∧
          rest (Bool × Y) (fun z => M (if z.1 then v else u) z.2)
      else ComplexEdge M ∧ ∀ u v, rest (Bool × Y) (fun z => M (if z.1 then v else u) z.2))

theorem tree_conversion (n : ℕ) (X : Type) (T : X → ℝ) (pos : ∀ x, 0 ≤ T x)
    (h : Peel false n X T) : Peel true n X T := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨Y,fy,e,hM,r⟩ := h
    obtain ⟨u,v,a,b,hab,eq⟩ := positive_edge (fun i j => T (e (i,j))) hM (fun _ _ => pos _)
    exact ⟨Y,fy,e,u,v,a,b,hab,eq,ih _ _ (fun _ => pos _) (r u v)⟩

end RhoFloor.Track109
