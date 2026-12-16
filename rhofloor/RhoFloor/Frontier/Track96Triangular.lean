module

public import RhoFloor.Frontier.Track96Elimination

@[expose] public section
namespace RhoFloor.Track96

open Module Submodule Finset
noncomputable section
variable {n d : ℕ}

def firstRows (v : Fin d → Row n) (r : ℕ) :=
  span Bit (v '' {j : Fin d | j.val < r})

private theorem extend_rows {v v' : Fin d → Row n} {r s : ℕ} (h : r ≤ s)
    (eq : ∀ j, j.val < r → v j = v' j) : firstRows v r ≤ firstRows v' s := by
  apply span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,lt_of_lt_of_le hj h,(eq j hj).symm⟩

private theorem choose_rows (x : Square n) (W : Submodule Bit (Row n)) (h : finrank Bit W ≤ d)
    (hx : ∀ i, x i ∈ W) (m : ℕ) (hm : m ≤ n) :
    ∃ (v : Fin d → Row n) (P : Submodule Bit (Row n)),
      P ≤ W ∧ finrank Bit P ≤ m ∧ P ≤ firstRows v (finrank Bit P) ∧
      ∀ i, i.val < m → ∃ r ≤ finrank Bit P, r ≤ i.val+1 ∧ x i ∈ firstRows v r := by
  induction m with
  | zero => exact ⟨0,⊥,bot_le,by simp,bot_le,by simp⟩
  | succ m ih =>
    obtain ⟨v,P,hp,hr,hv,hs⟩ := ih (by omega)
    let j : Fin n := ⟨m,hm⟩
    by_cases hj : x j ∈ P
    · refine ⟨v,P,hp,by omega,hv,fun i hi => ?_⟩
      by_cases e : i.val < m
      · exact hs i e
      have he : i = j := Fin.ext (by dsimp [j]; omega)
      subst i
      exact ⟨_,le_rfl,hr.trans (Nat.le_succ _),hv hj⟩
    let Q := P ⊔ span Bit {x j}
    have hq : Q ≤ W := sup_le hp ((span_singleton_le_iff_mem _ _).mpr (hx j))
    have eq : finrank Bit Q = finrank Bit P+1 := finrank_sup_span_singleton (p := P) (v := x j) hj
    let b : Fin d := ⟨finrank Bit P,by have := (finrank_mono hq).trans h; omega⟩
    let v' := Function.update v b (x j)
    have old (i : Fin d) (hi : i.val < finrank Bit P) : v i = v' i :=
      (Function.update_of_ne (show i ≠ b from fun e => by subst i; exact Nat.lt_irrefl _ hi) ..).symm
    have now : x j ∈ firstRows v' (finrank Bit Q) :=
      subset_span ⟨b,show finrank Bit P < finrank Bit Q by omega,Function.update_self ..⟩
    have cov : Q ≤ firstRows v' (finrank Bit Q) :=
      sup_le (hv.trans (extend_rows (by omega) old)) ((span_singleton_le_iff_mem _ _).mpr now)
    refine ⟨v',Q,hq,by omega,cov,fun i hi => ?_⟩
    by_cases e : i.val < m
    · obtain ⟨r,h₁,h₂,h₃⟩ := hs i e
      exact ⟨r,by omega,h₂,extend_rows le_rfl (fun i h => old i (lt_of_lt_of_le h h₁)) h₃⟩
    have he : i = j := Fin.ext (by dsimp [j]; omega)
    subst i
    exact ⟨_,le_rfl,by dsimp [j]; omega,now⟩

def triangular (d : ℕ) (x : Square n) := ∃ v : Fin d → Row n,
  ∀ i, ∃ c : {j : Fin d // j.val < i.val+1} → Bit, ∑ j, c j • v j.val = x i

theorem triangular_rank (x : Square n) :
    triangular d x ↔ finrank Bit (span Bit (Set.range x)) ≤ d := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    have le : span Bit (Set.range x) ≤ span Bit (Set.range v) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := hv i
      rw [← hc]
      exact sum_mem (fun j _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _)))
    apply (finrank_mono le).trans
    apply (finrank_span_le_card (R := Bit) (Set.range v)).trans
    simp only [Set.toFinset_range]
    exact card_image_le.trans (by simp)
  intro h
  obtain ⟨v,_,_,_,_,hs⟩ := choose_rows x _ h (fun i => subset_span (Set.mem_range_self i)) n le_rfl
  refine ⟨v,fun i => ?_⟩
  obtain ⟨r,_,hr,hv⟩ := hs i i.isLt
  have hk : x i ∈ firstRows v (i.val+1) := extend_rows hr (fun _ _ => rfl) hv
  exact (Fintype.mem_span_image_iff_exists_fun Bit).mp hk

theorem triangular_quotient {J : Type} {a : ℕ} (H : Row a →ₗ[Bit] Square n) (δ : Square n)
    (P : J → Square n →ₗ[Bit] Square n) (y : Square n) :
    (∃ z, triangular d z ∧ ∃ j x, y = z+P j (δ+H x)) ↔
    ∃ z, finrank Bit (span Bit (Set.range z)) ≤ d ∧
      ∃ j w, w ∈ LinearMap.range ((P j).comp H) ∧ y = z+(P j δ+w) := by
  simp only [triangular_rank,map_add,LinearMap.mem_range,LinearMap.comp_apply]
  constructor
  · rintro ⟨z,hz,j,x,e⟩
    exact ⟨z,hz,j,_,⟨x,rfl⟩,e⟩
  rintro ⟨z,hz,j,_,⟨x,rfl⟩,e⟩
  exact ⟨z,hz,j,x,e⟩
