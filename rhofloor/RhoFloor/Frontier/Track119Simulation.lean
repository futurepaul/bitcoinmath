module
public import RhoFloor.Frontier.Track119Grid

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def sparse (r : I → ℚ) (c : J → ℚ) (i : I) (j : J) (x : I) (y : J) :=
  (if y = j then r x else 0)+(if x = i then c y-(if y = j then ∑ k, r k else 0) else 0)

theorem sparse_margins (r : I → ℚ) (c : J → ℚ) (i : I) (j : J)
    (eq : ∑ k, r k = ∑ k, c k) :
    (∀ x, ∑ y, sparse r c i j x y = r x) ∧
    (∀ y, ∑ x, sparse r c i j x y = c y) ∧
    #{p : I × J | sparse r c i j p.1 p.2 ≠ 0} ≤ Fintype.card I+Fintype.card J-1 := by
  refine ⟨fun x => ?_,fun y => ?_,?_⟩
  · by_cases h : x = i <;> simp [sparse,h,sum_add_distrib,sum_sub_distrib,eq]
  · by_cases h : y = j <;> simp [sparse,h,sum_add_distrib]
  let row := ({i} : Finset I) ×ˢ (univ : Finset J)
  let col := (univ.erase i) ×ˢ ({j} : Finset J)
  have sub : univ.filter (fun p : I × J => sparse r c i j p.1 p.2 ≠ 0) ⊆ row ∪ col := by
    rintro ⟨x,y⟩ hp
    by_cases h : x = i
    · simp [row,h]
    by_cases e : y = j
    · simp [col,h,e]
    exact False.elim ((mem_filter.mp hp).2 (by simp [sparse,h,e]))
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  simp [row,col]
  have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

theorem margins_agree {G : Type} [Fintype G] (v w : Grid G I J → ℚ)
    (row : ∀ s i, ∑ j, v (s,i,j) = ∑ j, w (s,i,j))
    (col : ∀ s j, ∑ i, v (s,i,j) = ∑ i, w (s,i,j))
    (f : Grid G I J → ℚ) (hf : additive f) : inner f v = inner f w := by
  obtain ⟨a,b,h⟩ := hf
  simp only [inner,Fintype.sum_prod_type,h,add_mul,sum_add_distrib]
  congr 1
  · simp_rw [← mul_sum,row]
  exact sum_congr rfl fun s _ => by rw [sum_comm,sum_comm (s := univ) (t := univ)
    (f := fun i j => b s j*w (s,i,j))]; simp_rw [← mul_sum,col]

theorem sparse_join {K : Type} [Fintype K] (u : I → K) (v : J → K) (x : I → ℚ) (y : J → ℚ) :
    (∑ i, ∑ j, if u i = v j then x i*y j else 0) =
      ∑ k ∈ univ.image u, (∑ i, if u i = k then x i else 0)*(∑ j, if v j = k then y j else 0) := by
  simp_rw [sum_mul]
  rw [sum_comm (s := univ.image u)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (u i)]
  · simp [mul_sum,eq_comm]
  · intro k _ ne
    simp [Ne.symm ne]
  simp

variable {X : Type} [Fintype X]

theorem robust (L G : X → ℚ) (A H : X → X → ℚ) (c : ℚ) (v : X → ℚ) (hv : signs v) :
    (score c L A v-score c G H v)^2 ≤
      2*Fintype.card X*(∑ i, (L i-G i)^2)+
      2*(Fintype.card X:ℚ)^2*∑ j, ∑ i, (A i j-H i j)^2 := by
  have sqv (i) : v i^2 = 1 := by rcases hv i with h|h <;> rw [h] <;> norm_num
  let x := inner L v-inner G v
  let y := quad A v v-quad H v v
  have a : x^2 ≤ (∑ i, (L i-G i)^2)*Fintype.card X := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => L i-G i) v
    simpa [sqv,sub_mul,sum_sub_distrib,inner,x] using h
  have b : y^2 ≤ (∑ j, ∑ i, (A i j-H i j)^2)*(Fintype.card X:ℚ)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ
      (fun p : X × X => A p.2 p.1-H p.2 p.1) (fun p => v p.2*v p.1)
    simp only [mul_pow,sqv,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,
      mul_one,sub_mul,sum_sub_distrib,← mul_assoc] at h
    simpa only [y,quad,inner,sum_mul,Fintype.card_prod,Nat.cast_mul,Nat.cast_pow,← sq] using h
  rw [show score c L A v-score c G H v = x+y by unfold x y score; ring]
  nlinarith [sq_nonneg (x-y)]

section Projection

variable {G : Type} [Nonempty I] [Nonempty J]

def mean {Y : Type} [Fintype Y] (v : Y → ℚ) := (∑ i, v i)/Fintype.card Y

theorem mean_translate (v : I → ℚ) (a : ℚ) :
    mean (fun i => v i+a) = mean v+a ∧ mean (fun i => a+v i) = a+mean v := by
  have h : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp only [mean,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div]
  constructor <;> field_simp

def project (v : Grid G I J → ℚ) (x : Grid G I J) :=
  mean (fun j => v (x.1,x.2.1,j)) + mean (fun i => v (x.1,i,x.2.2)) -
    mean (fun i => mean (fun j => v (x.1,i,j)))

omit [Nonempty I] [Nonempty J] in
theorem projection_additive (v : Grid G I J → ℚ) : additive (project v) :=
  ⟨fun s i => mean (fun j => v (s,i,j)),
    fun s j => mean (fun i => v (s,i,j))-mean (fun i => mean (fun k => v (s,i,k))),
    fun _ _ _ => by simp [project]; ring⟩

theorem fixed_projection (v : Grid G I J → ℚ) : project v = v ↔ additive v := by
  refine ⟨fun h => h ▸ projection_additive v,?_⟩
  rintro ⟨a,b,h⟩
  funext x
  obtain ⟨s,i,j⟩ := x
  simp only [project,h,(mean_translate ..).1,(mean_translate ..).2]
  ring

theorem projected_criterion [Fintype G] (c : ℚ) (L : Grid G I J → ℚ)
    (M : Grid G I J → Grid G I J → ℚ) (sym : symmetric M)
    (a : I → I) (b : J → J) (ha : ∀ i, a i ≠ i) (hb : ∀ j, b j ≠ j) :
    invariant additive (score c L M) ↔ project L = L ∧
      ∀ y, project (fun x => complete M (corner M a b) x y) =
        (fun x => complete M (corner M a b) x y) := by
  simp only [fixed_projection]
  exact global_criterion _ _ _ sym a b ha hb (Classical.arbitrary I) (Classical.arbitrary J)

end Projection

theorem sorted_pointer (c : J → ℕ) (k : ℕ) :
    (∑ j, min (k+1) (c j)) = (∑ j, min k (c j)) + #{j | k < c j} := by
  rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> omega

theorem grouped_pairs {K : Type} [Fintype K] (u : I → K) (v : J → K)
    (x : I → ℚ) (y : J → ℚ) (p : ℚ) :
    (∑ i, ∑ j, if u i = v j then p*(x i*y j) else 0) =
      p*∑ k ∈ univ.image u, (∑ i, if u i = k then x i else 0)*(∑ j, if v j = k then y j else 0) := by
  rw [← sparse_join]
  simp [mul_sum]

open Filter

theorem hierarchy_grid {Path Space Query : Type} (yes : ℕ → Prop) (acc : ℕ → Path → Prop)
    (big : ℕ → Space → Prop) (asks : ℕ → Path → Query → Prop)
    (passes : Space → Query → Prop) (fast : Set (ℕ → Prop))
    (sound : ∀ m p, acc m p → yes m)
    (clock : (fun m => ∃ p U, acc m p ∧ big m U ∧ ∀ q, asks m p q → passes U q) ∈ fast)
    (hierarchy : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∃ᶠ m in atTop, yes m ∧ ∀ p, acc m p → ∀ U, big m U → ∃ q, asks m p q ∧ ¬ passes U q := by
  by_contra h
  apply hierarchy _ clock
  filter_upwards [not_frequently.mp h] with m bad
  constructor
  · intro good
    by_contra! no
    refine bad ⟨good,fun p hp U hu => ?_⟩
    exact no p U hp hu
  rintro ⟨p,_,ok,_⟩
  exact sound m p ok

end
end RhoFloor.Track119
