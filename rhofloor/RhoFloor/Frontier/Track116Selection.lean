module
public import RhoFloor.Frontier.Track116Contraction

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {X V : Type} [DecidableEq V]

theorem representatives [Fintype X] (f : X → V) (b : Finset V) (sub : b ⊆ univ.image f) :
    ∃ a : Finset X, a.image f = b ∧ #a = #b := by
  induction b using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert v b hv ih =>
    obtain ⟨a,rfl,ha⟩ := ih ((subset_insert ..).trans sub)
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sub (mem_insert_self ..))
    have hx : x ∉ a := fun e => hv (mem_image_of_mem f e)
    exact ⟨insert x a,by rw [image_insert],by rw [card_insert_of_notMem hx,card_insert_of_notMem hv,ha]⟩

def Window (read : X → V) (ports : V → Finset V) (fan : V → ℕ) (o : V) (K l : ℕ) :=
  ∃ (F : Finset X) (U H : Finset V), o ∉ U ∧ #F ≤ K ∧ #H+l ≤ #F ∧
    F.image read ⊆ U ∪ H ∧ ends ports U ⊆ U ∪ H ∧ (∑ v ∈ U, fan v) ≤ 2*K

theorem repeated_reads [Fintype X] (read : X → V) (ports : V → Finset V) (fan : V → ℕ) (o : V) (K l : ℕ)
    (small : 2*l ≤ K) (repeatCount : #(univ.image read)+l ≤ Fintype.card X) :
    Window read ports fan o K l := by
  obtain ⟨a,eq,sz⟩ := representatives read _ Subset.rfl
  obtain ⟨b,sub,e⟩ := exists_subset_card_eq (show l ≤ #(univ \ a) by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,sz]; omega)
  obtain ⟨c,hc,h⟩ := representatives (fun x : a => read x.val) (b.image read) (by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,he⟩ := mem_image.mp (show read x ∈ a.image read by rw [eq]; simp)
    exact mem_image.mpr ⟨⟨_,hy⟩,mem_univ _,he⟩)
  let z := c.image Subtype.val
  have dis : Disjoint b z := by
    apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact (mem_sdiff.mp (sub hx)).2 y.property
  have zc : #z = #(b.image read) := (card_image_of_injective _ Subtype.val_injective).trans h
  have bound := card_image_le (f := read) (s := b)
  refine ⟨b ∪ z,∅,b.image read,by simp,?_,?_,?_,by simp [ends],by simp⟩
  · rw [card_union_of_disjoint dis,zc]; omega
  · rw [card_union_of_disjoint dis,zc]; omega
  rw [image_union,show z.image read = b.image read by unfold z; rw [image_image]; exact hc]
  simp



theorem branch_excess (B G : Finset V) (deg : V → ℕ) (sub : B ⊆ G)
    (branch : ∀ v ∈ G, 2 ≤ deg v) :
    2*#B + #(G \ B) ≤ (∑ v ∈ G, (deg v-1)) + #{v ∈ B | deg v = 2} := by
  have eq := card_sdiff_add_card_eq_card sub
  have h : #G + #B ≤ (∑ v ∈ G, (deg v-1)) + #{v ∈ B | deg v = 2} := by
    have e : G.filter (· ∈ B) = B := filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)
    have f : B.filter (fun v => deg v = 2) = G.filter (fun v => v ∈ B ∧ deg v = 2) := by
      rw [← filter_filter,e]
    rw [f]
    conv => lhs; rhs; rw [← e]
    rw [card_filter,card_filter,← sum_add_distrib]
    exact by
      have localSum := sum_le_sum (s := G) (f := fun v => 1 + if v ∈ B then 1 else 0)
        (g := fun v => deg v-1 + if v ∈ B ∧ deg v = 2 then 1 else 0) (fun v hv => by
          have := branch v hv
          split_ifs <;> grind)
      simpa [sum_add_distrib] using localSum
  omega

def hide (B : Finset V) (ports : V → Finset V) (v : V) :=
  (ports v).image fun w => if w ∈ B then none else some w

theorem outside_count (B U : Finset V) (ports : V → Finset V) :
    #(ends ports U \ B) ≤ #(ends (hide B ports) U) := (lifting ports B U).1

theorem graph_window [Fintype X] (read : X → V) (ports : V → Finset V) (fan : V → ℕ) (o : V)
    (B U : Finset V) (K l : ℕ) (priv : B ⊆ univ.image read) (sub : U ⊆ B)
    (out : o ∉ B) (degree : ∀ v ∈ U, fan v = 2) (pins : ∀ i, #(ports i) ≤ fan i) (small : 3*#U ≤ K)
    (gain : #(ends (hide B ports) U)+l ≤ #U) : Window read ports fan o K l := by
  let Y := (ends ports U ∩ B) \ U
  let Z := ends ports U \ B
  have yb : Y ⊆ B := sdiff_subset.trans inter_subset_right
  obtain ⟨F,fe,sz⟩ := representatives read (U ∪ Y) ((union_subset sub yb).trans priv)
  have sum : (∑ v ∈ U, fan v) = 2*#U := by
    rw [sum_congr rfl degree]; simp [mul_comm]
  have cnt : #Y ≤ 2*#U := (card_le_card (sdiff_subset.trans inter_subset_left)).trans
    (card_biUnion_le.trans ((sum_le_sum fun i _ => pins i).trans sum.le))
  have dis : Disjoint U Y := disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m
  rw [card_union_of_disjoint dis] at sz
  refine ⟨F,U,Y ∪ Z,fun h => out (sub h),by omega,?_,?_,?_,by omega⟩
  · have := card_union_le Y Z
    have z : #Z ≤ _ := outside_count B U ports
    omega
  · rw [fe]
    exact union_subset_union Subset.rfl subset_union_left
  intro x hx
  simp [Y,Z,hx]
  tauto

end RhoFloor.Track116
