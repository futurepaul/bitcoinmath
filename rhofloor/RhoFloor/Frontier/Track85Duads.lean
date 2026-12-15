module

public import RhoFloor.Frontier.Track85Cuts

@[expose] public section
namespace RhoFloor.Track85.Cuts

variable (c : Paint)

private theorem triangles (S : List Star) (h : ∀ s ∈ S, s.2.length = 3) :
    size c (blocks S) ≤ 2 * size c (stars S) := by
  induction S with
  | nil => exact le_rfl
  | cons s S ih =>
    obtain ⟨hs,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨a,b,_⟩ := decompose c s S
    rw [b,a,fan_size,clique_size,mul_add]
    refine Nat.add_le_add ?_ (ih ht)
    have e := (complement c s.2).trans hs
    generalize marked c s.2 = x, marked (flip c) s.2 = y at *
    have : x ≤ 3 := by omega
    interval_cases x <;> split <;> omega

private theorem fives (S : List Star) (h : ∀ s ∈ S, s.2.length = 5) :
    let z := size c (blocks S)
    let a := marked c (leaves S)
    z ≤ 4*a ∧ z ≤ 2*a+2*S.length ∧ z ≤ 6*S.length := by
  induction S with
  | nil => simp [blocks,leaves,size,marked]
  | cons s S ih =>
    obtain ⟨hs,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨_,b,f,_⟩ := decompose c s S
    have e := (complement c s.2).trans hs
    specialize ih ht
    dsimp only at *
    rw [b,f,clique_size,List.length_cons]
    generalize marked c s.2 = x, marked (flip c) s.2 = y at *
    have : x ≤ 5 := by omega
    interval_cases x <;> omega

/-- The distance-two pairs are partitioned by 15 triples. The remaining
pairs on this side are partitioned by six cliques of order five. -/
def design (P : Board) (X : List ℕ) (S T : List Star) : Bool :=
  (S.all fun s => s.2.length == 3) && (T.all fun s => s.2.length == 5) &&
    (X.length == 15) && (T.length == 6) && (stars S).isPerm P.edges &&
    (leaves T).isPerm (List.replicate 2 X).flatten &&
    (blocks S ++ blocks T).isPerm (clique X)

theorem design_cut (P : Board) (X : List ℕ) (S T : List Star) (cert : design P X S T) :
    size c (blocks T) ≤ 4 * size c P.edges := by
  simp only [design,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨hs,ht⟩,hx⟩,n⟩,es⟩,copies⟩,all⟩ := cert
  have go (f : Paint) (small : marked f X ≤ 7) :
      size f (blocks T) ≤ 4 * size f P.edges := by
    have a := perm f all
    rw [size_add,clique_size] at a
    have b := triangles f S hs
    rw [perm f es] at b
    have h := fives f T ht
    dsimp only at h
    rw [repeated f copies,n] at h
    have e := (complement f X).trans hx
    generalize marked f X = x at *
    interval_cases x <;> omega
  by_cases h : marked c X ≤ 7
  · exact go c h
  have e := complement c X
  simpa only [unchanged] using go (flip c) (by omega)

end RhoFloor.Track85.Cuts
