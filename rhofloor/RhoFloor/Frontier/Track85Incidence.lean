module

public import RhoFloor.Frontier.Track85Cuts

@[expose] public section
namespace RhoFloor.Track85.Cuts

private theorem moment_step {d x y : ℕ} (hd : d = 3 ∨ d = 4)
    (h : x+y = d) (t : Bool) :
    let e := if t then y else x
    let z := if t then 1 else 0
    d*z ≤ e+x ∧ x*y+d*z ≤ e+(d-2)*x+2*z ∧
    x*y+2*d*z ≤ 2*e+(d-3)*x+6*z := by
  have : x ≤ 4 := by omega
  have hy : y = d-x := by omega
  rw [hy]
  interval_cases x <;> rcases hd with rfl|rfl <;> cases t <;> decide

private theorem moments (c : Paint) (S : List Star) {d : ℕ} (hd : d = 3 ∨ d = 4)
    (degrees : ∀ s ∈ S, s.2.length = d) :
    let e := size c (stars S)
    let a := marked c (leaves S)
    let y := marked c (hubs S)
    let w := size c (blocks S)
    d*y ≤ e+a ∧ w+d*y ≤ e+(d-2)*a+2*y ∧
    w+2*d*y ≤ 2*e+(d-3)*a+6*y ∧ ∃ z, e+2*z = a+d*y := by
  induction S with
  | nil => simp [stars,leaves,hubs,blocks,size,marked]
  | cons s S ih =>
    obtain ⟨h,h'⟩ := List.forall_mem_cons.mp degrees
    have m := moment_step hd ((complement c s.2).trans h) (c s.1)
    obtain ⟨a,b,f,g⟩ := decompose c s S
    specialize ih h'
    dsimp only at *
    rw [a,b,f,g,fan_size,clique_size]
    simp only [Nat.mul_add]
    obtain ⟨_,_,_,z,hz⟩ := ih
    refine ⟨by omega,by omega,by omega,?_⟩
    have hl := (complement c s.2).trans h
    cases ht : c s.1
    · exact ⟨z,by simp only [Bool.false_eq_true,↓reduceIte,mul_zero]; omega⟩
    exact ⟨z+marked c s.2,by simp only [↓reduceIte,mul_one]; omega⟩

def incidence (P : Board) (X Y : List ℕ) (d : ℕ) (S : List Star) : Bool :=
  (S.all fun s => s.2.length == d) && (hubs S == Y) &&
    (leaves S).isPerm (List.replicate d X).flatten &&
    (stars S).isPerm P.edges && (blocks S).isPerm (clique X)

private theorem lower (P : Board) (X Y : List ℕ) (c : Paint) {d n p q : ℕ}
    (kind : (d = 3 ∧ n = 7 ∧ p = 1 ∧ q = 3) ∨ (d = 4 ∧ n = 13 ∧ p = 16 ∧ q = 69))
    (S : List Star) (cert : incidence P X Y d S)
    (hx : X.length = n) (hy : Y.length = n)
    (total : size c P.edges + size c P.pairs =
      marked c X * marked (flip c) Y + marked c Y * marked (flip c) X)
    (ord : marked c X ≤ marked c Y) (small : marked c X + marked c Y ≤ n) :
    p * size c P.pairs ≤ q * size c P.edges := by
  simp only [incidence,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨degrees,hubs_eq⟩,copies⟩,edges⟩,squares⟩ := cert
  have m := moments c S (by omega : d = 3 ∨ d = 4) degrees
  dsimp only at m
  rw [perm c edges,perm c squares,clique_size,hubs_eq,repeated c copies] at m
  have cx := (complement c X).trans hx
  have cy := (complement c Y).trans hy
  generalize marked c X = x, marked c Y = y, marked (flip c) X = u,
    marked (flip c) Y = v at *
  have e : size c P.edges + size c P.pairs + 2*x*y = n*(x+y) := by
    rw [total]
    nlinarith [congrArg (fun z => z*y) cx,congrArg (fun z => z*x) cy]
  clear total
  rcases kind with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · have : x ≤ 3 := by omega
    interval_cases x <;> norm_num at m e ⊢ <;> omega
  have : x ≤ 6 := by omega
  interval_cases x <;> norm_num at m e ⊢ <;> try omega
  have : y ≤ 7 := by omega
  interval_cases y <;> omega

theorem incidence_cut (P : Board) (X Y : List ℕ) (c : Paint) {d n p q : ℕ}
    (kind : (d = 3 ∧ n = 7 ∧ p = 1 ∧ q = 3) ∨ (d = 4 ∧ n = 13 ∧ p = 16 ∧ q = 69))
    (S T : List Star) (s : incidence P X Y d S) (t : incidence P Y X d T)
    (hx : X.length = n) (hy : Y.length = n)
    (all : (P.edges ++ P.pairs).isPerm (complete X Y)) :
    p * size c P.pairs ≤ q * size c P.edges := by
  have go (f : Paint) (small : marked f X + marked f Y ≤ n) :
      p * size f P.pairs ≤ q * size f P.edges := by
    have h := perm f all
    rw [size_add,complete_size] at h
    rcases le_total (marked f X) (marked f Y) with hxy|hyx
    · exact lower P X Y f kind S s hx hy h hxy small
    exact lower P Y X f kind T t hy hx (h.trans (add_comm ..)) hyx (by omega)
  by_cases h : marked c X + marked c Y ≤ n
  · exact go c h
  have a := complement c X
  have b := complement c Y
  simpa only [unchanged] using go (flip c) (by omega)

end RhoFloor.Track85.Cuts
