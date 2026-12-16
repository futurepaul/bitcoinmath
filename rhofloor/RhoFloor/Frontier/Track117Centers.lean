module
public import RhoFloor.Frontier.Track117ThetaJ

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem all_theta : ∀ p ∈ thetaOrders, excluded p := by
  intro p hp
  simp only [thetaOrders,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact theta0
  · exact theta1
  · exact theta2
  · exact theta3
  · exact theta4
  · exact theta5
  · exact theta6
  · exact theta7
  · exact theta8
  · exact theta9
  · exact theta10
  · exact theta11
  · exact theta12
  · exact theta13
  · exact theta14
  · exact theta15
  · exact theta16
  · exact theta17
  · exact theta18
  · exact theta19
  · exact theta20
  · exact theta21
  · exact theta22
  · exact theta23
  · exact theta24
  · exact theta25
  · exact theta26
  · exact theta27
  · exact theta28
  · exact theta29
private theorem all_bit (r : ℕ) (g : Bool → ℕ) :
    (both g).testBit r = true ↔ ∀ i, (g i).testBit r = true := by
  simp [both, Bool.forall_bool]

private theorem some_bit (r : ℕ) (g : Bool → ℕ) :
    (eitherBit g).testBit r = true ↔ ∃ i, (g i).testBit r = true := by
  simp [eitherBit, Bool.exists_bool]

theorem two_tables (A B : Site) :
    ∃ r < 2^16, ∀ x i j, (port 0 x i j).testBit r = A x i j ∧
      (port 8 x i j).testBit r = B x i j := by
  let g := fun k : ℕ => (if k < 8 then A else B) (k.testBit 2) (k.testBit 1) (k.testBit 0)
  obtain ⟨r, hr, he⟩ := pack 16 g
  refine ⟨r,hr,?_⟩
  have h (k) (hk : k < 16) : (stripe 16 k).testBit r = g k := by
    rw [stripe_bit _ _ _ hk,he k hk,decide_eq_true hr,Bool.true_and]
  intro x i j
  cases x <;> cases i <;> cases j <;> exact ⟨h _ (by decide), h _ (by decide)⟩

def HalfPaths (H : Four) := ∃ A B : Site, ∀ a b i j, H a b i j ↔ ∃ k, A a i k ∧ B b k j
def usable (p : Layout) (H : Four) :=
  ∀ a b c d e, ones (index5 p a b c d e) → ∃ i j, H a b i j ∧
    ∀ x y, blocked (index5 p x y c d e) → ¬H x y i j

theorem normalize_half {p : Layout} (done : sideCheck p = 0) {H : Four} (pair : HalfPaths H)
    (ok : usable p H) :
    ∃ h ∈ sideList p, ∃ s t, ∀ a b i j, H a b i j = encoded h a b (swapBit s i) (swapBit t j) := by
  obtain ⟨A,B,path⟩ := pair
  obtain ⟨r,hr,E⟩ := two_tables A B
  have eq (a b i j) : (wing a b i j).testBit r = H a b i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [wing,some_bit,Nat.testBit_and,Bool.and_eq_true,fun x i j => (E x i j).1,
      fun x i j => (E x i j).2,path]
  have hf : (full 16).testBit r = true := by rw [full_bit,decide_eq_true hr]
  have active : (sideTest p).testBit r := by
    simp only [sideTest,all_bit]
    intro a b c d e
    split
    next yes =>
      obtain ⟨i,j,h,no⟩ := ok _ _ _ _ _ yes
      simp only [some_bit,Nat.testBit_and,Bool.and_eq_true,eq]
      refine ⟨i,j,h,?_⟩
      simp only [sideOK,all_bit]
      intro x y
      split
      next g => rw [Nat.testBit_xor,hf,eq,Bool.eq_false_iff.mpr (no _ _ g)]; rfl
      exact hf
    exact hf
  have found : ((sideList p).foldr (fun h z => identifies h ||| z) 0).testBit r := by
    have u := congrArg (fun n : ℕ => n.testBit r) done
    simp only [sideCheck,Nat.testBit_and,Nat.testBit_xor,active,hf] at u
    cases k : ((sideList p).foldr (fun h z => identifies h ||| z) 0).testBit r <;> simp [k] at u ⊢
  have member (xs : List ℕ) (hit : (xs.foldr (fun h z => identifies h ||| z) 0).testBit r) :
      ∃ h ∈ xs, (identifies h).testBit r := by
    induction xs with
    | nil => simp at hit
    | cons h xs ih =>
      rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with yes|more
      · exact ⟨h,by simp,yes⟩
      obtain ⟨t,a,b⟩ := ih more
      exact ⟨t,List.mem_cons_of_mem _ a,b⟩
  obtain ⟨h,mem,u⟩ := member _ found
  simp only [identifies,some_bit,all_bit] at u
  obtain ⟨s,t,hst⟩ := u
  refine ⟨h,mem,s,t,fun a b i j => ?_⟩
  specialize hst a b i j
  cases z : encoded h a b (swapBit s i) (swapBit t j) <;>
    simp [z,Nat.testBit_xor,hf,eq] at hst ⊢ <;> exact hst

def joined (H K : Four) (P Q : Site) (a b c d u v : Bool) :=
  ∃ i j l r, H a b i j ∧ K c d l r ∧ P i l u ∧ Q j r v

def Theta (p : Layout) (H K : Four) := ∃ P Q E : Site, ∀ a b c d e,
  let accepts := ∃ u v, joined H K P Q a b c d u v ∧ E e u v
  (ones (index5 p a b c d e) → accepts) ∧ (blocked (index5 p a b c d e) → ¬accepts)

theorem two_usable {p : Layout} {H K : Four} (h : Theta p H K) :
    usable p H ∧ usable (flipSide p) K := by
  obtain ⟨P,Q,E,w⟩ := h
  have flip (a b c d e) : index5 (flipSide p) a b c d e = index5 p c d a b e := by
    unfold index5 flipSide; dsimp; omega
  constructor
  · intro a b c d e yes
    obtain ⟨u,v,⟨i,j,l,r,s,t,x,y⟩,g⟩ := (w a b c d e).1 yes
    exact ⟨i,j,s,fun f k no ok => (w f k c d e).2 no ⟨u,v,⟨i,j,l,r,ok,t,x,y⟩,g⟩⟩
  intro a b c d e yes
  rw [flip] at yes
  obtain ⟨u,v,⟨i,j,l,r,s,t,x,y⟩,g⟩ := (w c d a b e).1 yes
  refine ⟨l,r,t,fun f k no ok => ?_⟩
  rw [flip] at no
  exact (w c d f k e).2 no ⟨u,v,⟨i,j,l,r,s,ok,x,y⟩,g⟩

theorem change_endpoints {p : Layout} {H K : Four} (h : Theta p H K)
    (a b c d : Bool) (F G : Four)
    (left : ∀ x y i j, H x y i j = F x y (swapBit a i) (swapBit b j))
    (right : ∀ x y i j, K x y i j = G x y (swapBit c i) (swapBit d j)) : Theta p F G := by
  obtain ⟨P,Q,E,W⟩ := h
  let U : Site := fun i l => P (swapBit a i) (swapBit c l)
  let V : Site := fun j r => Q (swapBit b j) (swapBit d r)
  have invol (s i) : swapBit s (swapBit s i) = i := by cases s <;> cases i <;> rfl
  have eq (x y z t u v) : joined F G U V x y z t u v ↔ joined H K P Q x y z t u v := by
    constructor <;> rintro ⟨i,j,l,r,hi,hj,hl,hr⟩
    · exact ⟨_,_,_,_,by rw [left,invol,invol]; exact hi,by rw [right,invol,invol]; exact hj,
        show P (swapBit a i) (swapBit c l) u from hl,show Q (swapBit b j) (swapBit d r) v from hr⟩
    rw [left] at hi
    rw [right] at hj
    exact ⟨_,_,_,_,hi,hj,by simpa [U,invol] using hl,by simpa [V,invol] using hr⟩
  refine ⟨U,V,E,fun x y z t e => ?_⟩
  simpa only [eq] using W x y z t e

theorem bridge_exclusion {p : Layout} {h k : ℕ} (done : centerTest p h k = 0) :
    ¬Theta p (encoded h) (encoded k) := by
  rintro ⟨P,Q,E,W⟩
  obtain ⟨r,hr,A⟩ := two_tables P Q
  have eq (a b c d u v) : (bridge h k a b c d u v).testBit r ↔
      joined (encoded h) (encoded k) P Q a b c d u v := by
    simp only [bridge,joined,some_bit]
    apply exists_congr; intro i
    apply exists_congr; intro j
    apply exists_congr; intro l
    apply exists_congr; intro t
    cases x : encoded h a b i j <;> cases y : encoded k c d l t <;>
      simp [Nat.testBit_and,(A i l u).1,(A j t v).2]
  have hf : (full 16).testBit r = true := by rw [full_bit,decide_eq_true hr]
  suffices (centerTest p h k).testBit r by simp [done] at this
  simp only [centerTest,all_bit]
  intro a b c d e
  split
  next yes =>
    obtain ⟨u,v,t,s⟩ := (W a b c d e).1 yes
    simp only [some_bit,Nat.testBit_and,Bool.and_eq_true,eq]
    refine ⟨u,v,t,?_⟩
    simp only [tipOK,all_bit]
    intro i j l g
    split
    next no =>
      have zero : (bridge h k i j l g u v).testBit r = false :=
        Bool.eq_false_iff.mpr fun ok => (W i j l g e).2 no ⟨u,v,(eq ..).mp ok,s⟩
      rw [Nat.testBit_xor,hf,zero]; rfl
    exact hf
  exact hf

theorem no_two_two_one {p : Layout} (hp : p ∈ thetaOrders) {H K : Four}
    (left : HalfPaths H) (right : HalfPaths K) : ¬Theta p H K := by
  intro t
  obtain ⟨a,b,c⟩ := all_theta p hp
  obtain ⟨h,hh,u,v,hf⟩ := normalize_half a left (two_usable t).1
  obtain ⟨k,hk,w,z,kg⟩ := normalize_half b right (two_usable t).2
  exact bridge_exclusion (c h hh k hk) (change_endpoints t u v w z _ _ hf kg)

end RhoFloor.Track117
