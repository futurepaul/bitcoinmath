module
public import RhoFloor.Frontier.Track117Five

@[expose] public section
namespace RhoFloor.Track117
open Track113

-- As in Track 113, one bit position for each assignment of three sites.
private theorem tables (A B C : Site) :
    ∃ r < 2^24, ∀ x i j,
      (entry 0 x i j).testBit r = A x i j ∧
      (entry 8 x i j).testBit r = B x i j ∧
      (entry 16 x i j).testBit r = C x i j := by
  let g := fun k : ℕ =>
    (if k < 8 then A else if k < 16 then B else C) (k.testBit 2) (k.testBit 1) (k.testBit 0)
  obtain ⟨r, hr, he⟩ := pack 24 g
  refine ⟨r,hr,?_⟩
  have h (k) (hk : k < 24) : (stripe 24 k).testBit r = g k := by
    rw [stripe_bit _ _ _ hk,he k hk,decide_eq_true hr,Bool.true_and]
  intro x i j
  cases x <;> cases i <;> cases j <;>
    exact ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩

private theorem all_bit (r : ℕ) (g : Bool → ℕ) :
    (both g).testBit r = true ↔ ∀ i, (g i).testBit r = true := by
  simp [both, Bool.forall_bool]

private theorem some_bit (r : ℕ) (g : Bool → ℕ) :
    (eitherBit g).testBit r = true ↔ ∃ i, (g i).testBit r = true := by
  simp [eitherBit, Bool.exists_bool]

abbrev Layout := ℕ × ℕ × ℕ × ℕ × ℕ

def index5 (p : Layout) (a b c d e : Bool) :=
  2^p.1*a.toNat + 2^p.2.1*b.toNat + 2^p.2.2.1*c.toNat +
    2^p.2.2.2.1*d.toNat + 2^p.2.2.2.2*e.toNat

def feasible (p : Layout) (i j d e : Bool) :=
  both fun a => both fun b => both fun c =>
    if blocked (index5 p a b c d e) then full 24 ^^^ triple a b c i j else full 24

def covers (p : Layout) (omitAt : Four) :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
    if ones (index5 p a b c d e) then
      eitherBit fun i => eitherBit fun j =>
        if omitAt i j d e then 0 else triple a b c i j &&& feasible p i j d e
    else full 24

def candidates5 (p : Layout) := covers p (fun _ _ _ _ => false)

def outsideMask (m : ℕ) : Four := fun i j d e => m.testBit (word4 d e i j)

def withoutCell (p : Layout) (i j d e : Bool) :=
  both fun a => both fun b => both fun c =>
    if ones (index5 p a b c d e) then
      eitherBit fun x => eitherBit fun y =>
        if x == i && y == j then 0 else triple a b c x y &&& feasible p x y d e
    else full 24

def maskProof (p : Layout) (m : ℕ) :=
  both fun i => both fun j => both fun d => both fun e =>
    full 24 ^^^ (if outsideMask m i j d e then
      withoutCell p i j d e
      else feasible p i j d e)

def masks := [0x3996,0xc996,0x3669,0xc669,0x5996,0xa996,0x5669,0xa669]

def classified (p : Layout) := masks.foldr (fun m z => maskProof p m ||| z) 0

def layouts5 : List Layout := [
  (0, 1, 2, 3, 4),
  (0, 1, 3, 2, 4),
  (0, 1, 4, 2, 3),
  (0, 2, 1, 3, 4),
  (0, 2, 3, 1, 4),
  (0, 2, 4, 1, 3),
  (0, 3, 1, 2, 4),
  (0, 3, 2, 1, 4),
  (0, 3, 4, 1, 2),
  (0, 4, 1, 2, 3),
  (0, 4, 2, 1, 3),
  (0, 4, 3, 1, 2),
  (1, 0, 2, 3, 4),
  (1, 0, 3, 2, 4),
  (1, 0, 4, 2, 3),
  (1, 2, 3, 0, 4),
  (1, 2, 4, 0, 3),
  (1, 3, 2, 0, 4),
  (1, 3, 4, 0, 2),
  (1, 4, 2, 0, 3),
  (1, 4, 3, 0, 2),
  (2, 0, 3, 1, 4),
  (2, 0, 4, 1, 3),
  (2, 1, 3, 0, 4),
  (2, 1, 4, 0, 3),
  (2, 3, 4, 0, 1),
  (2, 4, 3, 0, 1),
  (3, 0, 4, 1, 2),
  (3, 1, 4, 0, 2),
  (3, 2, 4, 0, 1)]

def Arm (p : Layout) (D : Four) := ∃ A B C : Site, ∀ a b c d e,
  let openPath := ∃ i j u v, A a i u ∧ B b u v ∧ C c v j ∧ D i j d e
  (ones (index5 p a b c d e) → openPath) ∧ (blocked (index5 p a b c d e) → ¬openPath)

theorem arm_support (p : Layout) (D : Four) (h : Arm p D) :
    ∃ r < 2^24, (candidates5 p).testBit r ∧
      ∀ m, (maskProof p m).testBit r → D = outsideMask m := by
  obtain ⟨A,B,C,H⟩ := h
  obtain ⟨r,hr,E⟩ := tables A B C
  have ht (a b c i j : Bool) : (triple a b c i j).testBit r = true ↔
      ∃ u v, A a i u ∧ B b u v ∧ C c v j := by
    simp only [triple,some_bit,Nat.testBit_and,Bool.and_eq_true,
      fun x i j => (E x i j).1, fun x i j => (E x i j).2.1, fun x i j => (E x i j).2.2,
      and_assoc]
  have hf : (full 24).testBit r = true := by rw [full_bit,decide_eq_true hr]
  have free (i j d e) (ok : D i j d e) : (feasible p i j d e).testBit r := by
    simp only [feasible,all_bit]
    intro a b c
    split
    next no =>
      have zero : (triple a b c i j).testBit r = false := by
        apply Bool.eq_false_iff.mpr
        intro pe
        obtain ⟨u,v,l,n,t⟩ := (ht ..).mp pe
        exact (H a b c d e).2 no ⟨i,j,u,v,l,n,t,ok⟩
      rw [Nat.testBit_xor,hf,zero]; rfl
    exact hf
  refine ⟨r,hr,?_,?_⟩
  · simp only [candidates5,covers,all_bit,Bool.false_eq_true,ite_false]
    intro a b c d e
    split
    next yes =>
      obtain ⟨i,j,u,v,l,n,t,ok⟩ := (H a b c d e).1 yes
      simp only [some_bit,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨i,j,(ht ..).mpr ⟨u,v,l,n,t⟩,free _ _ _ _ ok⟩
    exact hf
  intro m hit
  simp only [maskProof,all_bit,Nat.testBit_xor,hf] at hit
  funext i j d e
  specialize hit i j d e
  cases z : outsideMask m i j d e
  · apply Bool.eq_false_iff.mpr
    intro yes
    simp [z,free i j d e yes] at hit
  by_contra wrong
  have keep : (withoutCell p i j d e).testBit r := by
    simp only [withoutCell,all_bit]
    intro a b c
    split
    next yes =>
      obtain ⟨x,y,u,v,l,n,t,ok⟩ := (H a b c d e).1 yes
      have ne : ¬(x == i && y == j) = true := by
        simp only [Bool.and_eq_true,beq_iff_eq]
        rintro ⟨rfl,rfl⟩; exact wrong ok
      simp only [some_bit]
      refine ⟨x,y,?_⟩
      rw [ite_eq_right ne,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(ht ..).mpr ⟨u,v,l,n,t⟩,free _ _ _ _ ok⟩
    exact hf
  simp [z,keep] at hit

theorem mask_member (p : Layout) (r : ℕ) (h : (classified p).testBit r) :
    ∃ m ∈ masks, (maskProof p m).testBit r := by
  unfold classified at h
  generalize masks = ms at *
  induction ms with
  | nil => simp at h
  | cons m ms ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with yes|more
    · exact ⟨m,by simp,yes⟩
    obtain ⟨t,a,b⟩ := ih more
    exact ⟨t,List.mem_cons_of_mem _ a,b⟩

end RhoFloor.Track117
