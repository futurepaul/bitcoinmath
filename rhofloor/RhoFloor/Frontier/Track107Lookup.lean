module
public import RhoFloor.Frontier.Track107Queries
public import RhoFloor.Frontier.Track107Scale

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {X I : Type}

abbrev Wire (X : Type) := X → Bool

-- A bank consists of all currently available wires. Adding one binary operation
-- leaves all previously computed wires available, including sharing across rows.
def gateFrom (S : Set (Wire X)) (w : Wire X) :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ op : Bool → Bool → Bool, w = fun i => op (x i) (y i)

def build (S : Set (Wire X)) : ℕ → Set (Wire X) → Prop :=
  Nat.rec (motive := fun _ => Set (Wire X) → Prop) (fun T => T = S)
    (fun _ prev T => ∃ V, prev V ∧ ∃ f, gateFrom V f ∧ T = insert f V)

theorem append_build {S T U : Set (Wire X)} {a b : ℕ}
    (h : build S a T) (k : build T b U) : build S (a+b) U := by
  induction b generalizing U with
  | zero => change U = T at k; subst U; exact h
  | succ b ih =>
    obtain ⟨V,hV,f,hf,rfl⟩ := k
    exact ⟨V,ih hV,f,hf,rfl⟩

theorem batch {S : Set (Wire X)} (A : Finset I) (f : I → Wire X)
    (h : ∀ i ∈ A, gateFrom S (f i)) :
    ∃ T, build S (#A) T ∧ S ⊆ T ∧ ∀ i ∈ A, f i ∈ T := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,rfl,Set.Subset.rfl,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨T,hT,sub,has⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    obtain ⟨x,hx,y,hy,op,e⟩ := h i (mem_insert_self ..)
    rw [card_insert_of_notMem hi]
    refine ⟨insert (f i) T,⟨T,hT,f i,⟨x,sub hx,y,sub hy,op,e⟩,rfl⟩,
      sub.trans (Set.subset_insert ..),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (has _ hj)

theorem minterms {r : ℕ} (x : X → Tape r) (S : Set (Wire X)) (one : (fun _ => true) ∈ S)
    (free : ∀ i, (fun p => x p i) ∈ S) :
    ∃ n T, n+2 ≤ 2*2^r ∧ build S n T ∧ S ⊆ T ∧
      ∀ a : Tape r, (fun p => decide (x p = a)) ∈ T := by
  induction r with
  | zero =>
    refine ⟨0,S,by decide,rfl,Set.Subset.rfl,fun a => ?_⟩
    simpa [show ∀ p, x p = a from fun _ => Subsingleton.elim ..] using one
  | succ r ih =>
    let rest (p : X) (i : Fin r) := x p i.succ
    obtain ⟨n,T,lim,ht,sub,all⟩ := ih rest (fun i => free i.succ)
    let f (a : Tape (r+1)) (p : X) := decide (x p = a)
    have ok (a : Tape (r+1)) : gateFrom T (f a) := by
      refine ⟨_,all (fun i => a i.succ),_,sub (free 0),fun b c => b && decide (c = a 0),?_⟩
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq,Bool.and_eq_true]
      constructor
      · intro e; simp [rest,e]
      rintro ⟨e,h⟩
      exact funext (Fin.cases h (fun i => congrFun e i))
    obtain ⟨U,b,s,t⟩ := batch univ f (fun i _ => ok i)
    refine ⟨_,U,?_,append_build ht b,sub.trans s,fun a => t _ (mem_univ a)⟩
    rw [card_univ,tape_count,pow_succ]
    omega

variable [DecidableEq I]

def lowMask (x : X → I) (A : Finset I) (p : X) := decide (x p ∈ A)

theorem mask_bank [Fintype I] (x : X → I) (S : Set (Wire X))
    (zero : (fun _ => false) ∈ S) (single : ∀ i, (fun p => decide (x p = i)) ∈ S) :
    ∃ T, build S (#{A : Finset I | 2 ≤ #A}) T ∧ S ⊆ T ∧ ∀ A, lowMask x A ∈ T := by
  let big := univ.filter (fun A : Finset I => 2 ≤ #A)
  have step (D : Finset (Finset I)) (sub : D ⊆ big)
      (down : ∀ A ∈ D, ∀ B ∈ big, #B < #A → B ∈ D) :
      ∃ T, build S (#D) T ∧ S ⊆ T ∧ ∀ A, (A ∈ big → A ∈ D) → lowMask x A ∈ T := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      by_cases h : D.Nonempty
      · obtain ⟨A,ha,maxA⟩ := exists_max_image D card h
        obtain ⟨T,buildT,includeS,got⟩ := ih (D.erase A) (erase_ssubset ha)
          ((erase_subset ..).trans sub) (by
            intro C hc B hb lt
            have mem := (mem_erase.mp hc).2
            exact mem_erase.mpr ⟨fun eq => by rw [eq] at lt; exact lt.not_ge (maxA C mem),
              down _ mem _ hb lt⟩)
        have large := (mem_filter.mp (sub ha)).2
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #A by omega)
        have less := card_erase_lt_of_mem hi
        have parent := got (A.erase i) (fun hb => mem_erase.mpr
          ⟨(ne_of_lt less) ∘ congrArg card,down _ ha _ hb less⟩)
        have gate : gateFrom T (lowMask x A) := by
          refine ⟨_,parent,_,includeS (single i),Bool.or,?_⟩
          funext p
          apply Bool.eq_iff_iff.mpr
          by_cases e : x p = i <;> simp [lowMask,e,hi]
        have size : #D = #(D.erase A)+1 := (card_erase_add_one ha).symm
        rw [size]
        refine ⟨insert (lowMask x A) T,⟨_,buildT,_,gate,rfl⟩,includeS.trans (Set.subset_insert ..),?_⟩
        intro B hb
        by_cases e : B = A
        · subst B; exact Set.mem_insert _ _
        exact Set.mem_insert_of_mem _ (got _ fun t => mem_erase.mpr ⟨e,hb t⟩)
      rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨S,rfl,Set.Subset.rfl,?_⟩
      intro A ha
      have small : #A < 2 := lt_of_not_ge (fun e => notMem_empty A (ha (mem_filter.mpr ⟨mem_univ _,e⟩)))
      rcases Nat.eq_zero_or_pos (#A) with e|e
      · rw [card_eq_zero.mp e]; convert zero using 1; funext; simp [lowMask]
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
      convert single i using 1; funext; simp [lowMask]
  obtain ⟨T,hT,sub,ok⟩ := step big Subset.rfl (fun _ _ _ h _ => h)
  exact ⟨T,hT,sub,fun A => ok A id⟩

theorem row_select (S : Set (Wire X)) (row : X → I) (y : X → Bool)
    (zero : (fun _ => false) ∈ S) (isRow : ∀ i, (fun x => decide (row x = i)) ∈ S)
    (pattern : I → Wire X) (low : ∀ i, pattern i ∈ S)
    (right : ∀ x, pattern (row x) x = y x) (A : Finset I) :
    ∃ T, build S (2*#A) T ∧ S ⊆ T ∧ (fun x => lowMask row A x && y x) ∈ T := by
  induction A using Finset.induction_on with
  | empty => refine ⟨S,rfl,Set.Subset.rfl,?_⟩; simpa [lowMask] using zero
  | @insert i A hi ih =>
    obtain ⟨T,hT,sub,prev⟩ := ih
    let part := fun x => decide (row x = i) && pattern i x
    have gate : gateFrom T part := ⟨_,sub (isRow i),_,sub (low i),Bool.and,rfl⟩
    let out := fun x => lowMask row (insert i A) x && y x
    have last : gateFrom (insert part T) out := by
      refine ⟨_,Set.mem_insert _ _,_,Set.mem_insert_of_mem _ prev,Bool.or,?_⟩
      funext x
      by_cases e : row x = i
      · have eq := right x
        rw [e] at eq
        simp [out,lowMask,e,eq,hi,part]
      simp [out,lowMask,e,part]
    rw [card_insert_of_notMem hi,mul_add,mul_one]
    exact ⟨insert out (insert part T),⟨_,⟨_,hT,_,gate,rfl⟩,_,last,rfl⟩,
      sub.trans ((Set.subset_insert ..).trans (Set.subset_insert ..)),Set.mem_insert _ _⟩

theorem elementary_lookup {r t : ℕ} (row : X → Tape r) (col : X → Tape t)
    (table : Tape r → Tape t → Bool) (S : Set (Wire X))
    (const : ∀ b, (fun _ => b) ∈ S)
    (hi : ∀ i, (fun x => row x i) ∈ S) (lo : ∀ i, (fun x => col x i) ∈ S) :
    ∃ n T, build S n T ∧ (fun x => table (row x) (col x)) ∈ T ∧
      n ≤ 2*(2^r+2^t)+(r+t)+(2^(2^t)-2^t-1)+2*2^r ∧
      n ≤ lookupPrice (2^(r+t)) (2^t) (r+t) := by
  obtain ⟨a,A,ac,ba,sA,hA⟩ := minterms row S (const true) hi
  obtain ⟨b,B,bc,bb,sB,hB⟩ := minterms col A (sA (const true)) (fun i => sA (lo i))
  obtain ⟨V,bv,sv,hV⟩ := mask_bank col B (sB (sA (const false))) hB
  let pat (i) := lowMask col (univ.filter fun j => table i j = true)
  obtain ⟨U,bu,_,hU⟩ := row_select V row (fun x => table (row x) (col x))
    (sv (sB (sA (const false)))) (fun i => sv (sB (hA i))) pat (fun i => hV _)
    (by simp [pat,lowMask]) univ
  refine ⟨_,U,append_build (append_build (append_build ba bb) bv) bu,?_,?_⟩
  · simpa [lowMask] using hU
  rw [subset_ors,card_univ,tape_count,tape_count]
  unfold lookupPrice
  rw [pow_add,Nat.mul_div_cancel _ (by positivity)]
  have := Nat.mul_le_mul_right (2^(2^t)) (show 1 ≤ 2^t from Nat.one_le_pow _ _ (by decide))
  omega

theorem exponential_margin {r : ℕ} (h : 8 ≤ r) : 32*r ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem payload_scale (s : ℕ) (large : 32 ≤ Nat.log 2 s) :
    ∃ r t : ℕ, s*Nat.log 2 s ≤ 128*2^(r+t) ∧
      lookupPrice (2^(r+t)) (2^t) (r+t) ≤ s := by
  let d := Nat.log 2 s
  let t := Nat.log 2 (d/2)
  have hd : 32 ≤ d := large
  have s₀ : s ≠ 0 := by intro e; simp [e] at large
  have hi : s < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lo : 2^d ≤ s := Nat.pow_log_le_self _ s₀
  have low : 2^t ≤ d/2 := Nat.pow_log_le_self 2 (by omega)
  have high : d/2 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi high
  have e : 2^d = 2^(d-4)*16 := by
    conv_lhs => rw [show d = d-4+4 by omega,pow_add]
    rfl
  have lift : 32*2^t*2^(2^t) ≤ 2^d := by
    have h := Nat.mul_le_mul_right (2^(2^t)) (exponential_margin (show 8 ≤ 2^t by omega))
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨d-4,t,?_,?_⟩
  · rw [pow_add]
    have a : s ≤ 32*2^(d-4) := by omega
    have b : d ≤ 4*2^t := by omega
    exact (Nat.mul_le_mul a b).trans_eq (by ring)
  unfold lookupPrice
  rw [pow_add,Nat.mul_div_cancel _ (by positivity)]
  have h := exponential_margin (show 8 ≤ d by omega)
  have := Nat.lt_two_pow_self (n := t)
  rw [mul_assoc] at lift
  omega

def easyTables (r t s : ℕ) :=
  let S : Set (Wire (Tape r × Tape t)) := {f | (∃ b, f = fun _ => b) ∨
    (∃ i, f = fun x => x.1 i) ∨ (∃ j, f = fun x => x.2 j)}
  (univ : Finset (Wire (Tape r × Tape t))).filter (fun y =>
    ∃ n ≤ s, ∃ T, build S n T ∧ y ∈ T)

theorem actual_payload (s : ℕ) (large : 32 ≤ Nat.log 2 s) :
    ∃ r t, s*Nat.log 2 s ≤ 128*2^(r+t) ∧ #(easyTables r t s) = 2^(2^(r+t)) := by
  obtain ⟨r,t,lo,hi⟩ := payload_scale s large
  refine ⟨r,t,lo,?_⟩
  have full : easyTables r t s = univ := by
    apply eq_univ_of_forall
    intro y
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    let S : Set (Wire (Tape r × Tape t)) := {f | (∃ b, f = fun _ => b) ∨
      (∃ i, f = fun x => x.1 i) ∨ (∃ j, f = fun x => x.2 j)}
    obtain ⟨n,T,b,h,_,price⟩ := elementary_lookup Prod.fst Prod.snd (fun i j => y (i,j)) S
      (fun z => .inl ⟨z,rfl⟩) (fun i => .inr (.inl ⟨i,rfl⟩)) (fun j => .inr (.inr ⟨j,rfl⟩))
    exact ⟨n,price.trans hi,T,b,h⟩
  rw [full,card_univ]
  simp [Wire,Tape,pow_add]

end RhoFloor.Track107
