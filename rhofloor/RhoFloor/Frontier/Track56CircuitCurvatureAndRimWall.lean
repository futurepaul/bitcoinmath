module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
namespace RhoFloor.Track56
open Matrix Finset Module
noncomputable section

abbrev FTwo := ZMod 2
abbrev BinaryMatrix (N : ℕ) := Matrix (Fin N) (Fin N) FTwo
variable {N : ℕ} {i j k : Fin N}

def cnot (i j : Fin N) : BinaryMatrix N := 1 + Matrix.single i j 1

private theorem twice (x : FTwo) : x+x = 0 := by revert x; decide
private theorem twiceL (x y : FTwo) : x+y+y = x := by rw [add_assoc,twice,add_zero]

theorem cnot_row (i j a b : Fin N) (M : BinaryMatrix N) :
    (cnot i j * M) a b = M a b + if a = i then M j b else 0 := by
  rw [cnot,add_mul,one_mul,Matrix.add_apply]
  by_cases h : a = i
  · subst a; simp
  · simp [h,Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

theorem cnot_self (h : i ≠ j) : cnot i j * cnot i j = 1 := by
  have t (M : BinaryMatrix N) : cnot i j * (cnot i j * M) = M := by
    ext a b
    by_cases e : a = i <;> simp [cnot_row,e,h.symm,twiceL]
  simpa using t 1

theorem cnot_steinberg_heisenberg_commutator (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cnot i j * cnot i j = 1 ∧ cnot j k * cnot j k = 1 ∧
    cnot i j * cnot j k * cnot i j * cnot j k = cnot i k ∧ cnot i k ≠ 1 := by
  refine ⟨cnot_self hij,cnot_self hjk,?_,?_⟩
  · have t (M : BinaryMatrix N) :
        cnot i j * (cnot j k * (cnot i j * (cnot j k * M))) = cnot i k * M := by
      ext a b
      by_cases e : a = i
      · subst a
        simp [cnot_row,hij,hij.symm,hik.symm,hjk.symm,twiceL]
        rw [← add_assoc,add_right_comm,twiceL]
      · by_cases f : a = j
        · subst a; simp [cnot_row,hij.symm,hik.symm,hjk.symm,twiceL]
        · simp [cnot_row,e,f]
    simpa [Matrix.mul_assoc] using t 1
  · intro e
    have t := congrArg (fun M : BinaryMatrix N => M i k) e
    simp [cnot,hik] at t

abbrev Bits (N : ℕ) := Fin N → FTwo
def toffoli (i j k : Fin N) (x : Bits N) : Bits N :=
  fun a => x a + if a = i then x j * x k else 0

def cccx (i j k l : Fin N) (x : Bits N) : Bits N :=
  fun a => x a + if a = i then x j * x k * x l else 0

theorem toffoli_self (h : i ≠ j) (e : i ≠ k) (x : Bits N) :
    toffoli i j k (toffoli i j k x) = x := by
  funext a
  simp [toffoli,h.symm,e.symm,twiceL]

theorem toffoli_commutator_eq_cccx (h : 5 ≤ N) :
    let e := Fin.castLEEmb h
    let A := toffoli (e 0) (e 1) (e 2)
    let B := toffoli (e 1) (e 3) (e 4)
    let C := cccx (e 0) (e 2) (e 3) (e 4)
    (∀ x, A (B (A (B x))) = C x) ∧ C ≠ id := by
  intro e A B C
  constructor
  · intro x
    funext r
    by_cases a : r = e 0
    · subst r
      simp [A,B,C,toffoli,cccx,twiceL]
      rw [add_mul,add_comm (x (e 1) * x (e 2)),← add_assoc,twiceL]
      ring
    · simp [A,B,C,toffoli,cccx,a,twiceL]
  · intro eq
    have t := congrFun (congrFun eq (fun _ => 1)) (e 0)
    simp [C,cccx,twice] at t

/-- Keep the rows in S and columns outside S, padding other entries by zero. -/
def offBlock (S : Fin N → Prop) [DecidablePred S] (M : BinaryMatrix N) : BinaryMatrix N :=
  Matrix.of fun a b => if S a ∧ ¬ S b then M a b else 0

private theorem rowMember (M : BinaryMatrix N) (i : Fin N) :
    M.row i ∈ Submodule.span FTwo (Set.range M.row) :=
  Submodule.subset_span (Set.mem_range_self i)

private theorem oneNewRow (A B : BinaryMatrix N) (i : Fin N)
    (h : ∀ a, a ≠ i → B.row a = A.row a) : B.rank ≤ A.rank + 1 := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  let U := Submodule.span FTwo (Set.range A.row)
  let V := Submodule.span FTwo ({B.row i} : Set (Fin N → FTwo))
  have e : Submodule.span FTwo (Set.range B.row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases t : a = i
    · subst a
      exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span (Set.mem_singleton _))
    · rw [h a t]; exact (le_sup_left : U ≤ U ⊔ V) (rowMember A a)
  have v : finrank FTwo V ≤ 1 := (finrank_span_le_card _).trans (by simp)
  exact (Submodule.finrank_mono e).trans
    ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add_left v _))

private theorem blockStep (S : Fin N → Prop) [DecidablePred S] (M : BinaryMatrix N)
    (i j : Fin N) :
    (offBlock S (cnot i j * M)).rank ≤ (offBlock S M).rank +
      if S i ∧ ¬S j then 1 else 0 := by
  have same (a : Fin N) (h : a ≠ i) :
      (offBlock S (cnot i j * M)).row a = (offBlock S M).row a := by
    funext b; simp [Matrix.row,offBlock,cnot_row,h]
  split
  · exact oneNewRow _ _ i same
  next e =>
    rw [add_zero,rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases t : a = i
    · subst a
      by_cases z : S i
      · have v : S j := by by_contra u; exact e ⟨z,u⟩
        have r : (offBlock S (cnot i j * M)).row i =
            (offBlock S M).row i + (offBlock S M).row j := by
          funext b; by_cases u : S b <;> simp [Matrix.row,offBlock,cnot_row,z,v,u]
        rw [r]; exact Submodule.add_mem _ (rowMember _ _) (rowMember _ _)
      · have r : (offBlock S (cnot i j * M)).row i = 0 := by
          funext b; simp [Matrix.row,offBlock,z]
        rw [r]; exact Submodule.zero_mem _
    · rw [same a t]; exact rowMember _ _


def cut (M : BinaryMatrix N) (r : ℕ) :=
  (offBlock (fun i => i.val < r) M).rank + (offBlock (fun i => r ≤ i.val) M).rank

def cutRank (M : BinaryMatrix N) := ∑ r ∈ range (N+1), cut M r

def adjacent (i j : Fin N) := i.val+1 = j.val ∨ j.val+1 = i.val

private theorem cutStep (M : BinaryMatrix N) (a : adjacent i j) (r : ℕ) :
    cut (cnot i j * M) r ≤ cut M r + if r = max i.val j.val then 1 else 0 := by
  have e := blockStep (fun k => k.val < r) M i j
  have f := blockStep (fun k => r ≤ k.val) M i j
  unfold cut
  unfold adjacent at a
  split_ifs at * <;> omega

private theorem rankStep (M : BinaryMatrix N) (a : adjacent i j) :
    cutRank (cnot i j * M) ≤ cutRank M + 1 := by
  have e := Finset.sum_le_sum (s := range (N+1)) (fun r _ => cutStep M a r)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))] at e
  exact e

theorem cnot1D_cutRank_potential_step_le_one (M : BinaryMatrix N) (a : adjacent i j) :
    cutRank (cnot i j * M) ≤ cutRank M + 1 ∧ cutRank M ≤ cutRank (cnot i j * M) + 1 := by
  have h : i ≠ j := by unfold adjacent at a; omega
  exact ⟨rankStep M a,by simpa [← Matrix.mul_assoc,cnot_self h] using rankStep (cnot i j * M) a⟩

private theorem offId (S : Fin N → Prop) [DecidablePred S] :
    offBlock S 1 = 0 := by
  ext a b
  by_cases t : a = b
  · subst b; simp [offBlock]
  · simp [offBlock,Matrix.one_apply,t]

theorem cutRank_id (N : ℕ) : cutRank (1 : BinaryMatrix N) = 0 := by
  simp [cutRank,cut,offId]

abbrev Gate1D (N : ℕ) := {p : Fin N × Fin N // adjacent p.1 p.2}
abbrev Circuit1D (N : ℕ) := List (Gate1D N)
def cnot1DSize (C : Circuit1D N) := C.length
def run1D (C : Circuit1D N) := (C.map (fun p => cnot p.val.1 p.val.2)).prod

theorem cutRank_bound (C : Circuit1D N) : cutRank (run1D C) ≤ cnot1DSize C := by
  induction C with
  | nil => simp [run1D,cutRank_id,cnot1DSize]
  | cons p l ih =>
    exact (rankStep (run1D l) p.property).trans (Nat.succ_le_succ ih)

def antiTriangular (N : ℕ) : BinaryMatrix N :=
  Matrix.of fun i j => if N-1 ≤ i.val+j.val then 1 else 0

private theorem stairDet {m : ℕ} (M : BinaryMatrix m)
    (e : ∀ i j, M i j = if j.val ≤ i.val then 1 else 0) : M.det = 1 := by
  have h : M.IsLowerTriangular := by
    intro i j t
    change i < j at t
    rw [e,ite_eq_right (by omega)]
  rw [det_of_isLowerTriangular _ h]
  simp [e]

theorem antiTriangular_det (N : ℕ) : (antiTriangular N).det = 1 := by
  have h := stairDet ((antiTriangular N).submatrix id Fin.revPerm) (by
    intro i j
    simp only [submatrix_apply,id_eq,Fin.revPerm_apply,antiTriangular,Matrix.of_apply,Fin.val_rev]
    split_ifs <;> first | rfl | omega)
  rw [det_permute'] at h
  exact (by decide : ∀ x y : FTwo, x*y = 1 → y = 1) _ _ h

private theorem upperBlock (r : ℕ) (hr : r ≤ N) :
    (offBlock (fun i => i.val < r) (antiTriangular N)).rank = min r (N-r) := by
  let B := offBlock (fun i => i.val < r) (antiTriangular N)
  let m := min r (N-r)
  let a : Fin m → Fin N := fun i => ⟨i.val,by unfold m at i; omega⟩
  have h := stairDet (B.submatrix a (fun i => (a i).rev)) (by
    intro i j
    simp only [submatrix_apply,B,a,offBlock,antiTriangular,Matrix.of_apply,Fin.val_rev]
    unfold m at i j
    split_ifs <;> first | rfl | omega)
  apply le_antisymm
  · let L := univ.filter (fun i : Fin N => i.val < r)
    have c : L.card = r := by simpa [L,Fin.card_filter_val_lt] using hr
    have e := B.rank_le_card_of_support_subset L (by
      rw [Function.support_subset_iff']
      intro i hi
      simp [L] at hi
      funext j; simp [B,Matrix.row,offBlock,hi.not_gt])
    have f := B.transpose.rank_le_card_of_support_subset Lᶜ (by
      rw [Function.support_subset_iff']
      intro i hi
      simp [L] at hi
      funext j; simp [B,Matrix.row,offBlock,hi])
    rw [rank_transpose,Finset.card_compl,Fintype.card_fin,c] at f
    rw [c] at e
    exact le_min e f
  · have k := B.rank_submatrix_le a (fun i => (a i).rev)
    rw [rank_of_det_ne_zero (h.trans_ne one_ne_zero),Fintype.card_fin] at k
    exact k

theorem antiTriangular_cut (N r : ℕ) (hr : r ≤ N) :
    cut (antiTriangular N) r = 2*min r (N-r) := by
  have h : offBlock (fun i => r ≤ i.val) (antiTriangular N) =
      (offBlock (fun i => i.val < r) (antiTriangular N)).transpose := by
    ext i j
    simp [offBlock,antiTriangular,and_comm,Nat.add_comm]
  rw [cut,h,rank_transpose,upperBlock r hr,two_mul]

private theorem tentSum (N : ℕ) : (∑ r ∈ range (N+1), min r (N-r)) = N^2/4 := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more n ih _ =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    have h : (∑ i ∈ range (n+1), min (i+1) (n+2-(i+1))) =
        ∑ i ∈ range (n+1), (min i (n-i)+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      omega
    rw [h,Finset.sum_add_distrib,ih]
    simp
    rw [show (n+2)^2 = n^2+4*n+4 by ring]
    omega

theorem antiTriangular_cutRank (N : ℕ) :
    cutRank (antiTriangular N) = 2*(N^2/4) := by
  rw [cutRank,← tentSum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r hr => antiTriangular_cut N r (Nat.le_of_lt_succ (mem_range.mp hr)))

theorem antiTriangular_cnot1D_lb_ge_half_sq (C : Circuit1D N)
    (h : run1D C = antiTriangular N) : 2*(N^2/4) ≤ cnot1DSize C := by
  simpa [h,antiTriangular_cutRank] using cutRank_bound C


/- The Möbius–Kantor graph, with the ring bit first. -/
abbrev MK := Bool × Fin 8
def mkNbr (x : MK) : List MK :=
  let k : Fin 8 := if x.1 then 3 else 1
  [(x.1,x.2+k),(x.1,x.2-k),(!x.1,x.2)]
def mkColor (x : MK) := xor x.1 (decide (x.2.val % 2 = 0))

private theorem mkBipartite : ∀ x y : MK, y ∈ mkNbr x →
    x ∈ mkNbr y ∧ mkColor y = !(mkColor x) := by decide

private theorem mkAtMostOne : ∀ x z : MK, x ≠ z →
    ((mkNbr x).filter (fun y => decide (z ∈ mkNbr y))).length ≤ 1 := by
  rintro ⟨b,i⟩
  cases b <;> fin_cases i <;> decide

def mkCycle (x : MK) (l : List MK) :=
  (x::l).Nodup ∧ (x::l ++ [x]).IsChain (fun a b => b ∈ mkNbr a)

private theorem mkStep {x y : MK} {l : List MK} (h : mkCycle x (y::l)) :
    (x::y::l).Nodup ∧ y ∈ mkNbr x ∧
    ((y::l) ++ [x]).IsChain (fun a b => b ∈ mkNbr a) := by
  exact ⟨h.1,List.isChain_cons_cons.mp h.2⟩

private theorem mkOdd {x : MK} {l : List MK} (h : mkCycle x l) : l.length % 2 = 1 := by
  have path (w : List MK) (u v : MK)
      (hw : ((u::w) ++ [v]).IsChain (fun a b => b ∈ mkNbr a)) :
      mkColor v = if w.length % 2 = 0 then !(mkColor u) else mkColor u := by
    induction w generalizing u with
    | nil => exact (mkBipartite _ _ (List.isChain_cons_cons.mp hw).1).2
    | cons a l ih =>
      obtain ⟨e,k⟩ := List.isChain_cons_cons.mp hw
      rw [ih a k,(mkBipartite _ _ e).2,List.length_cons]
      split_ifs <;> simp
      all_goals omega
  have a := path l x x h.2
  split at a
  · cases e : mkColor x <;> simp [e] at a
  · omega

private theorem mkNoFour (x a y b : MK) : ¬mkCycle x [a,y,b] := by
  intro h
  obtain ⟨d,e,t⟩ := mkStep h
  simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,
    and_true] at t
  obtain ⟨u,v,w⟩ := t
  simp at d
  let l := (mkNbr x).filter (fun i => decide (y ∈ mkNbr i))
  have ha : a ∈ l := List.mem_filter.mpr ⟨e,decide_eq_true u⟩
  have hb : b ∈ l := List.mem_filter.mpr
    ⟨(mkBipartite _ _ w).1,decide_eq_true (mkBipartite _ _ v).1⟩
  have len : l.length ≤ 1 := mkAtMostOne _ _ (by tauto)
  have : a = b := by
    revert ha hb len
    generalize l = L
    rcases L with _|⟨z,_|⟨q,L⟩⟩ <;> simp; grind
  tauto

theorem mobiusKantor16_girth_eq_six :
    Fintype.card MK = 16 ∧
    (∀ x, (mkNbr x).Nodup ∧ (mkNbr x).length = 3) ∧
    (∀ x y, y ∈ mkNbr x → x ∈ mkNbr y ∧ x ≠ y) ∧
    (∀ x l, mkCycle x l → 3 ≤ l.length+1 → 6 ≤ l.length+1) ∧
    mkCycle (false,0) [(false,1),(false,2),(false,3),(true,3),(true,0)] := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x y h
    refine ⟨(mkBipartite _ _ h).1,?_⟩
    rintro rfl
    have t := (mkBipartite _ _ h).2
    cases e : mkColor x <;> simp [e] at t
  · intro x l h hlo
    have z := mkOdd h
    by_contra! hhi
    have a : l.length = 3 := by omega
    rcases List.length_eq_three.mp a with ⟨u,v,w,rfl⟩
    exact mkNoFour x u v w h
  · unfold mkCycle
    decide


/- Product squares. Test a chain on arbitrary weights of horizontal and vertical
edges. Adding both orders of an edge imposes symmetry and removes loops. -/
abbrev K := Fin 4
abbrev KEdge := {p : K × K // p.1 < p.2}
abbrev KTriple (A : Type) := A × A × A
abbrev KFee := K → K → K → FTwo
abbrev KChain := KFee → KFee → FTwo
def side (f : KFee) (a b t : K) := f a b t + f b a t
def partK (f : KFee) (x y : KTriple K) :=
  side f x.1 x.2.1 y.1 + side f x.2.1 x.2.2 y.2.1 + side f x.2.2 x.1 y.2.2
def rotK {A : Type} (x : KTriple A) : KTriple A := (x.2.1,x.2.2,x.1)
def kTriangle (x y : KTriple K) : KChain :=
  fun f g => partK f x y + partK g y (rotK x)
def rect (e f : KEdge) : KChain :=
  fun a b => (side a e.val.1 e.val.2 f.val.1 + side a e.val.1 e.val.2 f.val.2) +
    (side b f.val.1 f.val.2 e.val.1 + side b f.val.1 f.val.2 e.val.2)

inductive KBoundary : KChain → Prop
  | empty : KBoundary 0
  | face (e f : KEdge) : KBoundary (rect e f)
  | sum {x y} : KBoundary x → KBoundary y → KBoundary (x+y)

def endpoint (e : KEdge) (b : Bool) := if b then e.val.2 else e.val.1
def encodeK (e : KEdge) (x : KTriple Bool) : KTriple K :=
  (endpoint e x.1,endpoint e x.2.1,endpoint e x.2.2)

private theorem encodeInj (e : KEdge) : Function.Injective (encodeK e) := by
  have h : Function.Injective (endpoint e) := by
    intro a b; cases a <;> cases b <;> simp [endpoint,e.property.ne,e.property.ne']
  rintro ⟨a,b,c⟩ ⟨d,f,g⟩
  simp [encodeK,h.eq_iff]

def localPart (x y : KTriple Bool) (a b : FTwo) :=
  (if x.1 = x.2.1 then 0 else if y.1 then b else a) +
  (if x.2.1 = x.2.2 then 0 else if y.2.1 then b else a) +
  (if x.2.2 = x.1 then 0 else if y.2.2 then b else a)

def uses (t : KTriple Bool × KTriple Bool) := localPart t.1 t.2 1 0 = 1
instance (t : KTriple Bool × KTriple Bool) : Decidable (uses t) :=
  inferInstanceAs (Decidable (localPart t.1 t.2 1 0 = 1))

private theorem localParity : ∀ (x y : KTriple Bool) (a b : FTwo),
    localPart x y a b = (if uses (x,y) then a+b else 0) ∧
    localPart y (rotK x) a b = if uses (x,y) then a+b else 0 := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem sideEncode (e f : KEdge) (g : KFee) (x y z : Bool) :
    side g (endpoint e x) (endpoint e y) (endpoint f z) =
    if x = y then 0 else if z then side g e.val.1 e.val.2 f.val.2
      else side g e.val.1 e.val.2 f.val.1 := by
  cases x <;> cases y <;> cases z <;> simp [endpoint,side,twice,add_comm]

private theorem partEncode (e f : KEdge) (g : KFee) (x y : KTriple Bool) :
    partK g (encodeK e x) (encodeK f y) =
      localPart x y (side g e.val.1 e.val.2 f.val.1) (side g e.val.1 e.val.2 f.val.2) := by
  simp only [partK,encodeK,sideEncode,localPart]

theorem encoded_triangle (e f : KEdge) (x y : KTriple Bool) :
    kTriangle (encodeK e x) (encodeK f y) = if uses (x,y) then rect e f else 0 := by
  funext a b
  rw [kTriangle,show rotK (encodeK e x) = encodeK e (rotK x) from rfl,
    partEncode,partEncode,(localParity x y ..).1,(localParity x y ..).2]
  split <;> simp [rect]

def probeK (a b : K) : KFee := fun i j _ => if i = a ∧ j = b then 1 else 0

private theorem projectionZero (z : KChain) (h : KBoundary z) (a b : K) :
    z (probeK a b) 0 = 0 ∧ z 0 (probeK a b) = 0 := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | face e f => simp [probeK,rect,side,twice]
  | sum _ _ ih jh => simp [ih,jh]

def repeatsK (x : KTriple K) := x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1

private theorem repeatsOfZero (x y : KTriple K)
    (h : partK (probeK x.1 x.2.1) x y = 0) : repeatsK x := by
  rcases x with ⟨a,b,c⟩
  by_contra k
  simp [repeatsK] at k
  simp [partK,side,probeK,k.1,Ne.symm k.2.1,k.2.2] at h

private theorem encodeRepeats (x : KTriple K) (h : repeatsK x) :
    ∃ e t, x = encodeK e t := by
  have pair (a b : K) : ∃ (e : KEdge) (i j : Bool), a = endpoint e i ∧ b = endpoint e j := by
    revert a b; decide
  rcases x with ⟨a,b,c⟩
  rcases h with h|h|h
  · change a = b at h; subst b
    obtain ⟨e,i,j,hi,hj⟩ := pair a c
    exact ⟨e,(i,i,j),by rw [hi,hj]; rfl⟩
  · change b = c at h; subst c
    obtain ⟨e,i,j,hi,hj⟩ := pair a b
    exact ⟨e,(i,j,j),by rw [hi,hj]; rfl⟩
  · change c = a at h; subst c
    obtain ⟨e,i,j,hi,hj⟩ := pair a b
    exact ⟨e,(i,j,i),by rw [hi,hj]; rfl⟩

private theorem kDecompose (x y : KTriple K) (h : KBoundary (kTriangle x y)) :
    ∃ e f u v, x = encodeK e u ∧ y = encodeK f v := by
  have a := (projectionZero _ h x.1 x.2.1).1
  have b := (projectionZero _ h y.1 y.2.1).2
  have z (p q : KTriple K) : partK 0 p q = 0 := by simp [partK,side]
  rw [kTriangle,z,add_zero] at a
  rw [kTriangle,z,zero_add] at b
  obtain ⟨e,u,t⟩ := encodeRepeats x (repeatsOfZero _ _ a)
  obtain ⟨f,v,r⟩ := encodeRepeats y (repeatsOfZero _ _ b)
  exact ⟨e,f,u,v,t,r⟩

theorem k4_fillable_single (x y : KTriple K) (h : KBoundary (kTriangle x y))
    (e : kTriangle x y ≠ 0) : ∃ a b, kTriangle x y = rect a b := by
  obtain ⟨a,b,u,v,rfl,rfl⟩ := kDecompose x y h
  rw [encoded_triangle] at e ⊢
  split at e
  · exact ⟨a,b,by simp_all⟩
  · contradiction


def corner (a b : KEdge) : KFee :=
  fun x y t => if (x,y) = a.val ∧ t = b.val.1 then 1 else 0

private theorem sideCorner (a b c : KEdge) (t : K) :
    side (corner a b) c.val.1 c.val.2 t = if c = a ∧ t = b.val.1 then 1 else 0 := by
  have h : (c.val.2,c.val.1) ≠ a.val := by
    intro e
    have z := a.property
    rw [← e] at z
    exact c.property.asymm z
  rw [side,corner,corner,show (c.val.1,c.val.2) = c.val from rfl]
  simp only [h,false_and,ite_false,add_zero,Subtype.val_inj]

private theorem corners (a b : KEdge) :
    rect a b (corner a b) 0 = 1 ∧ rect a b 0 (corner b a) = 1 := by
  have h (e : KEdge) (k : K) : side 0 e.val.1 e.val.2 k = 0 := by simp [side]
  simp [rect,sideCorner,h,a.property.ne',b.property.ne']

private theorem rectNe (a b : KEdge) : rect a b ≠ 0 := by
  intro t
  have h := (corners a b).1
  rw [t] at h
  exact zero_ne_one h

private theorem rectInj {a b c d : KEdge} (e : rect c d = rect a b) : c = a ∧ d = b := by
  obtain ⟨h,k⟩ := corners a b
  rw [← e] at h k
  have z (i j t : K) : side 0 i j t = 0 := by simp [side]
  constructor
  · by_contra w; simp [rect,sideCorner,w,z] at h
  · by_contra w; simp [rect,sideCorner,w,z] at k

def KUsers (e f : KEdge) :=
  {t : KTriple K × KTriple K // kTriangle t.1 t.2 = rect e f}

private def kUsersEquiv (e f : KEdge) : {t // uses t} ≃ KUsers e f := by
  let pack : {t // uses t} → KUsers e f := fun t =>
    ⟨(encodeK e t.val.1,encodeK f t.val.2),by rw [encoded_triangle,ite_eq_left t.property]⟩
  apply Equiv.ofBijective pack
  constructor
  · intro t u h
    have z := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (encodeInj e (congrArg Prod.fst z))
      (encodeInj f (congrArg Prod.snd z)))
  · rintro ⟨⟨x,y⟩,h⟩
    change kTriangle x y = rect e f at h
    obtain ⟨a,b,u,v,rfl,rfl⟩ := kDecompose x y (by rw [h]; exact .face e f)
    rw [encoded_triangle] at h
    split at h
    next k =>
      obtain ⟨rfl,rfl⟩ := rectInj h
      exact ⟨⟨(u,v),k⟩,rfl⟩
    next => exact (rectNe _ _ h.symm).elim

def squareUsage (e f : KEdge) := Nat.card (KUsers e f)

theorem k4xk4_b1_congestion_eq_three_over_32 :
    Fintype.card (KEdge × KEdge) = 36 ∧
    ∀ e f, squareUsage e f = 24 ∧ (squareUsage e f : ℚ)/16^2 = 3/32 := by
  refine ⟨by decide,?_⟩
  intro e f
  have t : squareUsage e f = 24 := by
    rw [squareUsage,← Nat.card_congr (kUsersEquiv e f),Nat.card_eq_fintype_card]
    decide
  exact ⟨t,by rw [t]; norm_num⟩

end
end RhoFloor.Track56
