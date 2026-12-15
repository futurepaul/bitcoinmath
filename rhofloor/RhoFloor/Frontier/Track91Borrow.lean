module
public import RhoFloor.Frontier.Track91Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

variable {n : ℕ}

-- Use n+2 blocks. Control wires 0,1 persist, wire 2 is z, wire 3 is the target.
abbrev Lane (n : ℕ) := Fin (n+2)
abbrev Registers (n : ℕ) := Grid (fun _ : Lane n => Fin 4)

def nextLane (i : Lane n) : Lane n := i+1

theorem next_diff (i : Lane n) : nextLane i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  rw [nextLane,Fin.val_add_one] at e
  split at e
  next h => rw [h,Fin.val_last] at e; omega
  omega

def scratch (x : Cube 4) := x 0 * x 1
def middle (x y : Cube 4) (t : Bool) :=
  let a := scratch x
  let z := x 2
  let u := y 0
  let v := y 1
  let b := x 3 + (a+u)*(z+v)
  if t then b + a*v else b

/-- Each record is a Toffoli flag and the three mutable wire values after that gate.
The first two bits of each lane are read only. -/
def borrowTrace (x y : Cube 4) : List (Bool × B × B × B) :=
  let a := scratch x
  let z := x 2
  let u := y 0
  let v := y 1
  let c := a+u
  let d := z+v
  let w := x 3 + c*d
  let a' := c+u
  let z' := d+v
  let w' := w+a'*v
  let d' := z'+v
  let o := w'+u*d'
  let b := d'+v
  [(true,a,z,x 3),(false,c,z,x 3),(false,c,d,x 3),(true,c,d,w),
   (false,a',d,w),(false,a',z',w),(true,a',z',w'),(false,a',d',w'),
   (true,a',d',o),(false,a',b,o),(true,a'+x 0*x 1,b,o)]

theorem borrow_identity (a z u v : B) : (a+u)*(z+v) + a*v + u*(z+v) = a*z := by
  revert a z u v; decide

theorem borrow_clean (x y : Cube 4) :
    (borrowTrace x y).getLast? = some (true,0,x 2,x 3 + scratch x * x 2) ∧
    ((borrowTrace x y).filter Prod.fst).length = 5 ∧
    ((borrowTrace x y).filter (fun p => !p.1)).length = 6 ∧
    ((borrowTrace x y).map (fun p => p.2.2.2)) =
      [x 3,x 3,x 3,middle x y false,middle x y false,middle x y false,middle x y true,
       middle x y true,x 3+scratch x*x 2,x 3+scratch x*x 2,x 3+scratch x*x 2] := by
  have eq : (scratch x+y 0)+y 0 = scratch x := by rw [add_assoc,twice,add_zero]
  have he : x 2+y 1+y 1 = x 2 := by rw [add_assoc,twice,add_zero]
  have hw : x 3 + (scratch x+y 0)*(x 2+y 1) + scratch x*y 1 + y 0*(x 2+y 1) =
      x 3 + scratch x*x 2 := by rw [add_assoc (x 3),add_assoc (x 3),borrow_identity]
  have ha : scratch x + x 0*x 1 = 0 := twice _
  simp only [borrowTrace,eq,he,hw,ha]
  exact ⟨rfl,rfl,rfl,rfl⟩

def mixedMon (p : Lane n × Bool) (x : Registers n) :=
  if p.2 then x p.1 2 * x (nextLane p.1) 0
  else scratch (x p.1) * x (nextLane p.1) 1

def stock (p : Lane n × Bool) (x : Registers n) :=
  middle (x p.1) (x (nextLane p.1)) p.2

def baseWords (n : ℕ) := J (fun _ : Lane n => Fin 4) univ

private theorem local_word (i : Lane n) (a : Cube 4 → B) :
    (fun x : Registers n => a (x i)) ∈ baseWords n :=
  bank_mem (V := fun _ => ⊤) (mem_univ i) (show a ∈ (⊤ : Space (Cube 4)) from mem_top)

private theorem stock_decomp (i : Lane n) :
    stock (i,true) + mixedMon (i,true) ∈ baseWords n ∧
    stock (i,false) + stock (i,true) = mixedMon (i,false) := by
  let f (x : Cube 4) := x 3 + scratch x*x 2
  have e : stock (i,true) + mixedMon (i,true) =
      (fun x : Registers n => f (x i)) + (fun x => scratch (x (nextLane i))) := by
    funext x
    exact (show ∀ a z u v t : B, t+(a+u)*(z+v)+a*v+z*u=t+a*z+u*v by decide)
      (scratch (x i)) (x i 2) (x (nextLane i) 0) (x (nextLane i) 1) (x i 3)
  rw [e]
  refine ⟨add_mem (local_word _ _) (local_word _ _),?_⟩
  funext x
  change middle _ _ false + (middle _ _ false + _) = _
  rw [← add_assoc,twice,zero_add]
  rfl

private def leftProbe (b : Bool) : Cube 4 := if b then ![0,0,1,0] else ![1,1,0,0]
private def rightProbe (b : Bool) : Cube 4 := if b then ![1,0,0,0] else ![0,1,0,0]
private def probePair (p : Lane n × Bool) : Registers n :=
  Function.update (injectAt _ (nextLane p.1) (rightProbe p.2)) p.1 (leftProbe p.2)

private theorem probe_delta (p q : Lane n × Bool) :
    mixedMon q (probePair p) = if q=p then 1 else 0 := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  have h := next_diff i
  by_cases e : j=i
  · subst j
    cases b <;> cases c <;>
      simp [mixedMon,probePair,injectAt,h,leftProbe,rightProbe,scratch]
  by_cases d : j=nextLane i
  · cases b <;> cases c <;>
      simp [mixedMon,probePair,injectAt,d,h,leftProbe,rightProbe,scratch]
  cases c <;> simp [mixedMon,probePair,injectAt,e,d,scratch]

private theorem mono_local_zero (p : Lane n × Bool) (i : Lane n) (w : Cube 4) :
    mixedMon p (injectAt _ i w) = 0 := by
  rcases p with ⟨j,b⟩
  by_cases h : j=i
  · subst j; cases b <;> simp [mixedMon,injectAt,next_diff]
  cases b <;> simp [mixedMon,injectAt,h,scratch]

theorem independent_borrow (n : ℕ) :
    LinearIndependent B (fun p : Lane n × Bool => (baseWords n).mkQ (mixedMon p)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg p
  let f := ∑ q, g q • mixedMon q
  have hf : f ∈ baseWords n := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (baseWords n).mkQ f = 0
    unfold f
    rw [map_sum]
    simpa only [map_smul] using hg
  have he (x : Registers n) : f x = ∑ q, g q * mixedMon q x := by
    unfold f
    rw [Finset.sum_apply x univ (fun q => g q • mixedMon q : Lane n × Bool → Registers n → B)]
    rfl
  have hz (i : Lane n) (w : Cube 4) : f (injectAt _ i w) = 0 := by
    rw [he]; simp [mono_local_zero]
  have hh := rectangle hf p.1 (injectAt _ (nextLane p.1) (rightProbe p.2)) (leftProbe p.2)
  have hc : clearAt _ p.1 (injectAt (fun _ : Lane n => Fin 4) (nextLane p.1) (rightProbe p.2)) =
      injectAt _ (nextLane p.1) (rightProbe p.2) := by
    unfold clearAt injectAt
    rw [Function.update_comm (next_diff p.1),show Function.update (0 : Registers n) p.1 0 = 0 from
      Function.update_eq_self _ _]
  have h0 : f 0 = 0 := by rw [he]; simp [mixedMon,scratch]
  rw [hc,hz,hz,h0,add_zero,zero_add] at hh
  change f (probePair p) = 0 at hh
  rw [he] at hh
  simpa [probe_delta] using hh

theorem borrowing_history (n : ℕ) (W : Space (Registers n)) (hw : W ≤ baseWords n) :
    mu univ (W ⊔ lin (stock (n := n))) = 2*(n+2) := by
  let Q := (baseWords n).mkQ
  have h (i : Lane n) : Q (stock (i,true)) = Q (mixedMon (i,true)) := by
    have he : Q (stock (i,true) + mixedMon (i,true)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (stock_decomp i).1
    rw [map_add] at he
    have hh : Q (mixedMon (i,true)) + Q (mixedMon (i,true)) = 0 := by
      rw [← map_add,double,map_zero]
    exact add_right_cancel (he.trans hh.symm)
  have hl : span B (Set.range (fun p : Lane n × Bool => Q (mixedMon p))) ≤
      (W ⊔ lin stock).map Q := by
    apply span_le.mpr
    rintro _ ⟨⟨i,b⟩,rfl⟩
    change Q (mixedMon (i,b)) ∈ (W ⊔ lin stock).map Q
    cases b
    · rw [← (stock_decomp i).2]
      exact mem_map_of_mem (mem_sup_right (add_mem (lin_mem _ _) (lin_mem _ _)))
    rw [← h i]
    exact mem_map_of_mem (mem_sup_right (lin_mem _ _))
  have hr : dim (W ⊔ lin stock) ≤ dim W + 2*(n+2) := by
    have hh := finrank_sup_add_finrank_inf_eq W (lin (stock (n := n)))
    have he := lin_dim (stock (n := n))
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm] at he
    unfold dim at *; omega
  have he := (historical_rank univ (W ⊔ lin stock)).1
  have hs : dim W ≤ dim ((W ⊔ lin stock) ⊓ baseWords n) := finrank_mono (le_inf le_sup_left hw)
  have hg := finrank_mono hl
  rw [finrank_span_eq_card (independent_borrow n),Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,mul_comm] at hg
  change 2*(n+2) ≤ mu univ (W ⊔ lin stock) at hg
  unfold baseWords at hs
  omega

theorem borrowing_peak (n : ℕ) (W : Space (Registers n)) (hw : W ≤ baseWords n)
    (i : Lane n) :
    (∀ p, mu univ (plus W (stock p)) ≤ 1) ∧ mu univ (plus W (stock (i,true))) = 1 ∧
    mu univ (W ⊔ lin stock) = 2*(n+2) ∧ 1 < mu univ (W ⊔ lin stock) ∧
    (∀ x : Registers n,
      (∑ j, ((borrowTrace (x j) (x (nextLane j))).filter Prod.fst).length) = 5*(n+2) ∧
      (∑ j, ((borrowTrace (x j) (x (nextLane j))).filter (fun p => !p.1)).length) = 6*(n+2)) := by
  have hh (p) : mu univ (plus W (stock p)) ≤ 1 := by
    have he := (historical_rank univ (plus W (stock p))).1
    have hl : dim W ≤ dim (plus W (stock p) ⊓ J _ univ) := finrank_mono (le_inf le_sup_left hw)
    have := dim_plus W (stock p)
    omega
  have hn : mu univ (plus W (stock (i,true))) ≠ 0 := by
    intro he
    have ht := unmixed_iff.mp he (new_mem _ _)
    have hv := add_mem ht (stock_decomp i).1
    rw [← add_assoc,double,zero_add] at hv
    exact (independent_borrow n).ne_zero (i,true) ((Submodule.Quotient.mk_eq_zero _).mpr hv)
  rw [borrowing_history n W hw]
  refine ⟨hh,by have := hh (i,true); omega,rfl,by omega,?_⟩
  intro x
  simp only [(borrow_clean _ _).2.1,(borrow_clean _ _).2.2.1,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ⟨mul_comm ..,mul_comm ..⟩

end RhoFloor.Track91
