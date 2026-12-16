module
public import RhoFloor.Frontier.Track118Support
public import RhoFloor.Frontier.Track118Static
public import RhoFloor.Frontier.Track112Marks

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

variable {d : ℕ}

def changes (f : Signal d) :=
  univ.filter fun i : Fin d => f (fun _ => false) ≠ f (fun j => decide (i = j))

theorem cone_pins (base p : Bank (Row d)) (n : ℕ) (built : Built base n p)
    (raw : ∀ x ∈ base, #(changes x) ≤ 1) (need : Finset (Signal d))
    (inside : ∀ x ∈ need, x ∈ p) : #(need.biUnion changes) ≤ #need+n := by
  induction built generalizing need with
  | start =>
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := need) fun x hx => raw x (inside x hx)
  | @gate n p x y prev hx hy c ih =>
    let z := applyCode c x y
    by_cases h : z ∈ need
    · let earlier := insert x (insert y (need.erase z))
      have old (v) (hv : v ∈ need.erase z) : v ∈ p := by
        have a := mem_erase.mp hv
        exact (List.mem_append.mp (inside v a.2)).resolve_right fun e => a.1 (List.mem_singleton.mp e)
      have sub (v) (hv : v ∈ earlier) : v ∈ p := by
        rcases mem_insert.mp hv with rfl|hv
        · exact hx
        rcases mem_insert.mp hv with rfl|hv
        · exact hy
        exact old v hv
      have cover : need.biUnion changes ⊆ earlier.biUnion changes := by
        intro i hi
        obtain ⟨v,hv,hc⟩ := mem_biUnion.mp hi
        by_cases eq : v = z
        · subst v
          have one : i ∈ changes x ∨ i ∈ changes y := by
            simp [changes,z,applyCode] at hc ⊢
            grind
          rcases one with a|a
          · exact mem_biUnion.mpr ⟨x,by simp [earlier],a⟩
          exact mem_biUnion.mpr ⟨y,by simp [earlier],a⟩
        exact mem_biUnion.mpr ⟨v,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq,hv⟩)),hc⟩
      have cost : #earlier ≤ #need+1 := by
        have := card_insert_le x (insert y (need.erase z))
        have := card_insert_le y (need.erase z)
        have := card_erase_of_mem h
        have := card_pos.mpr (show need.Nonempty from ⟨z,h⟩)
        unfold earlier
        omega
      exact (card_le_card cover).trans ((ih earlier sub).trans (by omega))
    have sub (v) (hv : v ∈ need) : v ∈ p :=
      (List.mem_append.mp (inside v hv)).resolve_right fun e =>
        h ((List.mem_singleton.mp e : v = z) ▸ hv)
    exact (ih need sub).trans (by omega)

def raw8 (i : Fin 8) : Signal 8 := fun x => x i
def inputs8 : Bank (Row 8) :=
  [fun _ => false,fun _ => true,raw8 0,raw8 1,raw8 2,raw8 3,raw8 4,raw8 5,raw8 6,raw8 7]

def parity8 : Signal 8 := fun x =>
  x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7

theorem parity_upper : Easy inputs8 7 parity8 := by
  have b0 : Built inputs8 0 inputs8 := .start
  have b1 := Built.gate b0 (x := raw8 0) (by simp [inputs8])
    (y := raw8 1) (by simp [inputs8]) Bool.xor
  have b2 := Built.gate b1 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 2) (by simp [inputs8]) Bool.xor
  have b3 := Built.gate b2 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 3) (by simp [inputs8]) Bool.xor
  have b4 := Built.gate b3 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 4) (by simp [inputs8]) Bool.xor
  have b5 := Built.gate b4 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 5) (by simp [inputs8]) Bool.xor
  have b6 := Built.gate b5 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 6) (by simp [inputs8]) Bool.xor
  have b7 := Built.gate b6 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    (y := raw8 7) (by simp [inputs8]) Bool.xor
  exact ⟨7,le_rfl,_,b7,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

theorem parity_lower (H : ℕ) (realized : Easy inputs8 H parity8) : 7 ≤ H := by
  have col (i : Fin 8) : changes (raw8 i) = {i} := by ext; simp [changes,raw8]
  have raw : ∀ x ∈ inputs8, #(changes x) ≤ 1 := by
    intro x hx
    simp [inputs8] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
      first | rw [col]; simp | simp [changes]
  have all : changes parity8 = univ := by
    ext i
    simp only [changes,mem_filter,mem_univ,true_and,iff_true]
    fin_cases i <;> decide
  obtain ⟨n,le,p,b,h⟩ := realized
  have t := cone_pins inputs8 p n b raw {parity8} (by simpa)
  simp [all] at t
  omega

theorem finite_counterexample :
    powerPrice 6 = 8 ∧ field 6 8 = 4 ∧ width 6 8 = 8 ∧ (2:ℕ)^4 = 16 ∧
    (2:ℕ)^4 < 8+8+2 ∧ Easy inputs8 7 parity8 ∧ ¬ Easy inputs8 6 parity8 ∧
    ∀ mode, ¬ Positive mode 4 8 7 inputs8 parity8 := by
  have e : powerPrice 6 = 8 := by
    obtain ⟨_,hi,lo⟩ := power_rounding 6
    have a : 7 < powerPrice 6 := by
      by_contra! h
      exact (show (7:ℕ)^10 < 6^11 by decide).not_ge (hi.trans (Nat.pow_le_pow_left h 10))
    have b : powerPrice 6 ≤ 8 := le_of_not_gt fun h => (lo 8 h).not_ge (by decide)
    omega
  refine ⟨e,by decide,by decide,rfl,by decide,parity_upper,fun h => ?_,?_⟩
  · have := parity_lower 6 h; omega
  rintro mode ⟨_,_,_,_,_,h,t⟩
  obtain ⟨j,b,l⟩ := visible_prefix h (by decide)
  have := parity_lower j ⟨j,le_rfl,_,b,t⟩
  change 10+j ≤ 16 at l
  omega

-- A depth-first transcript emits a pointer to each previously completed
-- signal. New gates are emitted after both children, so their positions
-- supply the discovery flags and the root needs no flag.
variable {X : Type} {base p : Bank X} {n : ℕ}
abbrev Visit := Sum ℕ Code

def tapes (m : ℕ) : ℕ → ℕ → Finset (List Visit)
  | 0, r => if r = 0 then {[]} else ∅
  | k+1, r =>
    ((univ ×ˢ tapes m k r).image fun p => Sum.inr p.1 :: p.2) ∪
    (((range (if r = 0 then 0 else m)) ×ˢ tapes m k (r-1)).image fun p => Sum.inl p.1 :: p.2)

theorem tape_bound (m k r : ℕ) :
    #(tapes m k r) ≤ 16^(k-r) * k.choose r * m^r := by
  have codes : Fintype.card Code = 16 := by simp [Code]
  induction k generalizing r with
  | zero => cases r <;> simp [tapes]
  | succ k ih =>
    rw [tapes]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    rw [card_product,card_product,card_range,card_univ,codes]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ih r))
      (Nat.mul_le_mul_left _ (ih (r-1)))).trans
    cases r with
    | zero => simp [pow_succ,mul_comm]
    | succ r =>
      simp only [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
        Nat.succ_ne_zero,ite_false,pow_succ m]
      by_cases h : r+1 ≤ k
      · rw [show k-r = k-(r+1)+1 by omega, pow_succ 16]
        exact le_of_eq (by ring)
      rw [Nat.choose_eq_zero_of_lt (by omega : k < r+1)]
      exact le_of_eq (by ring)

def ShortRefs (w : List Visit) (m : ℕ) := ∀ i, Sum.inl i ∈ w → i < m

theorem tape_mem (w : List Visit) (m : ℕ) (low : ShortRefs w m) :
    w ∈ tapes m w.length (w.countP Sum.isLeft) := by
  induction w with
  | nil => simp [tapes]
  | cons a t ih =>
    have prev := ih fun i hi => low i (by simp [hi])
    cases a with
    | inl i =>
      have h := low i (by simp)
      simp only [List.length_cons,List.countP_cons,Sum.isLeft_inl,ite_true,tapes]
      exact mem_union_right _ (mem_image.mpr ⟨(i,t),by simp [h,prev],rfl⟩)
    | inr c =>
      simp only [List.length_cons,List.countP_cons,Sum.isLeft_inr,Bool.false_eq_true,ite_false,
        Nat.add_zero,tapes]
      exact mem_union_left _ (mem_image.mpr ⟨(c,t),by simp [prev],rfl⟩)

def packet (d j : ℕ) : Finset (List Visit) :=
  if j = 0 then (range (d+2)).image fun i => [Sum.inl i]
  else ((tapes (j+d+2) (2*j) (j+1) ×ˢ univ).image fun p => p.1 ++ [Sum.inr p.2])

theorem archive_bound (s d : ℕ) :
    #((range (s+1)).biUnion (packet d)) ≤ descriptions s d := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  by_cases hj : j = 0
  · subst j
    simpa [packet] using (card_image_le (s := range (d+2)) (f := fun i => [(Sum.inl i : Visit)]))
  simp only [packet,hj,ite_false]
  apply card_image_le.trans
  rw [card_product,card_univ,show Fintype.card Code = 16 by simp [Code]]
  apply (Nat.mul_le_mul_right _ (tape_bound ..)).trans
  rw [← Nat.choose_symm (show j+1 ≤ 2*j by omega),show 2*j-(j+1)=j-1 by omega]
  conv => rhs; lhs; lhs; rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),pow_succ]
  exact le_of_eq (by ring)

def visitStep (state : Bank X × Bank X) (v : Visit) : Bank X × Bank X :=
  match v,state with
  | .inl i,(seen,stack) => (seen,(seen[i]?.getD (fun _ => false)) :: stack)
  | .inr c,(seen,y::x::stack) =>
      let z := applyCode c x y
      (z :: seen,z :: stack)
  | _,s => s

def Recorded (p seen : Bank X) (x : X → Bool) :=
  ∃ (q : Bank X) (w : List Visit) (j : ℕ),
    q.Nodup ∧ (∀ y ∈ q, y ∈ seen ∨ y ∈ p) ∧ (∀ y ∈ seen, y ∈ q) ∧
    q.length = seen.length+j ∧ w.length = 2*j+1 ∧ w.countP Sum.isLeft = j+1 ∧
    ShortRefs w q.length ∧
    ((j = 0 ∧ ∃ i, w = [.inl i]) ∨ (0 < j ∧ ∃ t c, w = t ++ [.inr c])) ∧
    ∀ stack : Bank X, w.foldl visitStep (seen,stack) = (q,x::stack)

theorem record_old (p seen : Bank X) (x : X → Bool) (h : x ∈ seen) (unique : seen.Nodup) :
    Recorded p seen x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  refine ⟨seen,[.inl i.val],0,unique,fun _ h => .inl h,fun _ h => h,rfl,rfl,rfl,
    ?_,.inl ⟨rfl,i.val,rfl⟩,?_⟩
  · intro v hv
    have e : v = i.val := by simpa using hv
    exact e.symm ▸ i.isLt
  intro stack
  simp [visitStep,i.isLt]

theorem record_gate (b : Built base n p) (x : X → Bool) (hx : x ∈ p)
    (seen : Bank X) (unique : seen.Nodup) (start : ∀ y ∈ base, y ∈ seen) :
    Recorded p seen x := by
  induction b generalizing x seen with
  | start => exact record_old _ _ _ (start _ hx) unique
  | @gate n p u v prev hu hv c ih =>
    by_cases old : x ∈ p
    · obtain ⟨q,w,j,h,mem,rest⟩ := ih x old seen unique start
      exact ⟨q,w,j,h,fun y hy => (mem y hy).imp_right (List.mem_append_left _),rest⟩
    by_cases got : x ∈ seen
    · exact record_old _ _ _ got unique
    obtain rfl := List.mem_singleton.mp ((List.mem_append.mp hx).resolve_left old)
    obtain ⟨q,w,j,h,mem,keep,lq,lw,nw,refs,_,read⟩ := ih u hu seen unique start
    obtain ⟨r,t,k,g,sub,more,lr,lt,nt,refs',_,read'⟩ := ih v hv q h (fun y hy => keep y (start y hy))
    have limited (y) (hy : y ∈ r) : y ∈ seen ∨ y ∈ p :=
      (sub _ hy).elim (mem _) Or.inr
    have fresh : applyCode c u v ∉ r := fun ok => (limited _ ok).elim got old
    refine ⟨applyCode c u v :: r,w++t++[.inr c],j+k+1,List.nodup_cons.mpr ⟨fresh,g⟩,
      ?_,fun y hy => List.mem_cons_of_mem _ (more y (keep y hy)),?_,?_,?_,?_,
      .inr ⟨by omega,w++t,c,rfl⟩,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with e|e
      · exact .inr (by simp [e])
      exact (limited y e).imp_right (List.mem_append_left _)
    · rw [List.length_cons]; omega
    · simp only [List.length_append,lw,lt,List.length_singleton]; omega
    · simp only [List.countP_append,nw,nt]
      simp; omega
    · intro i hi
      simp at hi
      rcases hi with a|a
      · have := refs _ a; rw [List.length_cons]; omega
      have := refs' _ a; rw [List.length_cons]; omega
    intro stack
    rw [List.foldl_append,List.foldl_append,read,read']
    rfl

theorem distinct_bound (b : Built base n p) :
    (∀ y ∈ base, y ∈ p) ∧ #p.toFinset ≤ #base.toFinset+n := by
  induction b with
  | start => simp
  | @gate n p x y prev hx hy c ih =>
    refine ⟨fun a ha => List.mem_append_left _ (ih.1 a ha),?_⟩
    rw [List.toFinset_append]
    have one : #([applyCode c x y].toFinset) = 1 := by simp
    exact (card_union_le ..).trans (by rw [one]; have := ih.2; omega)

def readTape (base : Bank X) (w : List Visit) :=
  (w.foldl visitStep (base.toFinset.toList,[])).2.headD (fun _ => false)

theorem dfs_encode (s d : ℕ) (size : base.length ≤ d+2) (x : X → Bool)
    (cheap : Easy base s x) :
    x ∈ ((range (s+1)).biUnion (packet d)).image (readTape base) := by
  obtain ⟨n,le,p,b,hx⟩ := cheap
  obtain ⟨old,bound⟩ := distinct_bound b
  obtain ⟨q,w,j,h,mem,_,lq,lw,refs,low,last,decode⟩ :=
    record_gate b _ hx base.toFinset.toList (nodup_toList _) (by simp)
  have sub : q.toFinset ⊆ p.toFinset := by
    intro y hy
    simp only [List.mem_toFinset] at hy ⊢
    exact (mem y hy).elim (fun h => old y (by simpa using h)) id
  have cnt := (card_le_card sub).trans bound
  rw [List.toFinset_card_of_nodup h] at cnt
  rw [length_toList] at lq
  have short : q.length ≤ j+d+2 := by have := List.toFinset_card_le (l := base); omega
  refine mem_image.mpr ⟨w,mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),?_⟩,?_⟩
  · rcases last with ⟨rfl,i,rfl⟩ | ⟨hj,t,c,rfl⟩
    · have a := low i (by simp)
      simp [packet,show i < d+2 by omega]
    have h' := tape_mem t (j+d+2) fun i hi => (low i (by simp [hi])).trans_le short
    simp only [List.length_append,List.length_singleton] at lw
    simp at refs
    rw [show t.length = 2*j by omega,refs] at h'
    simp only [packet,ne_of_gt hj,ite_false]
    exact mem_image.mpr ⟨(t,c),mem_product.mpr ⟨h',mem_univ _⟩,rfl⟩
  simp [readTape,decode]

theorem binary_image (s d : ℕ) (size : base.length ≤ d+2) (outputs : Finset (X → Bool))
    (cheap : ∀ x ∈ outputs, Easy base s x) : #outputs ≤ descriptions s d :=
  (card_le_card (show outputs ⊆ ((range (s+1)).biUnion (packet d)).image (readTape base) from
    fun x h => dfs_encode s _ size x (cheap x h))).trans (card_image_le.trans (archive_bound ..))

theorem unrestricted_kill (N s : ℕ) (large : 2^16 ≤ N) (price : BothPrices N s)
    (raw : Bank (Fin (2^width N s))) (size : raw.length ≤ width N s+2)
    (bare : Finset (Row (2^width N s))) (included : ∀ x ∈ bare, Easy raw s x) :
    ∃ x, ¬ Easy raw s x ∧ x ∉ bare := by
  let image := univ.filter (Easy raw s)
  obtain ⟨x,hx,hb⟩ := static_kill N s large price image bare
    (fun x h => mem_filter.mpr ⟨mem_univ _,included x h⟩)
    (binary_image s _ size image fun _ h => (mem_filter.mp h).2)
  exact ⟨x,fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩),hb⟩

end RhoFloor.Track118
