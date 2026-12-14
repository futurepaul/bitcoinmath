module

public import RhoFloor.Frontier.Track56SlpDehnRetraction

@[expose] public section
set_option autoImplicit false
namespace RhoFloor.Track56
open FreeGroup hiding map_mul map_inv map_one
noncomputable section

/-- Infinite alphabet, with all initial segments invariant. -/
abbrev HF := FreeGroup ℕ
abbrev Letter := ℕ × Bool
def thetaGen (i : ℕ) : HF := if i ≤ 1 then of i else of i * of (i-1)
def invGen : ℕ → HF
  | 0 => of 0
  | 1 => of 1
  | i+2 => of (i+2) * (invGen (i+1))⁻¹

def hydraTheta := lift thetaGen
def hydraThetaInv := lift invGen

@[simp] theorem thetaOf (i : ℕ) : hydraTheta (of i) = thetaGen i := lift_apply_of
@[simp] theorem tiOf (i : ℕ) : hydraThetaInv (of i) = invGen i := lift_apply_of

private theorem thetaGenInv (i : ℕ) : hydraTheta (invGen i) = of i := by
  match i with
  | 0 => simp [invGen,thetaGen]
  | 1 => simp [invGen,thetaGen]
  | n+2 =>
    rw [invGen,map_mul,map_inv,thetaGenInv (n+1),thetaOf]
    simp [thetaGen,mul_assoc]

theorem hydraTheta_inverse : hydraTheta.comp hydraThetaInv = MonoidHom.id HF ∧
    hydraThetaInv.comp hydraTheta = MonoidHom.id HF := by
  constructor
  · ext i; simp [thetaGenInv]
  · ext i
    match i with
    | 0 => simp [thetaGen,invGen]
    | 1 => simp [thetaGen,invGen]
    | n+2 => simp [thetaGen,invGen,mul_assoc]

def thetaPerm : Equiv.Perm HF :=
  ⟨hydraThetaInv,hydraTheta,DFunLike.congr_fun hydraTheta_inverse.1,
    DFunLike.congr_fun hydraTheta_inverse.2⟩

def firstH (w : HF) := w.toWord.head?

private theorem headPos (j : ℕ) (u : HF) (h : firstH u ≠ some (j,false)) :
    firstH (of j*u) = some (j,true) := by
  unfold firstH at *
  rw [← mk_eq_of,toWord_mk_mul_eq]; simp [h]

private theorem headNeg (j : ℕ) (u : HF) (h : firstH u ≠ some (j,true)) :
    firstH ((of j)⁻¹*u) = some (j,false) := by
  unfold firstH at *
  rw [← mk_eq_inv_of,toWord_mk_mul_eq]; simp [h]

def bareNeg (j : ℕ) : Letter := if j ≤ 1 then (j,false) else (j-1,true)

private theorem protectedGen (j : ℕ) (u : HF) (h : firstH u ≠ some (j,true)) :
    firstH ((invGen j)⁻¹*u) = some (bareNeg j) := by
  match j with
  | 0 => exact headNeg _ _ h
  | 1 => exact headNeg _ _ h
  | i+2 =>
    rw [invGen,mul_inv_rev,inv_inv,mul_assoc]
    have a := headNeg _ _ h
    have t (k : ℕ) (_hk : k ≤ i+1) (v : HF) (e : firstH v = some (k+1,false)) :
        firstH (invGen k*v) = some (k,true) := by
      match k with
      | 0 => exact headPos _ _ (by simp [e])
      | 1 => exact headPos _ _ (by simp [e])
      | l+2 =>
        rw [invGen,mul_assoc]
        apply headPos
        rw [protectedGen (l+1) v (by simp [e])]
        unfold bareNeg
        split <;> simp
    exact t _ le_rfl _ a
termination_by j
decreasing_by omega

/-- Number of consecutive negative successors after the leading negative letter.
Axis zero is fixed and does not enter a staircase. -/
def stair (j : ℕ) : List Letter → ℕ
  | [] => 0
  | (k,b)::l =>
    if j ≠ 0 ∧ k = j+1 ∧ b = false then stair k l + 1 else 0

def predict : List Letter → Option Letter
  | [] => none
  | (j,true)::_ => some (j,true)
  | (j,false)::l =>
    if stair j l % 2 = 0 then some (bareNeg j) else some (j+1,false)

private def Accurate (l : List Letter) : Prop :=
  firstH (hydraThetaInv (mk l)) = predict l ∧
    ∀ j t, l = (j,false)::t → stair j t % 2 = 0 →
      ∃ v, hydraThetaInv (mk l) = (invGen j)⁻¹*v ∧ firstH v ≠ some (j,true)

private theorem noPositive {j : ℕ} {l : List Letter} (h : Accurate l)
    (a : l.head? ≠ some (j,true)) (b : l.head? ≠ some (j+1,false)) :
    firstH (hydraThetaInv (mk l)) ≠ some (j,true) := by
  rw [h.1]
  rcases l with _|⟨⟨k,_|_⟩,t⟩
  · simp [predict]
  · simp only [predict,bareNeg]
    split_ifs <;> simp_all; omega
  · exact a

private theorem noNegative {j : ℕ} {l : List Letter} (h : Accurate l)
    (a : 1 < j ∨ l.head? ≠ some (j,false)) (b : j ≤ 1 ∨ l.head? ≠ some (j-1,false)) :
    firstH (hydraThetaInv (mk l)) ≠ some (j,false) := by
  rw [h.1]
  rcases l with _|⟨⟨k,_|_⟩,t⟩
  · simp [predict]
  · by_cases e : k = 0
    · subst k
      have z : stair 0 t = 0 := by cases t <;> simp [stair]
      simp [predict,z,bareNeg]; simp at a; omega
    simp only [predict,bareNeg]
    split_ifs <;> simp_all
    all_goals omega
  · simp [predict]

private theorem redTail {Y : Type} {j : Y} {b : Bool} {l : List (Y × Bool)}
    (r : IsReduced ((j,b)::l)) : IsReduced l ∧ l.head? ≠ some (j,!b) := by
  cases l with
  | nil => simp
  | cons x l =>
    obtain ⟨h,e⟩ := isReduced_cons_cons.mp r
    refine ⟨e,?_⟩
    cases x; cases b <;> simp_all

private theorem consP {Y : Type} (j : Y) (l : List (Y × Bool)) :
    mk ((j,true)::l) = of j * mk l := rfl
private theorem consN {Y : Type} (j : Y) (l : List (Y × Bool)) :
    mk ((j,false)::l) = (of j)⁻¹ * mk l := rfl

private theorem positiveCase (j : ℕ) (l : List Letter) (r : IsReduced ((j,true)::l))
    (h : Accurate l) (ih : ∀ t, t.length < l.length → IsReduced t → Accurate t) :
    firstH (hydraThetaInv (mk ((j,true)::l))) = some (j,true) := by
  obtain ⟨red,e⟩ := redTail r
  rw [consP,map_mul,tiOf]
  match j with
  | 0 => exact headPos 0 _ (noNegative h (.inr e) (.inl (by decide)))
  | 1 => exact headPos 1 _ (noNegative h (.inr e) (.inl (by decide)))
  | i+2 =>
    rw [invGen,mul_assoc]
    apply headPos
    by_cases a : l.head? = some (i+1,true)
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp a
      obtain ⟨rt,b⟩ := redTail red
      rw [consP,map_mul,tiOf,inv_mul_cancel_left]
      exact noNegative (ih t (by simp) rt) (.inl (by omega)) (.inr b)
    · rw [protectedGen _ _ (noPositive h a e)]
      unfold bareNeg
      split <;> simp


private theorem negativeCase (j : ℕ) (l : List Letter) (r : IsReduced ((j,false)::l))
    (h : Accurate l) : Accurate ((j,false)::l) := by
  have a := (redTail r).2
  have stable (e : stair j l % 2 = 0) (b : firstH (hydraThetaInv (mk l)) ≠ some (j,true)) :
      Accurate ((j,false)::l) := by
    constructor
    · rw [consN,map_mul,map_inv,tiOf,protectedGen _ _ b,predict,ite_eq_left e]
    · rintro k t ht _
      cases ht
      exact ⟨_,by rw [consN,map_mul,map_inv,tiOf],b⟩
  by_cases q : l.head? = some (j+1,false)
  · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp q
    by_cases z : j = 0
    · subst j
      apply stable (by simp [stair])
      rw [h.1]; simp [predict,bareNeg]; split <;> simp
    have step : stair j ((j+1,false)::t) = stair (j+1) t + 1 := by simp [stair,z]
    by_cases ev : stair (j+1) t % 2 = 0
    · obtain ⟨v,hv,b⟩ := h.2 _ _ rfl ev
      have p : invGen (j+1) = of (j+1) * (invGen j)⁻¹ := by
        cases j with
        | zero => contradiction
        | succ i => rfl
      have odd : stair j ((j+1,false)::t) % 2 ≠ 0 := by omega
      constructor
      · rw [consN,map_mul,map_inv,tiOf,hv,p,mul_inv_rev,inv_inv,← mul_assoc,
          ← mul_assoc,inv_mul_cancel,one_mul,headNeg _ _ b,predict,ite_eq_right odd]
      · rintro i u he; cases he; exact fun e => (odd e).elim
    · apply stable (by omega)
      rw [h.1,predict,ite_eq_right ev]; simp
  · have e : stair j l = 0 := by
      rcases l with _|⟨⟨k,b⟩,t⟩
      · rfl
      · simp [stair]; grind
    exact stable (by simp [e]) (noPositive h a q)

private theorem accurateAll (l : List Letter) (r : IsReduced l) : Accurate l := by
  match l with
  | [] => exact ⟨by rw [show mk ([] : List Letter) = 1 from rfl,map_one]; simp [firstH,predict],by simp⟩
  | (j,false)::t => exact negativeCase j t r (accurateAll t (redTail r).1)
  | (j,true)::t =>
    exact ⟨positiveCase j t r (accurateAll t (redTail r).1) (fun u _ => accurateAll u),by simp⟩
termination_by l.length
decreasing_by
  all_goals simp_wf
  omega

theorem hydra_theta_inv_exact_prefix (w : HF) :
    firstH (hydraThetaInv w) = predict w.toWord := by
  simpa only [mk_toWord] using (accurateAll w.toWord isReduced_toWord).1


abbrev GammaAction := Equiv.Perm HF
def leftH (j : ℕ) : GammaAction :=
  ⟨fun w => of j * w,fun w => (of j)⁻¹*w,by intro; simp,by intro; simp⟩
def hGate (i : Fin 4) := if i = 0 then leftH 0 else leftH i * thetaPerm
def evalH := lift hGate

def bucket (i : Fin 4) (b : Bool) (u : HF) :=
  if b then firstH u = some (i.val,true) else firstH (hydraThetaInv u) = some (i.val,false)

private theorem tiPositive {i : ℕ} {u : HF} (h : firstH u = some (i,true)) :
    firstH (hydraThetaInv u) = some (i,true) := by
  obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp h
  rw [hydra_theta_inv_exact_prefix,e,predict]

private theorem tiZero (u : HF) :
    firstH (hydraThetaInv u) = some (0,false) ↔ firstH u = some (0,false) := by
  rw [hydra_theta_inv_exact_prefix,firstH]
  rcases u.toWord with _|⟨⟨k,_|_⟩,t⟩
  · simp [predict]
  · by_cases z : k = 0
    · subst k
      have a : stair 0 t = 0 := by cases t <;> simp [stair]
      simp [predict,a,bareNeg]
    · simp only [predict,bareNeg]; split_ifs <;> simp [z]
  · simp [predict]

theorem hydra_bucket_disjoint {i j : Fin 4} {a b : Bool} {u : HF}
    (h : bucket i a u) (e : bucket j b u) : (i,a) = (j,b) := by
  cases a <;> cases b <;> simp [bucket] at h e ⊢
  · exact Fin.ext (by simpa using h.symm.trans e)
  · have := h.symm.trans (tiPositive e); simp at this
  · have := (tiPositive h).symm.trans e; simp at this
  · exact Fin.ext (by simpa using h.symm.trans e)

private theorem hit (i : Fin 4) (b : Bool) (u : HF) (h : ¬ bucket i (!b) u) :
    bucket i b ((if b then hGate i else (hGate i)⁻¹) u) := by
  by_cases z : i = 0
  · subst i
    cases b
    · apply (tiZero _).2
      exact headNeg _ _ h
    · exact headPos _ _ (fun e => h ((tiZero u).2 e))
  · cases b
    · simp only [bucket,Bool.false_eq_true,ite_false,hGate,z]
      change firstH (hydraThetaInv (hydraTheta ((of i.val)⁻¹*u))) = _
      rw [show ∀ w, hydraThetaInv (hydraTheta w) = w from DFunLike.congr_fun hydraTheta_inverse.2]
      exact headNeg _ _ h
    · simp only [bucket,ite_true,hGate,z,ite_false]
      exact headPos _ _ h

private theorem hitWord (l : List (Fin 4 × Bool)) (r : IsReduced l) :
    ∀ p, l.head? = some p → bucket p.1 p.2 (evalH (mk l) 1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨i,b⟩
    rintro q e
    cases e
    obtain ⟨red,k⟩ := redTail r
    have a : ¬bucket i (!b) (evalH (mk l) 1) := by
      intro h
      cases l with
      | nil =>
        rw [show mk ([] : List (Fin 4 × Bool)) = 1 from rfl,map_one evalH] at h
        cases b <;> simp [bucket,firstH] at h
      | cons p t =>
        exact k (congrArg some (hydra_bucket_disjoint (ih red p rfl) h))
    have g := hit i b _ a
    cases b
    · rw [consN,map_mul,map_inv]; exact g
    · rw [consP,map_mul]; exact g

theorem hydra_subgroup_free_ping_pong : Function.Injective evalH := by
  suffices h : ∀ w, evalH w = 1 → w = 1 by
    intro a b e
    exact eq_of_mul_inv_eq_one (h _ (by rw [map_mul,map_inv,e,mul_inv_cancel]))
  intro w e
  have t := hitWord w.toWord isReduced_toWord
  rw [mk_toWord,e] at t
  cases h : w.toWord with
  | nil => exact toWord_eq_nil_iff.mp h
  | cons p l =>
    have k := t p (by rw [h]; rfl)
    cases p.2 <;> simp [bucket,firstH] at k


def hydra3Seq : ℕ → ℕ
  | 0 => 0
  | n+1 => 3*2^hydra3Seq n-2

def towerTwo : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^towerTwo n

private theorem seqStep (n : ℕ) : hydra3Seq (n+1) = 2^hydra3Seq n + 2*(2^hydra3Seq n-1) := by
  have h : 0 < (2:ℕ)^hydra3Seq n := by positivity
  rw [hydra3Seq]; omega

theorem hydra3_exact_recurrence :
    hydra3Seq 1 = 1 ∧ (∀ n, hydra3Seq (n+1) = 3*2^hydra3Seq n-2) ∧
    ∀ n, towerTwo n ≤ hydra3Seq n := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [towerTwo,seqStep]
    exact Nat.le_add_right_of_le (Nat.pow_le_pow_right (by decide) ih)

def exitTime (s : ℕ) := 3*2^s-2
def strip2 (s : ℕ) : List (Fin 4) := 2 :: List.replicate s 1
def strip3 : ℕ → List (Fin 4)
  | 0 => [3]
  | s+1 => strip3 s ++ strip2 (exitTime s)
def hydraPath : ℕ → List (Fin 4)
  | 0 => []
  | n+1 => hydraPath n ++ strip3 (hydra3Seq n)

private theorem exitNext (s : ℕ) : exitTime (s+1) = 2*exitTime s+2 := by
  have : 0 < (2:ℕ)^s := by positivity
  simp only [exitTime,pow_succ]; omega

private theorem stripLen (s : ℕ) :
    s + (strip3 s).length = exitTime s ∧ (0 : Fin 4) ∉ strip3 s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [strip3,exitNext]
    simp [strip2,ih.2]
    omega

theorem hydraPath_length (n : ℕ) :
    (hydraPath n).length = hydra3Seq n ∧ (0 : Fin 4) ∉ hydraPath n := by
  induction n with
  | zero => exact ⟨rfl,by simp [hydraPath]⟩
  | succ n ih =>
    have e := stripLen (hydra3Seq n)
    rw [hydraPath,List.length_append,ih.1,e.1]
    exact ⟨rfl,by simp [ih.2,e.2]⟩

section Travel
variable {G : Type} [Group G] (a : Fin 4 → G) (t : G)

def hLetter (i : Fin 4) := if i = 0 then a 0 else a i * t
def letters (l : List (Fin 4)) := (l.map (hLetter a t)).prod

structure HydraRules : Prop where
  fixed0 : t * a 0 = a 0 * t
  fixed1 : t * a 1 = a 1 * t
  second : a 2 * t = t * (a 2 * a 1)
  third : a 3 * t = t * (a 3 * a 2)

variable {a t}
private theorem stripTwo (r : HydraRules a t) (s : ℕ) :
    a 2 * t^(2*s+1) = t^s * letters a t (strip2 s) := by
  have k : letters a t (strip2 s) = (a 2*t)*(a 1*t)^s := by
    simp [strip2,letters,hLetter]
  rw [k]
  clear k
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)+1 = 1+(2*s+1)+1 by omega,pow_add,pow_add,pow_one,
      ← mul_assoc,← mul_assoc]
    conv_lhs => rw [r.second]
    rw [mul_assoc t (a 2 * a 1),mul_assoc (a 2),
      ← (show Commute t (a 1) from r.fixed1).pow_left (2*s+1) |>.eq]
    rw [← mul_assoc (a 2),ih,pow_succ' t s,pow_succ (a 1*t)]
    simp only [mul_assoc]

private theorem stripThree (r : HydraRules a t) (s : ℕ) :
    a 3 * t^exitTime s = t^s * letters a t (strip3 s) := by
  induction s with
  | zero => simp [exitTime,strip3,letters,hLetter]
  | succ s ih =>
    rw [exitNext,show 2*exitTime s+2 = 1+(2*exitTime s+1) by omega,pow_add,pow_one,
      ← mul_assoc,r.third,mul_assoc t (a 3 * a 2),mul_assoc (a 3),stripTwo r,
      ← mul_assoc (a 3),ih,pow_succ' t s,strip3]
    simp [letters,mul_assoc]

theorem hydraPath_travel (r : HydraRules a t) (n : ℕ) :
    a 3 ^ n * t ^ hydra3Seq n = letters a t (hydraPath n) := by
  induction n with
  | zero => simp [hydra3Seq,hydraPath,letters]
  | succ n ih =>
    rw [pow_succ,mul_assoc,show hydra3Seq (n+1) = exitTime (hydra3Seq n) from rfl,
      stripThree r,← mul_assoc,ih,hydraPath]
    simp [letters]

theorem hydra_conjugate (r : HydraRules a t) (n : ℕ) :
    conjW (a 3 ^ n) (a 0) = conjW (letters a t (hydraPath n)) (a 0) := by
  rw [← hydraPath_travel r,conjW,conjW,mul_assoc _ (t ^ _),
    ((show Commute t (a 0) from r.fixed0).pow_left _).eq]
  group

end Travel

abbrev HydraGen := Fin 4 ⊕ Bool
def ha (i : Fin 4) : FreeGroup HydraGen := of (.inl i)
def ht : FreeGroup HydraGen := of (.inr false)
def hs : FreeGroup HydraGen := of (.inr true)

def hydraBase : Set (FreeGroup HydraGen) :=
  {commW ht (ha 0),commW ht (ha 1),conjW ht⁻¹ (ha 2) * (ha 2 * ha 1)⁻¹,
    conjW ht⁻¹ (ha 3) * (ha 3 * ha 2)⁻¹}

def hydra3Relators := hydraBase ∪ Set.range (fun i => commW hs (hLetter ha ht i))
def hydra3ExtRelators {s : ℕ} (W : Definitions HydraGen s) := extRelators hydra3Relators W
def hydraMiddle (n : ℕ) := conjW (ha 3^n) (ha 0)
def hydra3TargetWord (n : ℕ) := commW hs (hydraMiddle n)

private theorem mapComm {G H : Type} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (commW a b) = commW (f a) (f b) := by simp [commW,conjW]

private theorem commOne {G : Type} [Group G] {a b : G} :
    commW a b = 1 ↔ a*b = b*a := by
  simp [commW,conjW,mul_inv_eq_iff_eq_mul]

private theorem conjOne {G : Type} [Group G] {a b c : G} :
    conjW b⁻¹ a * c⁻¹ = 1 ↔ a*b = b*c := by
  rw [mul_inv_eq_one,conjW,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]

theorem hydra3_identity (n : ℕ) :
    PresentedGroup.mk hydra3Relators (hydra3TargetWord n) = 1 := by
  let f := PresentedGroup.mk hydra3Relators
  have base : ∀ r ∈ hydraBase, f r = 1 := fun _ hr => PresentedGroup.one_of_mem (.inl hr)
  have r : HydraRules (f ∘ ha) (f ht) := by
    constructor
    · exact commOne.mp (by rw [Function.comp_apply,← mapComm]; exact base _ (by simp [hydraBase]))
    · exact commOne.mp (by rw [Function.comp_apply,← mapComm]; exact base _ (by simp [hydraBase]))
    · exact conjOne.mp (by simpa [conjW] using base (conjW ht⁻¹ (ha 2) * (ha 2 * ha 1)⁻¹) (by simp [hydraBase]))
    · exact conjOne.mp (by simpa [conjW] using base (conjW ht⁻¹ (ha 3) * (ha 3 * ha 2)⁻¹) (by simp [hydraBase]))
  have c : ∀ l, Commute (f hs) (letters (f ∘ ha) (f ht) l) := by
    intro l
    induction l with
    | nil => simp [letters]
    | cons i l ih =>
      have e : f (commW hs (hLetter ha ht i)) = 1 :=
        PresentedGroup.one_of_mem (.inr ⟨i,rfl⟩)
      rw [mapComm,commOne] at e
      apply Commute.mul_right _ ih
      simpa [Commute,SemiconjBy,hLetter,apply_ite f] using e
  change f (commW hs _) = 1
  rw [mapComm,commOne,show f (hydraMiddle n) = conjW ((f ∘ ha) 3 ^ n) ((f ∘ ha) 0)
    by simp [hydraMiddle,conjW],hydra_conjugate r]
  have h0 : Commute (f hs) ((f ∘ ha) 0) := by
    simpa [letters,hLetter] using c [0]
  exact ((c _).mul_right h0).mul_right (c _).inv_right


private theorem actionRules : HydraRules (fun i => leftH i.val) thetaPerm := by
  constructor
  · ext u
    change hydraThetaInv (of 0*u) = of 0 * hydraThetaInv u
    simp [invGen]
  · ext u
    change hydraThetaInv (of 1*u) = of 1 * hydraThetaInv u
    simp [invGen]
  · ext u
    change of 2 * hydraThetaInv u = hydraThetaInv (of 2 * (of 1 * u))
    rw [map_mul,map_mul,tiOf,tiOf,show invGen 2 = of 2 * (invGen 1)⁻¹ from rfl]; simp [mul_assoc]
  · ext u
    change of 3 * hydraThetaInv u = hydraThetaInv (of 3 * (of 2 * u))
    rw [map_mul,map_mul,tiOf,tiOf,show invGen 3 = of 3 * (invGen 2)⁻¹ from rfl]
    simp [mul_assoc]

abbrev HWord := FreeGroup (Fin 4)
def positiveH (l : List (Fin 4)) : HWord := (l.map of).prod

private theorem evPositive (l : List (Fin 4)) :
    evalH (positiveH l) = letters (fun i => leftH i.val) thetaPerm l := by
  simp [positiveH,letters,map_list_prod,List.map_map,Function.comp_def,evalH,hGate]
  rfl

private theorem uniformRed {Y : Type} (l : List (Y × Bool)) (b : Bool)
    (h : ∀ p ∈ l, p.2 = b) : IsReduced l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    apply List.IsChain.cons (ih (fun q hq => h q (by simp [hq])))
    intro q hq _
    exact (h p (by simp)).trans (h q (List.mem_cons_of_mem _ (List.mem_of_mem_head? hq))).symm

private theorem positiveNorm (l : List (Fin 4)) (h : 0 ∉ l) :
    FreeGroup.norm (conjW (positiveH l) (of 0)) = 2*l.length+1 := by
  let v := l.map (fun i => (i,true))
  have e : positiveH l = mk v := by
    unfold positiveH v
    clear h
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.prod_cons,ih,consP]
  have rp := uniformRed v true (by simp [v])
  have rn := uniformRed (invRev v) false (by simp [invRev,v])
  have r : IsReduced (v ++ (0,true) :: invRev v) := by
    apply List.IsChain.append rp
    · apply List.IsChain.cons rn
      intro q hq eq
      have z := List.mem_of_mem_head? hq
      simp [invRev,v] at z
      obtain ⟨i,hi,rfl⟩ := z
      change (0 : Fin 4) = i at eq
      exact (h (eq.symm ▸ hi)).elim
    · intro p hp q hq _
      have z := List.mem_of_mem_getLast? hp
      simp [v] at z
      obtain ⟨_,_,rfl⟩ := z
      cases hq; rfl
  rw [conjW,e,mul_assoc,show mk v * (of 0 * (mk v)⁻¹) =
    mk (v ++ (0,true) :: invRev v) from rfl,FreeGroup.norm,toWord_mk,r.reduce_eq]
  simp [v,invRev_length]; omega

/- Word distance on the free subgroup and zero on its complement. -/
open scoped Classical in
def hDist (g : GammaAction) : ℤ :=
  if h : ∃ u, evalH u = g then FreeGroup.norm h.choose else 0

theorem dist_eval (u : HWord) : hDist (evalH u) = FreeGroup.norm u := by
  have e : ∃ w, evalH w = evalH u := ⟨u,rfl⟩
  rw [hDist,dite_eq_left e,hydra_subgroup_free_ping_pong e.choose_spec]

theorem hydra_metric (n : ℕ) :
    hDist (conjW (leftH 3 ^ n) (leftH 0)) = 2*(hydra3Seq n : ℤ)+1 := by
  have h := hydra_conjugate actionRules n
  change conjW (leftH 3 ^ n) (leftH 0) = conjW _ (leftH 0) at h
  have k : evalH (of 0) = leftH 0 := by simp [evalH,hGate]
  rw [h,← evPositive,← k,← show evalH (conjW (positiveH (hydraPath n)) (of 0)) =
    conjW (evalH (positiveH (hydraPath n))) (evalH (of 0)) by simp [conjW],
    dist_eval,positiveNorm _ (hydraPath_length n).2,(hydraPath_length n).1]
  simp

theorem dist_lipschitz (g : GammaAction) (i : Fin 4) :
    |hDist g - hDist (g*hGate i)| ≤ 1 := by
  have k : hGate i = evalH (of i) := by simp [evalH]
  rw [k]
  by_cases h : ∃ u, evalH u = g
  · obtain ⟨u,rfl⟩ := h
    rw [← map_mul,dist_eval,dist_eval,abs_le]
    have a := norm_mul_le u (of i)
    have b := norm_mul_le (u*of i) (of i)⁻¹
    simp at a b
    omega
  · have e : ¬∃ u, evalH u = g * evalH (of i) := by
      rintro ⟨u,hu⟩
      exact h ⟨u*(of i)⁻¹,by rw [map_mul,map_inv,hu,mul_inv_cancel_right]⟩
    simp [hDist,h,e]

def plain : GammaAction →* Move GammaAction where
  toFun k := ⟨⟨fun g => g*k,fun g => g*k⁻¹,by intro; simp,by intro; simp⟩,fun _ => 0⟩
  map_one' := by apply Move.ext; · ext g; simp
                 rfl
  map_mul' a b := by apply Move.ext; · ext g; simp [mul_assoc]
                     rfl

def spoke : Move GammaAction := ⟨Equiv.refl _,hDist⟩
def Phi_f : FreeGroup HydraGen →* Move GammaAction :=
  lift (Sum.elim (fun i => plain (leftH i.val)) (fun b => if b then spoke else plain thetaPerm))

@[simp] theorem phiHa (i : Fin 4) : Phi_f (ha i) = plain (leftH i.val) := lift_apply_of
@[simp] theorem phiT : Phi_f ht = plain thetaPerm := lift_apply_of
@[simp] theorem phiS : Phi_f hs = spoke := lift_apply_of

private theorem phiBase (r : FreeGroup HydraGen) (h : r ∈ hydraBase) : Phi_f r = 1 := by
  simp only [hydraBase,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl
  · rw [mapComm,commOne,phiT,phiHa,← map_mul,← map_mul]
    exact congrArg plain actionRules.fixed0
  · rw [mapComm,commOne,phiT,phiHa,← map_mul,← map_mul]
    exact congrArg plain actionRules.fixed1
  · simp only [conjW,map_mul,map_inv,phiHa,phiT,inv_inv]
    rw [mul_inv_eq_one]
    simp only [← map_mul,← map_inv]
    apply congrArg plain
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    exact actionRules.second
  · simp only [conjW,map_mul,map_inv,phiHa,phiT,inv_inv]
    rw [mul_inv_eq_one]
    simp only [← map_mul,← map_inv]
    apply congrArg plain
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    exact actionRules.third

private theorem spokeComm (k g : GammaAction) :
    (commW spoke (plain k)).act g = g ∧
    (commW spoke (plain k)).fee g = hDist g - hDist (g*k) := by
  obtain ⟨a,b⟩ := moveComm spoke (plain k) g g rfl
  refine ⟨a,?_⟩
  rw [b]
  change hDist g + 0 - (0 + hDist (g*k)) = _
  simp

theorem hydra_cells_bounded (r : FreeGroup HydraGen) (hr : r ∈ hydra3Relators)
    (g : GammaAction) : (Phi_f r).act g = g ∧ |(Phi_f r).fee g| ≤ 1 := by
  rcases hr with h|⟨i,rfl⟩
  · simp [phiBase r h]
  have h : Phi_f (hLetter ha ht i) = plain (hGate i) := by
    by_cases z : i = 0 <;> simp [hLetter,hGate,z]
  rw [mapComm,phiS,h]
  exact ⟨(spokeComm _ _).1,by rw [(spokeComm ..).2]; exact dist_lipschitz g i⟩

theorem hydra_phi_target (n : ℕ) :
    (Phi_f (hydra3TargetWord n)).fee 1 = -(2*(hydra3Seq n : ℤ)+1) := by
  have k : Phi_f (hydraMiddle n) = plain (conjW (leftH 3 ^ n) (leftH 0)) := by
    simp [hydraMiddle,conjW]
  have z : hDist 1 = 0 := by simpa using dist_eval 1
  rw [hydra3TargetWord,mapComm,phiS,k,(spokeComm ..).2,one_mul,hydra_metric,z,zero_sub]

theorem double_commutator_cochain_area_lb (n : ℕ) {l}
    (h : HomFill hydra3Relators (hydra3TargetWord n) l) :
    2*hydra3Seq n+1 ≤ l.length := by
  have t := gersten_bound (ρ := Phi_f) (fun r hr g => (hydra_cells_bounded r hr g).1)
    (fun r hr g => (hydra_cells_bounded r hr g).2) 1 h
  rw [hydra_phi_target,abs_neg,abs_of_nonneg (by positivity)] at t
  exact_mod_cast t

theorem hydra3_slp_dehn_tower_lb_with_extensions {s : ℕ} (W : Definitions HydraGen s)
    (n : ℕ) (hn : 2 ≤ n) (P : ProofDag (HydraGen ⊕ Fin s) (hydra3ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (hydra3TargetWord n)) :
    hydra3Seq (n-1)+4 ≤ P.proofSize := by
  obtain ⟨Q,e,q,_⟩ := slpDehn_ext_retraction_invariance (R := hydra3Relators) W P
  rw [hP,retract_inl] at e
  obtain ⟨area,b⟩ := proofDag_vanKampen_area_le_two_pow_mulDepth Q
  rw [e] at area
  obtain ⟨l,h,k⟩ := (area.mono b).hom
  have v := (double_commutator_cochain_area_lb n h).trans k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+j = j+1+1 by omega,hydra3Seq] at v
  rw [show 2+j-1 = j+1 by omega]
  have two : 2 ≤ (2:ℕ)^hydra3Seq (j+1) := by
    have t : 0 < (2:ℕ)^hydra3Seq j := by positivity
    exact Nat.le_self_pow (by rw [seqStep]; omega) _
  by_contra! bad
  have u := v.trans (Nat.pow_le_pow_right (by decide)
    (show Q.proofSize - 1 ≤ hydra3Seq (j+1)+2 by omega))
  rw [pow_add] at u
  omega

/-- Killing the extra stable letter gives the base group. -/
abbrev GammaTilde3 := PresentedGroup (insert hs hydraBase)

def gammaH : HWord →* GammaTilde3 :=
  lift fun i => PresentedGroup.mk (insert hs hydraBase) (hLetter ha ht i)

theorem gamma_subgroup_free : Function.Injective gammaH := by
  let f : HydraGen → GammaAction :=
    Sum.elim (fun i => leftH i.val) (fun b => if b then 1 else thetaPerm)
  have h : ∀ r ∈ insert hs hydraBase, lift f r = 1 := by
    rintro r (rfl|hr)
    · simp [hs,f]
    simp only [hydraBase,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · rw [mapComm,commOne]; exact actionRules.fixed0
    · rw [mapComm,commOne]; exact actionRules.fixed1
    · simp only [conjW,map_mul,map_inv,inv_inv]
      rw [mul_inv_eq_one,mul_assoc,inv_mul_eq_iff_eq_mul]
      exact actionRules.second
    · simp only [conjW,map_mul,map_inv,inv_inv]
      rw [mul_inv_eq_one,mul_assoc,inv_mul_eq_iff_eq_mul]
      exact actionRules.third
  let ρ := PresentedGroup.toGroup h
  have e : ρ.comp gammaH = evalH := by
    ext i : 1
    rw [MonoidHom.comp_apply,gammaH,lift_apply_of]
    change lift f (hLetter ha ht i) = evalH (of i)
    by_cases t : i = 0 <;> simp [t,f,hLetter,hGate,ha,ht,evalH]
  intro x y t
  apply hydra_subgroup_free_ping_pong
  rw [← e,MonoidHom.comp_apply,MonoidHom.comp_apply,t]

theorem hydra_proof_exists {s : ℕ} (W : Definitions HydraGen s) (n : ℕ) :
    ∃ P : ProofDag (HydraGen ⊕ Fin s) (hydra3ExtRelators W),
      P.evalProof = FreeGroup.map Sum.inl (hydra3TargetWord n) :=
  extension_proof_exists W _ (hydra3_identity n)

private def midList (n : ℕ) (b : Bool) : List (HydraGen × Bool) :=
  List.replicate n (.inl 3,true) ++ (.inl 0,b) :: List.replicate n (.inl 3,false)

private theorem midRed (n : ℕ) (b : Bool) : IsReduced (midList n b) := by
  apply List.IsChain.append (List.isChain_replicate_of_rel _ (fun _ => rfl))
  · apply List.IsChain.cons (List.isChain_replicate_of_rel _ (fun _ => rfl))
    intro x hx he
    have m := List.mem_of_mem_head? hx
    simp at m
    rw [m.2] at he
    simp at he
  · intro x hx y hy he
    have m := List.mem_of_mem_getLast? hx
    simp at m
    cases hy
    rw [m.2] at he
    simp at he

private theorem midOutside (n : ℕ) (b : Bool) (x : HydraGen × Bool) (h : x ∈ midList n b) :
    x.1 ≠ Sum.inr true := by
  simp [midList] at h
  rcases h with ⟨_,rfl⟩|rfl|⟨_,rfl⟩ <;> simp

theorem hydra_word_length (n : ℕ) : FreeGroup.norm (hydra3TargetWord n) = 4*n+4 := by
  let l := (Sum.inr true,true)::(midList n true ++ (Sum.inr true,false)::midList n false)
  have r : IsReduced l := by
    refine List.IsChain.cons ?_ ?_
    swap
    · intro x hx h
      cases n <;> simp [midList,List.replicate_succ] at hx <;> subst x <;> contradiction
    apply List.IsChain.append (midRed n _)
    · apply List.IsChain.cons (midRed n _)
      intro x hx e
      exact (midOutside _ _ _ (List.mem_of_mem_head? hx) e.symm).elim
    · intro x hx y hy e
      cases hy
      exact (midOutside _ _ _ (List.mem_of_mem_getLast? hx) e).elim
  have e : mk (midList n true) = hydraMiddle n := by
    unfold midList hydraMiddle conjW ha
    rw [← mul_mk,consP,← mk_toWord (x := of (Sum.inl (3 : Fin 4) : HydraGen)^n),
      toWord_of_pow]
    simp [mul_assoc,FreeGroup.invRev]
  have u : midList n false = invRev (midList n true) := by simp [midList,invRev]
  have k : mk l = hydra3TargetWord n := by
    dsimp only [l]
    rw [consP,← mul_mk,consN,u,show mk (invRev (midList n true)) =
      (mk (midList n true))⁻¹ from rfl,e]
    simp [hydra3TargetWord,hs,commW,conjW,mul_assoc]
  rw [← k,FreeGroup.norm,toWord_mk,r.reduce_eq]
  simp [l,midList]; omega

end
end RhoFloor.Track56
