module
public import RhoFloor.Frontier.Track104Isolation

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

abbrev Ports (X : Type) := (X → Bit) → Prop
abbrev Calculus := (X : Type) → Ports X → ℕ → (X → ℤ) → Prop

def fresh {X : Type} (p : Ports X) (m : ℕ) : Ports (X × Bits m) :=
  fun f => (∃ g, p g ∧ f = g ∘ Prod.fst) ∨ ∃ i, f = fun x => x.2 i

def alphabet (a : ℤ) : Prop := a = 0 ∨ a = 1 ∨ a = -1

-- Least closure under local tables, disjoint product, and bit summation.
def Rules (C : Calculus) : Prop :=
  (∀ {X : Type} {p : Ports X} {s t : ℕ} {f}, C X p s f → s ≤ t → C X p t f) ∧
  (∀ {X : Type} {p : Ports X} {a b c}, p a → p b → p c →
    ∀ T : Bit → Bit → Bit → ℤ, (∀ i j k, alphabet (T i j k)) →
    C X p 1 (fun x => T (a x) (b x) (c x))) ∧
  (∀ {X : Type} {p : Ports X} {s t : ℕ} {f g}, C X p s f → C X p t g →
    C X p (s+t) (fun x => f x * g x)) ∧
  (∀ {X : Type} {p : Ports X} {m s : ℕ} {f}, C (X × Bits m) (fresh p m) s f →
    C X p (s+(m+1)) (fun x => ∑ w, f (x,w)))

def Net {X : Type} (p : Ports X) (s : ℕ) (f : X → ℤ) : Prop :=
  ∀ C : Calculus, Rules C → C X p s f

variable {X Y : Type} {p : Ports X} {q : Ports Y} {m s t : ℕ} {f g : X → ℤ}

theorem rules_net : Rules (fun _ => Net) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X p s t f h e C r; exact r.1 (h C r) e
  · intro X p a b c ha hb hc T h C r; exact r.2.1 ha hb hc T h
  · intro X p s t f g h k C r; exact r.2.2.1 (h C r) (k C r)
  · intro X p m s f h C r; exact r.2.2.2 (h C r)

def Wiring {X Y : Type} (p : Ports X) (q : Ports Y) (u : Y → X) :=
  ∀ a, p a → q (a ∘ u)

theorem rewire (h : Net p s f) (u : Y → X) (w : Wiring p q u) : Net q s (f ∘ u) := by
  let R : Calculus := fun X p s f =>
    ∀ (Y : Type) (q : Ports Y) (u : Y → X), Wiring p q u → Net q s (f ∘ u)
  suffices Rules R from h R this Y q u w
  refine ⟨?_,?_,?_,?_⟩
  · intro X p s t f h e Y q u w; exact rules_net.1 (h Y q u w) e
  · intro X p a b c ha hb hc T ht Y q u w
    exact rules_net.2.1 (w _ ha) (w _ hb) (w _ hc) T ht
  · intro X p s t f g h k Y q u w
    exact rules_net.2.2.1 (h Y q u w) (k Y q u w)
  · intro X p m s f h Y q u w
    apply rules_net.2.2.2 (f := f ∘ Prod.map u id)
    apply h
    rintro _ (⟨a,ha,rfl⟩|⟨i,rfl⟩)
    · exact .inl ⟨_,w a ha,rfl⟩
    · exact .inr ⟨i,rfl⟩

theorem lift_net (h : Net p s f) : Net (fresh p m) s (f ∘ Prod.fst) :=
  rewire h _ fun a ha => .inl ⟨a,ha,rfl⟩

theorem multiply_all {I : Type} (S : Finset I) (F : I → X → ℤ)
    (unit : ∃ a, p a) (h : ∀ i ∈ S, Net p s (F i)) :
    Net p (#S*s+1) (fun x => ∏ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := unit
    simpa using rules_net.2.1 ha ha ha (fun _ _ _ => 1) (by simp [alphabet])
  | @insert i S hi ih =>
    simpa [prod_insert hi,card_insert_of_notMem hi, add_mul, add_comm,add_left_comm,add_assoc]
      using rules_net.2.2.1 (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

def guardVal (r : Bit) (v : ℤ) := if r = 0 then 1 else v

theorem controlled_table {a b c r : X → Bit} (ha : p a) (hb : p b) (hc : p c) (hr : p r)
    (T : Bit → Bit → Bit → ℤ) (h : ∀ i j k, alphabet (T i j k)) :
    Net p 8 (fun x => guardVal (r x) (T (a x) (b x) (c x))) := by
  let d (k r c : Bit) : Bit := if c = k then r else 0
  have half (k : Bit) :
      Net p 4 (fun x => guardVal (d k (r x) (c x)) (T (a x) (b x) k)) := by
    have w : fresh p 1 (fun x => x.2 0) := .inr ⟨0,rfl⟩
    have pin := rules_net.2.1 (p := fresh p 1) (.inl ⟨r,hr,rfl⟩) (.inl ⟨c,hc,rfl⟩) w
      (fun u v z => if z = d k u v then 1 else 0) (by intros; split <;> simp [alphabet])
    have val := rules_net.2.1 (p := fresh p 1) (.inl ⟨a,ha,rfl⟩) (.inl ⟨b,hb,rfl⟩) w
      (fun u v z => guardVal z (T u v k)) (by intros; unfold guardVal; split; simp [alphabet]; apply h)
    convert rules_net.2.2.2 (rules_net.2.2.1 pin val) using 1
    funext x
    simp only [Function.comp_apply,ite_mul,one_mul,zero_mul]
    rw [sum_eq_single (fun _ : Fin 1 => d k (r x) (c x))]
    · simp
    · intro w _ ne
      rw [ite_eq_right]
      exact fun e => ne (funext fun i => by fin_cases i; exact e)
    · simp
  convert rules_net.2.2.1 (half 0) (half 1) using 1
  funext x
  have bit : ∀ i : Bit, i = 0 ∨ i = 1 := by decide
  rcases bit (c x) with e|e <;> simp [e,d,guardVal]

theorem control (h : Net p s f) {r : X → Bit} (hr : p r) :
    Net p (8*s) (fun x => guardVal (r x) (f x)) := by
  let R : Calculus := fun _ p s f =>
    ∀ r, p r → Net p (8*s) (fun x => guardVal (r x) (f x))
  suffices Rules R from h R this r hr
  refine ⟨?_,?_,?_,?_⟩
  · intro X p s t f h e r hr; exact rules_net.1 (h _ hr) (Nat.mul_le_mul_left _ e)
  · intro X p a b c ha hb hc T ht r hr; exact controlled_table ha hb hc hr T ht
  · intro X p s t f g h k r hr
    rw [mul_add]
    convert rules_net.2.2.1 (h _ hr) (k _ hr) using 1
    funext x; unfold guardVal; split <;> simp
  · intro X p m s f h r hr
    let pin (i : Fin m) (x : X × Bits m) : ℤ :=
      if r x.1 = 0 then if x.2 i = 0 then 1 else 0 else 1
    have a : fresh p m (r ∘ Prod.fst) := .inl ⟨r,hr,rfl⟩
    have pins : Net (fresh p m) (m+1) (fun x => if r x.1 = 0 then if x.2 = 0 then 1 else 0 else 1) := by
      have b := multiply_all univ pin ⟨_,a⟩ (s := 1) (by
        intro i _
        exact rules_net.2.1 a a (.inr ⟨i,rfl⟩) (fun u _ z => if u = 0 then if z = 0 then 1 else 0 else 1)
          (by intros; split_ifs <;> simp [alphabet]))
      convert rules_net.1 b (show #(univ : Finset (Fin m))*1+1 ≤ m+1 by simp) using 1
      funext x
      by_cases e : r x.1 = 0
      · by_cases z : x.2 = 0
        · simp [e,z,pin]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp z
        rw [prod_eq_zero (mem_univ i) (by simp [pin,e,show x.2 i ≠ 0 from hi])]
        simp [z,e]
      · simp [pin,e]
    convert rules_net.1 (rules_net.2.2.2 (rules_net.2.2.1 pins (h _ a))) (by omega :
      m+1 + 8*s + (m+1) ≤ 8*(s+(m+1))) using 1
    funext x
    by_cases e : r x = 0 <;> simp [guardVal,e]

theorem complement_net (h : Net p s f) :
    Net p (8*s+3) (fun x => 1-f x) := by
  have w : fresh p 1 (fun x => x.2 0) := .inr ⟨0,rfl⟩
  have sign := rules_net.2.1 w w w (fun u _ _ => if u = 0 then 1 else -1)
    (by intros; split <;> simp [alphabet])
  convert rules_net.2.2.2 (rules_net.2.2.1 (control (lift_net h) w) sign) using 1
  funext x
  let e : Bits 1 ≃ Bit := ⟨fun v => v 0, fun z _ => z, fun v => funext fun i => by
    fin_cases i; rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e.symm]
  have u : (univ : Finset Bit) = {0,1} := by decide
  simp [e,u,guardVal,sub_eq_add_neg]

theorem sum_bit (F : Bit → ℤ) : (∑ w : Bits 1, F (w 0)) = F 0 + F 1 := by
  let e : Bits 1 ≃ Bit := ⟨fun v => v 0, fun z _ => z, fun v => funext fun i => by
    fin_cases i; rfl, fun _ => rfl⟩
  exact (e.sum_comp F).trans (by rw [show (univ : Finset Bit) = {0,1} by decide]; simp)

theorem affine_test {I : Type} (S : Finset I) (a : I → X → Bit) (ha : ∀ i, p (a i))
    (c : I → Bit) (b : Bit) (u : X → Bit) (hu : p u) :
    Net p (3*#S+1) (fun x => if (∑ i ∈ S, c i*a i x) + b = u x then 1 else 0) := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simpa using rules_net.2.1 hu hu hu (fun z _ _ => if b = z then 1 else 0)
      (by intros; split <;> simp [alphabet])
  | @insert i S hn ih =>
    have w : fresh p 1 (fun x => x.2 0) := .inr ⟨0,rfl⟩
    have smaller := ih (fun j => a j ∘ Prod.fst) (fun j => .inl ⟨_,ha j,rfl⟩) _ w
    have gate := rules_net.2.1 w (.inl ⟨_,ha i,rfl⟩) (.inl ⟨_,hu,rfl⟩)
      (fun v y z => if c i*y + v = z then 1 else 0)
      (by intros; split <;> simp [alphabet])
    convert rules_net.2.2.2 (rules_net.2.2.1 smaller gate) using 1
    · rw [card_insert_of_notMem hn]; omega
    funext x
    simp only [sum_insert hn,Function.comp_apply,add_assoc,ite_mul,one_mul,zero_mul]
    let v := (∑ j ∈ S, c j * a j x) + b
    rw [sum_eq_single (fun _ : Fin 1 => v)]
    · simp [v]
    · intro w _ ne
      rw [ite_eq_right]
      exact fun e => ne (funext fun j => by fin_cases j; exact e.symm)
    · simp

theorem hash_test {k : ℕ} (z : p (fun _ => 0)) (A : Hashes m k) :
    Net (fresh p m) (k*(3*m+1)+1)
      (fun x => if bucket x.2 A = 0 then 1 else 0) := by
  have zero : fresh p m (fun _ => 0) := .inl ⟨_,z,rfl⟩
  have t (i : Fin k) : Net (fresh p m) (3*m+1)
      (fun x => if bucket x.2 A i = 0 then 1 else 0) := by
    convert affine_test univ (fun j x => x.2 j) (fun j => .inr ⟨j,rfl⟩)
      (fun j => A.1 (Pi.single j 1) i) (A.2 i) _ zero using 1
    · simp
    funext x
    have e : (∑ j, x.2 j • (Pi.single j 1 : Bits m)) = x.2 := by
      ext j; simp [Finset.sum_apply,Pi.single_apply]
    have r := congrArg (fun w => A.1 w i) e
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at r
    simp [bucket, mul_comm, r]; congr!
  convert multiply_all univ _ ⟨_,zero⟩ (fun i _ => t i) using 1
  · simp
  funext x
  by_cases e : bucket x.2 A = 0
  · simp [e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (by simp [show bucket x.2 A i ≠ 0 from hi]),ite_eq_right e]

theorem copy_tree (b : Bit) (L : List Bit) :
    (L.foldr (fun c v => (if b = c then 1 else 0 : ℤ)*v) 1 = 1 ↔ ∀ c ∈ L, c = b) ∧
    2*(2*(L.length+2)-3) = 3*L.length + (L.length+2) := by
  refine ⟨?_,by omega⟩
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons,List.forall_mem_cons]
    by_cases e : b = a
    · rw [ite_eq_left e,one_mul,ih]; simp [e]
    · rw [ite_eq_right e,zero_mul]; simp [Ne.symm e]

theorem volume {I : Type} [Fintype I] (n s : ℕ) (d : I → ℕ)
    (occ : ∑ i, d i ≤ 3*s+n) (vars : Fintype.card I ≤ s+n) :
    s + ∑ i, (d i-2 + (2*d i-3) + (if d i ≤ 1 then 3 else 0)) ≤ 13*s+6*n := by
  have h : (∑ i, (d i-2 + (2*d i-3) + (if d i ≤ 1 then 3 else 0))) ≤ ∑ i, (3*d i+3) :=
    sum_le_sum fun i _ => by split <;> omega
  rw [sum_add_distrib (f := fun i => 3*d i),← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  omega

end RhoFloor.Track104
