module

public import RhoFloor.Frontier.Track62ToffoliMooreJacobiAndParity
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Ancilla-free synthesis. Borrowed wires are restored on every input.
Commuting two controlled flips with a unique common moved input gives a
three-cycle. Coordinate operations transport this to arbitrary triples. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Equiv Equiv.Perm Finset Frontier.Track38
local notation "X" n:max => (Fin n → Bool)
variable {N : ℕ}

def observe (T : ToffoliAncCircuit N 0) (x : X N) (i : Fin N) :=
  T.wires x (Fin.castAdd 0 i)

/-- A continuation can be appended to every current state of the register. -/
private def Can (f : X N → X N) :=
  ∀ T : ToffoliAncCircuit N 0, ∃ U : ToffoliAncCircuit N 0, ∀ x, observe U x = f (observe T x)

private def gates (N : ℕ) : Submonoid (Perm (X N)) where
  carrier := {p | Can p}
  one_mem' := fun T => ⟨T,fun _ => rfl⟩
  mul_mem' := by
    intro f g hf hg T
    obtain ⟨U,hu⟩ := hg T
    obtain ⟨V,hv⟩ := hf U
    exact ⟨V,fun x => by rw [hv,hu]; rfl⟩

private def generated (N : ℕ) : Subgroup (Perm (X N)) :=
  { gates N with
    inv_mem' := by
      intro p hp
      change p⁻¹ ∈ gates N
      rw [← one_mul p⁻¹, ← pow_one p, ← pow_orderOf_eq_one p, ← pow_sub p (orderOf_pos p)]
      exact (gates N).pow_mem hp _ }

private def toggle (t : Fin N) (x : X N) : X N :=
  fun i => if i = t then !(x i) else x i

private theorem toggle_twice (t : Fin N) (x : X N) : toggle t (toggle t x) = x := by
  funext i; simp [toggle]; split <;> simp

private def active (S : Finset (Fin N)) (x : X N) := ∀ i ∈ S, x i = true

private instance activeDecidable (S : Finset (Fin N)) (x : X N) : Decidable (active S x) := by
  unfold active; infer_instance

private theorem active_toggle {S : Finset (Fin N)} {a : Fin N} (ha : a ∉ S) (x : X N) :
    active S (toggle a x) ↔ active S x := by
  simp only [active,toggle]; grind

private def ctrl (t : Fin N) (S : Finset (Fin N)) (x : X N) :=
  if active S x then toggle t x else x

private theorem ctrl_invol (t : Fin N) (S : Finset (Fin N)) (ht : t ∉ S) :
    Function.Involutive (ctrl t S) := by
  intro x
  by_cases h : active S x <;> simp [ctrl,active_toggle ht,h,toggle_twice]

private theorem can_flip (t : Fin N) : Can (toggle t) := by
  intro T
  refine ⟨.flip T t,fun x => ?_⟩
  funext i
  change (if i = t then !(observe T x i) else observe T x i) = _
  rfl

private theorem can_single (t i : Fin N) (h : t ≠ i) : Can (ctrl t {i}) := by
  intro T
  refine ⟨.cnot T t i h,fun x => ?_⟩
  funext j
  change (if j = t then xor (observe T x j) (observe T x i) else observe T x j) = _
  cases he : observe T x i <;> simp [he,ctrl,active,toggle]

private theorem can_pair (t i j : Fin N) (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j) :
    Can (ctrl t {i,j}) := by
  intro T
  refine ⟨.tof T t i j hi hj hij,fun x => ?_⟩
  funext k
  change (if k = t then xor (observe T x k) (observe T x i && observe T x j)
    else observe T x k) = _
  cases hx : observe T x i <;> cases hy : observe T x j <;> simp [hx,hy,ctrl,active,toggle]

private theorem borrow (t d i : Fin N) (S : Finset (Fin N)) (ht : t ∉ S)
    (hd : d ∉ S) (hdt : d ≠ t) (hit : i ≠ t) (hid : i ≠ d) (x : X N) :
    ctrl t {d,i} (ctrl d S (ctrl t {d,i} (ctrl d S x))) = ctrl t (insert i S) x := by
  have pair (y : X N) : active {d,i} y ↔ y d = true ∧ y i = true := by simp [active]
  have ins : active (insert i S) x ↔ x i = true ∧ active S x := by simp [active]
  have comm (y : X N) : toggle d (toggle t y) = toggle t (toggle d y) := by
    funext k; simp [toggle]; split_ifs <;> grind
  have td (y : X N) : toggle t y d = y d := by simp [toggle,hdt]
  have ti (y : X N) : toggle t y i = y i := by simp [toggle,hit]
  have dd (y : X N) : toggle d y d = !(y d) := by simp [toggle]
  have di (y : X N) : toggle d y i = y i := by simp [toggle,hid]
  by_cases h : active S x <;> cases hx : x i <;> cases hy : x d <;>
    simp [ctrl,pair,ins,active_toggle ht,active_toggle hd,h,hx,hy,td,ti,dd,di,comm,toggle_twice]

private theorem can_control (S : Finset (Fin N)) (t d : Fin N)
    (ht : t ∉ S) (hd : d ∉ S) (hdt : d ≠ t) : Can (ctrl t S) := by
  induction S using Finset.induction_on generalizing t d with
  | empty => rw [show ctrl t ∅ = toggle t by funext x; simp [ctrl,active]]; exact can_flip t
  | @insert i S hi ih =>
    simp only [mem_insert,not_or] at ht hd
    intro T
    have hf := ih d t hd.2 ht.2 hdt.symm
    have hg := can_pair t d i hdt.symm ht.1 hd.1
    obtain ⟨T₁,h₁⟩ := hf T
    obtain ⟨T₂,h₂⟩ := hg T₁
    obtain ⟨T₃,h₃⟩ := hf T₂
    obtain ⟨T₄,h₄⟩ := hg T₃
    exact ⟨T₄,fun x => by rw [h₄,h₃,h₂,h₁,borrow t d i S ht.2 hd.2 hdt (Ne.symm ht.1) (Ne.symm hd.1)]⟩

private def oneBits (N : ℕ) : X N := fun _ => true

private theorem flip_mem (t : Fin N) :
    ∃ p ∈ generated N, ∀ x, p x = toggle t x :=
  ⟨(show Function.Involutive (toggle t) from toggle_twice t).toPerm,can_flip t,fun _ => rfl⟩

private theorem clear_step (t i : Fin N) (ht : t ≠ i) :
    ∃ p ∈ generated N, (∀ x, x i = true → p x = x) ∧
      ∀ x, x i = false → p x = toggle t x := by
  obtain ⟨q,hq,e⟩ := flip_mem t
  let r := (ctrl_invol t {i} (by simp [ht])).toPerm
  have hr : r ∈ generated N := can_single t i ht
  refine ⟨q*r,(generated N).mul_mem hq hr,?_,?_⟩ <;> intro x hx <;>
    rw [Perm.mul_apply,e] <;> change toggle t (ctrl t {i} x) = _ <;>
    simp [ctrl,active,hx,toggle_twice]

private theorem send_to_one (x : X N) :
    ∃ p ∈ generated N, p x = oneBits N := by
  suffices ∀ S : Finset (Fin N), ∃ p ∈ generated N, ∀ i ∈ S, p x i = true by
    obtain ⟨p,hp,h⟩ := this univ
    exact ⟨p,hp,funext fun i => h i (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,(generated N).one_mem,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp,h⟩ := ih
    cases he : p x i
    · obtain ⟨q,hq,e⟩ := flip_mem i
      refine ⟨q*p,(generated N).mul_mem hq hp,fun j hj => ?_⟩
      rw [Perm.mul_apply,e,toggle]
      rcases mem_insert.mp hj with rfl|hj
      · simp [he]
      · simp [show j ≠ i by grind,h j hj]
    · exact ⟨p,hp,by simpa [he] using h⟩

private theorem send_to_neighbor (x : X N) (i : Fin N) (hx : x i = false) :
    ∃ p ∈ generated N, (∀ y : X N, y i = true → p y = y) ∧
      p x = toggle i (oneBits N) := by
  suffices ∀ S : Finset (Fin N), i ∉ S → ∃ p ∈ generated N,
      (∀ y : X N, y i = true → p y = y) ∧ p x i = false ∧ ∀ j ∈ S, p x j = true by
    obtain ⟨p,hp,h,e,f⟩ := this (univ.erase i) (by simp)
    refine ⟨p,hp,h,?_⟩
    funext j
    by_cases hji : j = i
    · simp [hji,e,toggle,oneBits]
    · simp [toggle,oneBits,hji,f j (by simp [hji])]
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1,(generated N).one_mem,fun _ _ => rfl,hx,by simp⟩
  | @insert t S ht ih =>
    intro hi
    simp only [mem_insert,not_or] at hi
    obtain ⟨p,hp,h,e,f⟩ := ih hi.2
    cases he : p x t
    · obtain ⟨q,hq,hq1,hq0⟩ := clear_step t i (Ne.symm hi.1)
      refine ⟨q*p,(generated N).mul_mem hq hp,fun y hy => by rw [Perm.mul_apply,h y hy,hq1 y hy],
        by rw [Perm.mul_apply,hq0 _ e]; simp [toggle,hi.1,e],fun j hj => ?_⟩
      rw [Perm.mul_apply,hq0 _ e,toggle]
      rcases mem_insert.mp hj with rfl|hj
      · simp [he]
      · simp [show j ≠ t by grind,f j hj]
    · exact ⟨p,hp,h,e,by simpa [he] using f⟩

private theorem normalize (x y z : X N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ (p : Perm (X N)) (i j : Fin N), p ∈ generated N ∧ i ≠ j ∧ p x = oneBits N ∧
      p y = toggle i (oneBits N) ∧ p z = toggle j (oneBits N) := by
  obtain ⟨p,hp,e⟩ := send_to_one x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (p.injective.ne hxy)
  rw [e] at hi
  obtain ⟨q,hq,f,g⟩ := send_to_neighbor (p y) i (by unfold oneBits at hi; grind)
  let w := q (p z)
  have wx : w ≠ oneBits N := by
    have t := q.injective.ne (p.injective.ne hxz)
    rw [e,f _ rfl] at t
    exact Ne.symm t
  have wy : w ≠ toggle i (oneBits N) := by
    rw [← g]; exact Ne.symm (q.injective.ne (p.injective.ne hyz))
  have h : ∃ j, i ≠ j ∧ w j = false := by
    by_contra! hn
    cases he : w i
    · apply wy; funext j
      by_cases hj : i = j
      · subst j; simp [he,toggle,oneBits]
      · simp [hn j hj,toggle,oneBits,Ne.symm hj]
    · apply wx; funext j
      by_cases hj : i = j
      · subst j; exact he
      exact Bool.eq_true_of_not_eq_false (hn j hj)
  obtain ⟨j,hij,hj⟩ := h
  obtain ⟨r,hr,hr1,hr0⟩ := send_to_neighbor w j hj
  refine ⟨r*(q*p),i,j,(generated N).mul_mem hr ((generated N).mul_mem hq hp),hij,?_,?_,hr0⟩
  · rw [Perm.mul_apply,Perm.mul_apply,e,f _ rfl,hr1 _ rfl]
  · rw [Perm.mul_apply,Perm.mul_apply,g,hr1 _ (by simp [toggle,oneBits,hij.symm])]

private theorem commutator_cycle {A : Type} [DecidableEq A] (b : A) (f g : Perm A)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hfb : f b ≠ b) (hgb : g b ≠ b)
    (hs : ∀ x, f x ≠ x → g x ≠ x → x = b) :
    swap b (g b) * swap b (f b) = f*g*f*g := by
  have hgf : g (f b) = f b := by
    by_contra h; exact hfb (hs _ (by rw [hf b]; exact hfb.symm) h)
  have hfg : f (g b) = g b := by
    by_contra h; exact hgb (hs _ h (by rw [hg b]; exact hgb.symm))
  have hne : f b ≠ g b := by
    intro e; rw [e,hg b] at hgf; exact hgb hgf.symm
  apply Equiv.ext
  intro x
  simp only [Perm.mul_apply]
  by_cases h : x = b
  · subst x; rw [swap_apply_left,swap_apply_of_ne_of_ne hfb hne,hfg,hg b]
  by_cases h1 : x = f b
  · subst x; rw [swap_apply_right,swap_apply_left,hgf,hf b,hfg]
  by_cases h2 : x = g b
  · subst x; rw [swap_apply_of_ne_of_ne hgb hne.symm,swap_apply_right,hg b,hgf,hf b]
  rw [swap_apply_of_ne_of_ne h h1,swap_apply_of_ne_of_ne h h2]
  by_cases hx : g x = x
  · have e : g (f x) = f x := by
      by_contra h3
      have h4 : f x ≠ x := by intro he; rw [he] at h3; exact h3 hx
      have e := hs (f x) (by rw [hf x]; exact h4.symm) h3
      exact h1 ((hf x).symm.trans (congrArg f e))
    rw [hx,e,hf x]
  · have he : f x = x := by by_contra h3; exact h (hs x h3 hx)
    have e : f (g x) = g x := by
      by_contra h3
      have e := hs (g x) h3 (by rw [hg x]; exact Ne.symm hx)
      exact h2 ((hg x).symm.trans (congrArg g e))
    rw [e,hg x,he]

private theorem local_flip (i d : Fin N) (hi : i ≠ d) :
    ∃ f ∈ generated N, Function.Involutive f ∧ f (oneBits N) = toggle i (oneBits N) ∧
      ∀ x, f x ≠ x → ∀ j, j ≠ i → j ≠ d → x j = true := by
  let S := (univ.erase i).erase d
  have ht : i ∉ S := by simp [S]
  have hd : d ∉ S := by simp [S]
  have hf := ctrl_invol i S ht
  refine ⟨hf.toPerm,can_control _ _ d ht hd hi.symm,hf,?_,?_⟩
  · change ctrl i S (oneBits N) = _
    simp [ctrl,active,oneBits]
  · intro x he j hj h
    by_cases ha : active S x
    · exact ha j (by simp [S,hj,h])
    exact False.elim (he (show ctrl i S x = x by simp [ctrl,ha]))

private theorem star (hn : 4 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    swap (oneBits N) (toggle i (oneBits N)) * swap (oneBits N) (toggle j (oneBits N))
      ∈ generated N := by
  have extra (S : Finset (Fin N)) (hs : S.card ≤ 3) : ∃ k, k ∉ S := by
    by_contra! h
    have hh := card_le_card (show univ ⊆ S from fun k _ => h k)
    simp at hh; omega
  obtain ⟨k,hk⟩ := extra {i,j} (by have := card_insert_le i {j}; simp at this; omega)
  obtain ⟨l,hl⟩ := extra {k,i,j} (by
    have h := card_insert_le k {i,j}
    rw [card_pair hij] at h
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hk hl
  obtain ⟨f,hf,ef,af,sf⟩ := local_flip j l (Ne.symm hl.2.2)
  obtain ⟨g,hg,eg,ag,sg⟩ := local_flip i k (Ne.symm hk.1)
  have h (t : Fin N) : toggle t (oneBits N) ≠ oneBits N :=
    fun e => by simpa [toggle,oneBits] using congrFun e t
  rw [← ag,← af,commutator_cycle _ _ _ ef eg (af ▸ h j) (ag ▸ h i) (by
    intro x hx hy
    funext r
    by_cases h1 : r = j ∨ r = l
    · exact sg _ hy _ (by grind) (by grind)
    exact sf _ hx _ (by grind) (by grind))]
  exact (generated N).mul_mem ((generated N).mul_mem ((generated N).mul_mem hf hg) hf) hg

theorem even_permutation_ancillaFree (hn : 4 ≤ N) (p : Perm (X N)) (hp : p.sign = 1) :
    ∃ T : ToffoliAncCircuit N 0, T.computes p := by
  have hle : alternatingGroup (X N) ≤ generated N := by
    rw [← closure_three_cycles_eq_alternating,Subgroup.closure_le]
    intro σ hσ
    change IsThreeCycle σ at hσ
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < σ.support.card by rw [hσ.card_support]; decide)
    have hd := hσ.nodup_iff_mem_support.mpr hx
    simp at hd
    obtain ⟨q,i,j,hq,hij,e,f,g⟩ :=
      normalize (σ x) x (σ (σ x)) (Ne.symm hd.1.1) (σ.injective.ne hd.2) hd.1.2
    have h := star hn i j hij
    rw [← f,← g,← e,swap_apply_apply,swap_apply_apply] at h
    rw [(hσ.eq_swap_mul_swap_iff_mem_support).mpr hx,swap_comm x (σ x)]
    have he := (generated N).mul_mem ((generated N).mul_mem ((generated N).inv_mem hq) h) hq
    simpa [mul_assoc] using he
  have hh : Can p := hle (mem_alternatingGroup.mpr hp)
  obtain ⟨T,hT⟩ := hh .start
  have e (x : X N) : observe .start x = x := by
    funext i; simp [observe,ToffoliAncCircuit.wires]
  exact ⟨T,fun x i => congrFun ((hT x).trans (congrArg p (e x))) i⟩

private theorem ctrl_even (hn : 4 ≤ N) (t : Fin N) (S : Finset (Fin N)) (ht : t ∉ S)
    (hs : S.card ≤ 2) : (ctrl_invol t S ht).toPerm.sign = 1 := by
  obtain ⟨d,hd⟩ : ∃ d, d ∉ insert t S := by
    by_contra! h
    have := card_le_card (show univ ⊆ insert t S from fun i _ => h i)
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem ht] at this
    omega
  simp only [mem_insert,not_or] at hd
  let f := (show Function.Involutive (toggle d) from toggle_twice d).toPerm
  let g := (ctrl_invol t (insert d S) (by simp [ht,Ne.symm hd.1])).toPerm
  have he : (ctrl_invol t S ht).toPerm = f*g*f*g := by
    ext x : 1
    change ctrl t S x = toggle d (ctrl t (insert d S) (toggle d (ctrl t (insert d S) x)))
    have ins (y : X N) : active (insert d S) y ↔ y d = true ∧ active S y := by simp [active]
    have comm (y : X N) : toggle d (toggle t y) = toggle t (toggle d y) := by
      funext k; simp [toggle]; split_ifs <;> grind
    have td (y : X N) : toggle t y d = y d := by simp [toggle,hd.1]
    have dd (y : X N) : toggle d y d = !(y d) := by simp [toggle]
    by_cases h : active S x <;> cases hx : x d <;>
      simp [ctrl,ins,active_toggle ht,active_toggle hd.2,h,hx,td,dd,comm,toggle_twice]
  rw [he,mul_assoc (f*g),map_mul]
  rcases Int.units_eq_one_or (f*g).sign with h|h <;> simp [h]

/-- On four or more wires every legal gate has even sign. -/
theorem ancillaFree_even (hn : 4 ≤ N) (T : ToffoliAncCircuit N 0) :
    ∃ p : Perm (X N), p.sign = 1 ∧ T.computes p := by
  induction T with
  | start =>
    refine ⟨1,by simp,?_⟩
    intro x i; simp [ToffoliAncCircuit.wires]
  | flip p t ih =>
    obtain ⟨q,hq,h⟩ := ih
    have ht : t ∉ (∅ : Finset (Fin N)) := by simp
    refine ⟨(ctrl_invol t ∅ ht).toPerm*q,by rw [map_mul,ctrl_even hn _ _ ht (by simp),hq,one_mul],?_⟩
    intro x i
    change (if i = t then !(observe p x i) else observe p x i) = ctrl t ∅ (q x) i
    rw [show observe p x = q x from funext (h x)]
    simp [ctrl,active,toggle]
  | cnot p t i hi ih =>
    obtain ⟨q,hq,h⟩ := ih
    have ht : t ∉ ({i} : Finset (Fin N)) := by simp [hi]
    refine ⟨(ctrl_invol t {i} ht).toPerm*q,by rw [map_mul,ctrl_even hn _ _ ht (by simp),hq,one_mul],?_⟩
    intro x j
    change (if j = t then xor (observe p x j) (observe p x i) else observe p x j) =
      ctrl t {i} (q x) j
    rw [show observe p x = q x from funext (h x)]
    cases e : q x i <;> simp [ctrl,active,toggle,e]
  | tof p t i j hi hj hij ih =>
    obtain ⟨q,hq,h⟩ := ih
    have ht : t ∉ ({i,j} : Finset (Fin N)) := by simp [hi,hj]
    have hs : ({i,j} : Finset (Fin N)).card ≤ 2 := (card_pair hij).le
    refine ⟨(ctrl_invol t {i,j} ht).toPerm*q,by rw [map_mul,ctrl_even hn _ _ ht hs,hq,one_mul],?_⟩
    intro x k
    change (if k = t then xor (observe p x k) (observe p x i && observe p x j)
      else observe p x k) = ctrl t {i,j} (q x) k
    rw [show observe p x = q x from funext (h x)]
    cases e : q x i <;> cases f : q x j <;> simp [ctrl,active,toggle,e,f]

private def restrictOne : ToffoliAncCircuit (N+1) 0 → ToffoliAncCircuit N 1
  | .start => .start
  | .flip p t => .flip (restrictOne p) t
  | .cnot p t i h => .cnot (restrictOne p) t i h
  | .tof p t i j h k l => .tof (restrictOne p) t i j h k l

private theorem restrict_eq (T : ToffoliAncCircuit (N+1) 0) (x : X N) :
    (restrictOne T).wires x = observe T (Fin.snoc x false) := by
  unfold observe
  induction T with
  | start =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [restrictOne,ToffoliAncCircuit.wires]
    · exact Fin.snoc_last _ _
    · exact (Fin.snoc_castSucc (α := fun _ : Fin (N+1) => Bool) false x j).symm
  | _ =>
    rename_i ih
    funext i
    simp only [restrictOne,ToffoliAncCircuit.wires,ih]
    rfl

/-- Extending a permutation identically on both ancilla slices squares
its sign. The resulting implementation also restores the spare bit. -/
theorem permutation_oneAncilla (hn : 3 ≤ N) (p : Perm (X N)) :
    ∃ T : ToffoliAncCircuit N 1, T.computes p ∧ ∀ x, T.wires x (Fin.last N) = false := by
  let e := Fin.snocEquiv (fun _ : Fin (N+1) => Bool)
  let q : Perm (X (N+1)) := e.permCongr (prodCongrRight fun _ : Bool => p)
  have hq : q.sign = 1 := by
    unfold q
    rw [sign_permCongr,sign_prodCongrRight,Fintype.prod_bool]
    rcases Int.units_eq_one_or p.sign with h|h <;> simp [h]
  obtain ⟨T,hT⟩ := even_permutation_ancillaFree (N := N+1) (by omega) q hq
  have h (x : X N) : (restrictOne T).wires x = Fin.snoc (p x) false := by
    rw [restrict_eq, show observe T (Fin.snoc x false) = q (Fin.snoc x false)
      from funext (hT _)]
    change q (e (false,x)) = e (false,p x)
    unfold q
    rw [permCongr_apply,e.symm_apply_apply]
    rfl
  refine ⟨restrictOne T,?_,fun x => by rw [h]; simp⟩
  intro x i
  rw [h]
  exact Fin.snoc_castSucc _ _ _

private def bitEquiv {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin N) (ZMod 2) K) : X N ≃ K := {
    toFun := decode b
    invFun := fun x i => z2ToBool (b.repr x i)
    left_inv := by
      intro x
      funext i
      change z2ToBool (b.equivFun (b.equivFun.symm _) i) = x i
      rw [LinearEquiv.apply_symm_apply,z2ToBool_boolToZ2]
    right_inv := by
      intro x
      apply b.equivFun.injective
      rw [decode,LinearEquiv.apply_symm_apply]
      funext i; exact boolToZ2_z2ToBool _ }

private theorem power_reachable (hn : 3 ≤ N) {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] (b : Module.Basis (Fin N) (ZMod 2) K)
    (e : ℕ) {s : ℤ} (h : PowerSign K e s) :
    ∃ T : ToffoliAncCircuit N 1, T.computes (powerPermBool b e) := by
  obtain ⟨p,hp,_⟩ := h
  obtain ⟨T,hT,_⟩ := permutation_oneAncilla hn ((bitEquiv b).symm.permCongr p)
  refine ⟨T,fun x i => ?_⟩
  rw [hT,permCongr_apply,hp]
  rfl

theorem gf2n_inv_and_cube_reachable (hn : 3 ≤ N)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] (hc : Fintype.card K = 2^N)
    (b : Module.Basis (Fin N) (ZMod 2) K) :
    (∃ T : ToffoliAncCircuit N 1, T.computes (powerPermBool b (2^N-2))) ∧
    (Odd N → ∃ T : ToffoliAncCircuit N 1, T.computes (powerPermBool b 3)) := by
  classical
  exact ⟨power_reachable hn b _ (gf2n_inversion_sign (by omega) hc).1,
    fun ho => power_reachable hn b _ (gf2n_powerPerm_sign_jacobi hn ho hc).2.1.1⟩

private theorem odd_impossible (hn : 4 ≤ N) {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] (b : Module.Basis (Fin N) (ZMod 2) K)
    (e : ℕ) (h : PowerSign K e (-1)) (T : ToffoliAncCircuit N 0) :
    ¬ T.computes (powerPermBool b e) := by
  intro ht
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,h⟩ := ancillaFree_even hn T
  have he : q = (bitEquiv b).symm.permCongr p := by
    ext x i
    rw [← h x i,ht,permCongr_apply,hp]
    rfl
  rw [he,sign_permCongr] at hq
  rw [hq] at hs
  norm_num at hs

theorem gf2n_inv_and_cube_no_ancillaFree (hn : 4 ≤ N)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] (hc : Fintype.card K = 2^N)
    (b : Module.Basis (Fin N) (ZMod 2) K) (T : ToffoliAncCircuit N 0) :
    (¬ T.computes (powerPermBool b (2^N-2))) ∧ (Odd N → ¬ T.computes (powerPermBool b 3)) := by
  classical
  exact ⟨odd_impossible hn b _ (gf2n_inversion_sign (by omega) hc).1 T,
    fun ho => odd_impossible hn b _ (gf2n_powerPerm_sign_jacobi (by omega) ho hc).2.1.1 T⟩

theorem gf2n_x_m4_ancillaFree (hn : 5 ≤ N) (ho : Odd N)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] (hc : Fintype.card K = 2^N)
    (b : Module.Basis (Fin N) (ZMod 2) K) :
    ∃ T : ToffoliAncCircuit N 0, T.computes (powerPermBool b (2^N-4)) ∧
      2*N-3 ≤ T.toffoliCount := by
  classical
  obtain ⟨p,hp,hs⟩ := (gf2n_powerPerm_sign_jacobi (by omega) ho hc).2.2.1
  let e := bitEquiv b
  obtain ⟨T,hT⟩ := even_permutation_ancillaFree (by omega : 4 ≤ N) (e.symm.permCongr p)
    (by rw [sign_permCongr]; exact Units.ext hs)
  have ht : T.computes (powerPermBool b (2^N-4)) := by
    intro x i
    rw [hT, permCongr_apply, hp]
    rfl
  exact ⟨T,ht,gf2n_x_m4_toffoli_ge_2N_sub_3 hn ho hc b T ht⟩

end RhoFloor.Track62
