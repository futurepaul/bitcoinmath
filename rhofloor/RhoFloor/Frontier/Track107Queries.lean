module
public import RhoFloor.Frontier.Track104Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

def prefixOK {D Y : Type} (U : D → Y) (f : ℕ → Y) (L k : ℕ) :=
  k ≤ L ∧ ∀ i < k, ∃ d, U d = f i

theorem prefix_np {D Y : Type} (U : D → Y) (f : ℕ → Y) (L k : ℕ) :
    prefixOK U f L k ↔ k ≤ L ∧ ∃ w : Fin k → D, ∀ i, U (w i) = f i.val := by
  constructor
  · rintro ⟨le,h⟩
    choose w hw using fun i : Fin k => h i.val i.isLt
    exact ⟨le,w,hw⟩
  rintro ⟨le,w,h⟩
  exact ⟨le,fun i hi => ⟨_,h ⟨i,hi⟩⟩⟩

theorem prefix_mono {D Y : Type} (U : D → Y) (f : ℕ → Y) (L : ℕ) :
    Antitone (prefixOK U f L) := by
  intro i j ij h
  exact ⟨ij.trans h.1,fun a ha => h.2 a (ha.trans_le ij)⟩

def bisect (ask : ℕ → Prop) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo _ => lo)
    (fun _ prev lo hi => let m := (lo+hi)/2
                         if ask m then prev m hi else prev lo m)

theorem bisect_spec (ask : ℕ → Prop) (q lo hi : ℕ) (left : ask lo) (right : ¬ask hi)
    (room : hi ≤ lo+2^q) (lt : lo < hi) :
    let j := bisect ask q lo hi
    lo ≤ j ∧ j < hi ∧ ask j ∧ ¬ask (j+1) := by
  induction q generalizing lo hi with
  | zero =>
    have e : hi = lo+1 := by simp only [pow_zero] at room; omega
    exact ⟨le_rfl,lt,left,e ▸ right⟩
  | succ q ih =>
    rw [pow_succ] at room
    by_cases h : lo+1 = hi
    · have eq (n : ℕ) : bisect ask n lo hi = lo := by
        induction n with
        | zero => rfl
        | succ n hyp =>
          change (if ask ((lo+hi)/2) then bisect ask n ((lo+hi)/2) hi else _) = _
          rw [show (lo+hi)/2 = lo by omega,ite_eq_left left,hyp]
      exact ⟨(eq _).ge,(eq _).trans_lt lt,by rw [eq]; exact left,by rw [eq,h]; exact right⟩
    change let j := if ask ((lo+hi)/2) then bisect ask q ((lo+hi)/2) hi
      else bisect ask q lo ((lo+hi)/2)
           lo ≤ j ∧ j < hi ∧ ask j ∧ ¬ask (j+1)
    split
    · rename_i y
      obtain ⟨a,b,c,d⟩ := ih _ hi y right (by omega) (by omega)
      exact ⟨by omega,b,c,d⟩
    · rename_i n
      obtain ⟨a,b,c,d⟩ := ih lo _ left n (by omega) (by omega)
      exact ⟨a,by omega,c,d⟩

theorem sentinel {D Y : Type} (U : D → Y) (f : ℕ → Y) (L : ℕ) :
    let j := bisect (prefixOK U f L) (Nat.clog 2 (L+1)) 0 (L+1)
    (∀ i < j, ∃ d, U d = f i) ∧ (j = L ∨ (j < L ∧ ¬∃ d, U d = f j)) := by
  intro j
  have spec := bisect_spec (prefixOK U f L) (Nat.clog 2 (L+1)) 0 (L+1)
    ⟨by omega,by simp⟩ (fun h => by have := h.1; omega)
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (L+1)) (by omega)
  obtain ⟨_,_,⟨b,p⟩,no⟩ := spec
  refine ⟨p,or_iff_not_imp_left.mpr fun ne => ⟨lt_of_le_of_ne b ne,fun h => no ⟨?_,?_⟩⟩⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_ne b ne)
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
  · exact p _ h'
  exact h

abbrev Tape (q : ℕ) := Fin q → Bool

theorem tape_count (q : ℕ) : Fintype.card (Tape q) = 2^q := by simp [Tape]

-- A computation is recorded by its total clocked replay and binary questions.
-- The question on step i sees only the preceding prefix.
def consistent {q : ℕ} (ask : Fin q → Tape q → Prop) (a : Tape q) :=
  ∀ i, a i = true ↔ ask i (fun j => if j < i then a j else false)

theorem enumerate_answers {Y : Type} {q : ℕ} (out : Tape q → Y) (a : Tape q) :
    out a ∈ univ.image out ∧ #(univ.image out) ≤ 2^q :=
  ⟨mem_image_of_mem out (mem_univ a),card_image_le.trans (by rw [card_univ,tape_count])⟩

theorem transcript_order {q : ℕ} (ask : Fin q → Tape q → Prop) (a b : Tape q)
    (trueTape : consistent ask a)
    (verified : ∀ i, b i = true → ask i (fun j => if j < i then b j else false))
    (ne : a ≠ b) :
    ∃ i, (∀ j < i, a j = b j) ∧ a i = true ∧ b i = false := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨i,hi,first⟩ := exists_min_image (univ.filter fun i => a i ≠ b i) id
    ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
  have same (j) (lt : j < i) : a j = b j := by
    by_contra h
    exact lt.not_ge (first j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have eq : (fun j => if j < i then a j else false) = (fun j => if j < i then b j else false) := by
    funext j; split <;> first | rfl | exact same _ ‹_›
  have diff := (mem_filter.mp hi).2
  have no : b i ≠ true := fun h => diff (((trueTape i).mpr (eq.symm ▸ verified i h)).trans h.symm)
  exact ⟨i,same,by cases e : a i <;> cases f : b i <;> simp_all,by simp_all⟩

-- One uniform E-clock interpreter, conditional on n. All indices have the same
-- length after padding. The adaptive interface can use any witnessed questions.
abbrev Replay (Y : ℕ → Type) (c : ℕ) := ∀ n, Tape (c*n) → Y n

def often (P : ℕ → Prop) := ∀ m, ∃ n ≥ m, P n

def lowerHalf {q : ℕ} {D Y : Type} (U : D → Y) (f : Tape q → Y) (i : Fin q) (a : Tape q) :=
  ∀ b : Tape q, (∀ j < i, b j = a j) → b i = false → ∃ d, U d = f b

theorem first_hole {q : ℕ} {D Y : Type} (U : D → Y) (f : Tape q → Y)
    (hit : ∃ p, ¬∃ d, U d = f p) :
    ∃ a, consistent (lowerHalf U f) a ∧ ¬∃ d, U d = f a := by
  obtain ⟨p,hp⟩ := hit
  obtain ⟨a,ha,least⟩ := exists_min_image (univ.filter fun t => ¬∃ d, U d = f t)
    toLex ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have miss := (mem_filter.mp ha).2
  refine ⟨a,fun i => ⟨?_,?_⟩,miss⟩
  · intro yes b pre bit
    by_contra no
    apply (least b (mem_filter.mpr ⟨mem_univ _,no⟩)).not_gt
    exact ⟨i,fun j lt => (pre j lt).trans (ite_eq_left lt),by change b i < a i; rw [bit,yes]; decide⟩
  intro h
  cases e : a i
  · exact (miss (h a (fun _ lt => (ite_eq_left lt).symm) e)).elim
  rfl

theorem four_way {Y D : ℕ → Type} (U : ∀ n, D n → Y n)
    (clock : ∀ c, Replay Y c → Prop)
    (questions : ∀ c, (∀ n, Fin (c*n) → Tape (c*n) → Prop) → Prop)
    (prefixInNP : ∀ c f, clock c f → questions c (fun n => lowerHalf (U n) (f n))) :
    let hard := fun n y => ¬∃ d, U n d = y
    let lists := ∃ c f, clock c f ∧ often fun n => ∃ y ∈ univ.image (f n), hard n y
    let adaptive := ∃ c f, clock c f ∧ ∃ ask, questions c ask ∧
      often fun n => ∃ a, consistent (ask n) a ∧ hard n (f n a)
    let programs := ∃ c f, clock c f ∧ often fun n => ∃ p, hard n (f n p)
    let hsg := ∃ c f, clock c f ∧ often fun n => ¬∀ seed, ¬hard n (f n seed)
    (lists ↔ adaptive) ∧ (adaptive ↔ programs) ∧ (programs ↔ hsg) := by
  intro hard lists adaptive programs hsg
  have lp : lists ↔ programs := by simp [lists,programs,mem_image]
  have ap : adaptive ↔ programs := by
    constructor
    · rintro ⟨c,f,h,ask,_,ok⟩
      refine ⟨c,f,h,fun m => ?_⟩
      obtain ⟨n,hn,a,_,ha⟩ := ok m
      exact ⟨n,hn,a,ha⟩
    rintro ⟨c,f,h,ok⟩
    refine ⟨c,f,h,_,prefixInNP c f h,fun m => ?_⟩
    obtain ⟨n,hn,e⟩ := ok m
    exact ⟨n,hn,first_hole _ _ e⟩
  exact ⟨lp.trans ap.symm,ap,by simp [programs,hsg]⟩

theorem prefix_obstruction :
    let image : Finset ℕ := {0,1,2}
    (∃ x ∈ image, x / 2 = 0) ∧ (∃ x ∈ image, x / 2 = 1) ∧
    (∀ x : Fin 8, x.val / 2 = 0 → x.val ∈ image) ∧ 3 ∉ image ∧ 3 / 2 = (1:ℕ) ∧
    (∀ x ∈ ({0,1,4} : Finset ℕ), x / 2 ≠ 1) := by decide

theorem lower_half_certificate {q : ℕ} {D Y : Type} [Nonempty D]
    (U : D → Y) (f : Tape q → Y) (i : Fin q) (a : Tape q) :
    lowerHalf U f i a ↔ ∃ w : Tape q → D,
      ∀ b, (∀ j < i, b j = a j) → b i = false → U (w b) = f b := by
  constructor
  · intro h
    have e (b : Tape q) : ∃ d, (∀ j < i, b j = a j) → b i = false → U d = f b := by
      by_cases k : (∀ j < i, b j = a j) ∧ b i = false
      · obtain ⟨d,hd⟩ := h b k.1 k.2
        exact ⟨d,fun _ _ => hd⟩
      exact ⟨Classical.arbitrary D,fun p q' => (k ⟨p,q'⟩).elim⟩
    choose w hw using e
    exact ⟨w,hw⟩
  rintro ⟨w,ok⟩
  exact fun b p e => ⟨_,ok b p e⟩

theorem four_way_witness :
    let U := fun (_ : ℕ) (_ : Unit) => false
    let f : Replay (fun _ => Bool) 1 := fun n a => decide (∀ i : Fin (1*n), a i = true)
    often (fun n => ∃ a, consistent (lowerHalf (U n) (f n)) a ∧ ¬∃ d, U n d = f n a) := by
  intro U f m
  exact ⟨m,le_rfl,first_hole _ _ ⟨fun _ => true,by simp [U,f]⟩⟩

end RhoFloor.Track107
