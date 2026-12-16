module
public import RhoFloor.Frontier.Track107Reuse

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

-- XOR on a repeated operand is the only displaced binary operation.
def marker {a : ℕ} (x : Fin (2^a)) : Record a := (x,x,Bool.xor)

def continuation {a : ℕ} (x : Fin (2^a)) (more : Bool) : Record a :=
  (x,x,fun _ _ => more)

def oracleRows {a : ℕ} (x : Fin (2^a)) (xs : List (Fin (2^a))) :=
  marker x :: xs.zipWith (fun y j => continuation y (decide (j+1 < xs.length))) (List.range xs.length)

theorem mixed_encoding {a : ℕ} (x : Fin (2^a)) (xs : List (Fin (2^a))) :
    (oracleRows x xs).length = xs.length+1 ∧
    (oracleRows x xs).map Prod.fst = x::xs ∧
    (∀ y b, continuation (a := a) y b ≠ marker y) ∧
    (∀ t, (marker x).2.2 t t = false) := by
  refine ⟨by simp [oracleRows],?_,?_,by simp [marker]⟩
  · suffices ∀ (ys : List (Fin (2^a))) (is : List ℕ), ys.length = is.length →
        (ys.zipWith (fun y j => continuation y (decide (j+1 < xs.length))) is).map Prod.fst = ys by
      exact congrArg (List.cons x) (this _ _ (by simp))
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y ys ih =>
      rintro (_|⟨j,js⟩) h
      · simp at h
      exact congrArg (List.cons y) (ih js (by simpa using h))
  intro y b e
  have h := congrArg (fun r : Record a => r.2.2) e
  have h₁ := congrFun (congrFun h false) true
  have h₂ := congrFun (congrFun h false) false
  simp [continuation,marker] at h₁ h₂
  simp_all

variable {A I J P X : Type}

def agrees {V : Type} (eval : A → I → V) (S : Finset I) (a b : A) :=
  ∀ i ∈ S, eval a i = eval b i

-- One absolute decision at a time. The possible yes branch carries a local
-- certificate. If no completion works then no new evaluations are fixed.
theorem force_one {V : Type} (eval : A → I → V) (S : Finset I) (a : A)
    (Q : A → Prop) (t : ℕ)
    (paths : ∀ b, Q b → ∃ C : Finset I, #C ≤ t ∧ ∀ c, agrees eval C b c → Q c) :
    ∃ b T, agrees eval S a b ∧ S ⊆ T ∧ #T ≤ #S+t ∧
      ∀ c, agrees eval T b c → (Q c ↔ Q b) := by
  by_cases yes : ∃ b, agrees eval S a b ∧ Q b
  · obtain ⟨b,hb,q⟩ := yes
    obtain ⟨C,le,ok⟩ := paths b q
    exact ⟨b,S ∪ C,hb,subset_union_left,(card_union_le ..).trans (by omega),
      fun c h => iff_of_true (ok c (fun i hi => h i (mem_union_right _ hi))) q⟩
  push Not at yes
  exact ⟨a,S,fun _ _ => rfl,Subset.rfl,by omega,fun c h =>
    iff_of_false (yes c h) (yes a (fun _ _ => rfl))⟩

theorem force_adaptive {V : Type} (eval : A → I → V) (S : Finset I) (a : A)
    (ask : List Bool → A → Prop) (t : ℕ)
    (paths : ∀ p b, ask p b → ∃ C : Finset I, #C ≤ t ∧ ∀ c, agrees eval C b c → ask p c)
    (q : ℕ) (p : List Bool) :
    let run := Nat.rec (motive := fun _ => List Bool → A → List Bool) (fun l _ => l)
      (fun _ prev l b => prev (decide (ask l b)::l) b)
    ∃ b T, agrees eval S a b ∧ S ⊆ T ∧ #T ≤ #S+q*t ∧
      ∀ c, agrees eval T b c → run q p c = run q p b := by
  intro run
  induction q generalizing S a p with
  | zero => exact ⟨a,S,fun _ _ => rfl,Subset.rfl,by simp,fun _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨b,T,h,sub,bill,stable⟩ := force_one eval S a (ask p) t (paths p)
    obtain ⟨c,U,k,sub',cost,tail⟩ := ih T b (decide (ask p b)::p)
    refine ⟨c,U,fun i hi => (h i hi).trans (k i (sub hi)),sub.trans sub',?_,?_⟩
    · rw [Nat.succ_mul]; omega
    intro d hd
    have fixed := stable d (fun i hi => (k i hi).trans (hd i (sub' hi)))
    change run q (decide (ask p d)::p) d = run q (decide (ask p c)::p) c
    simp only [propext fixed,propext (stable c k)]
    exact tail d hd

theorem fresh_keys [Fintype P] [Fintype J] (bad : Finset (P × X))
    (room : #bad + Fintype.card J < Fintype.card P) :
    ∃ key : J ↪ P, ∀ j x, (key j,x) ∉ bad := by
  let S := (bad.image Prod.fst)ᶜ
  have fit : Fintype.card J ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]
    unfold S
    rw [card_compl]
    have := card_image_le (s := bad) (f := Prod.fst)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  exact ⟨e.trans (Function.Embedding.subtype _),fun j x h =>
    (mem_compl.mp (e j).property) (mem_image_of_mem Prod.fst h)⟩

theorem storage_stage [Fintype J] (r p R : ℕ) (bad : Finset (Fin (2^(r-p)) × X))
    (constrained : #bad ≤ R) (room : R + Fintype.card J < 2^(r-p))
    (old : Fin (2^(r-p)) → X → Bool) (out : J → X → Bool) :
    ∃ (key : J ↪ Fin (2^(r-p))) (new : Fin (2^(r-p)) → X → Bool),
      (∀ i x, (i,x) ∈ bad → new i x = old i x) ∧ ∀ j, new (key j) = out j := by
  obtain ⟨key,free⟩ := fresh_keys (J := J) bad (by rw [Fintype.card_fin]; omega)
  refine ⟨key,Function.extend key out old,?_,fun j => key.injective.extend_apply _ _ _⟩
  intro i x h
  have ne : ¬∃ j, key j = i := by rintro ⟨j,rfl⟩; exact free j x h
  simp [Function.extend,ne]

theorem hidden_message [Fintype A] (frozen : Finset A) (fresh : #frozen < Fintype.card A)
    (y : X → Bool) :
    ∃ msg : X → A → Bool, (∀ x a, a ∈ frozen → msg x a = false) ∧
      ∀ x, (∃ a, msg x a = true) ↔ y x = true := by
  obtain ⟨a,ha⟩ := exists_mem_notMem_of_card_lt_card (s := frozen) (t := univ)
    (by rw [card_univ]; exact fresh)
  refine ⟨fun x b => decide (b = a) && y x,?_,?_⟩
  · intro x b hb
    have ne : b ≠ a := fun e => ha.2 (e ▸ hb)
    simp [ne]
  simp

theorem parallel_separation {b M s : ℕ} (gap : b < M) (U : Tape b → Tape M)
    (printed : Finset (Tape M)) (stored : ∀ z ∈ printed, ∃ c, U c = z)
    (frozen : Finset (Tape (2*s))) (fresh : #frozen < 2^(2*s)) :
    ∃ msg : Fin M → Tape (2*s) → Bool, (∀ i z, z ∈ frozen → msg i z = false) ∧
      ∃ y, y ∉ printed ∧ (¬∃ c, U c = y) ∧ ∀ i, (∃ z, msg i z = true) ↔ y i = true := by
  have h : ¬Function.Surjective U := by
    intro full
    have := Fintype.card_le_of_surjective _ full
    rw [tape_count,tape_count] at this
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) gap).not_ge this
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨msg,hf,ok⟩ := hidden_message frozen (by rw [tape_count]; exact fresh) y
  exact ⟨msg,hf,y,fun e => by obtain ⟨c,k⟩ := stored y e; exact hy c k,by simpa using hy,ok⟩

theorem fixed_constant :
    (∀ j : ℕ, ∃ C, 2+2*j < C) ∧ (¬∀ j : ℕ, 1+2*j < 5) ∧
      (∀ j : ℕ, j < 5 → ∀ n : ℕ, 0 < n → j*n < 5*n) := by
  exact ⟨fun j => ⟨3+2*j,by omega⟩,fun h => by have := h 2; omega,
    fun _ h _ hn => Nat.mul_lt_mul_of_pos_right h hn⟩

end RhoFloor.Track107
