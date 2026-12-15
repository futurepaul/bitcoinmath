module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace RhoFloor.Track71

variable {α β : Type} (C : α → β) (D : β → α)

theorem rwphp_of_pwpp {y₁ y₂ : β} (hne : y₁ ≠ y₂) (he : D y₁ = D y₂) :
    ∃ y, (y = y₁ ∨ y = y₂) ∧ C (D y) ≠ y := by
  by_cases h : C (D y₁) = y₁
  · exact ⟨y₂,.inr rfl, by rwa [← he,h]⟩
  · exact ⟨y₁,.inl rfl,h⟩

theorem pwpp_total [Fintype α] [Fintype β] (h : Fintype.card α < Fintype.card β) :
    ∃ y₁ y₂, y₁ ≠ y₂ ∧ D y₁ = D y₂ := Fintype.exists_ne_map_eq_of_card_lt D h

theorem rwphp_total [Fintype α] [Fintype β] (h : Fintype.card α < Fintype.card β) :
    ∃ y, C (D y) ≠ y := by
  obtain ⟨_,_,hn,he⟩ := pwpp_total D h
  obtain ⟨y,_,hy⟩ := rwphp_of_pwpp C D hn he
  exact ⟨y,hy⟩

def PPPAnswer (zero : β) (f : β → β) :=
  (∃ x, f x = zero) ∨ ∃ x y, x ≠ y ∧ f x = f y

theorem ppp_total [Finite β] (zero : β) (f : β → β) : PPPAnswer zero f := by
  by_cases hi : Function.Injective f
  · exact Or.inl (Finite.surjective_of_injective hi zero)
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨x,y,e,h⟩ := hi
    exact Or.inr ⟨x,y,h,e⟩

theorem pwpp_of_ppp (zero : β) (pad : α ↪ {y : β // y ≠ zero})
    (answer : PPPAnswer zero (fun y => (pad (D y)).val)) :
    ∃ x y, x ≠ y ∧ D x = D y := by
  rcases answer with ⟨x,hx⟩|⟨x,y,hn,he⟩
  · exact ((pad (D x)).property hx).elim
  · exact ⟨x,y,hn,pad.injective (Subtype.ext he)⟩

def padSucc {m n : ℕ} [NeZero n] (h : m < n) : Fin m ↪ {y : Fin n // y ≠ 0} := by
  exact ⟨fun x => ⟨⟨x.val+1,by omega⟩,by simp⟩,
    fun x y e => Fin.ext (Nat.succ.inj (congrArg (fun z => z.val.val) e))⟩

theorem rwphp_from_ppp {m n : ℕ} [NeZero n] (h : m < n)
    (encode : Fin m → Fin n) (decode : Fin n → Fin m)
    (answer : PPPAnswer 0 (fun y => (padSucc h (decode y)).val)) :
    ∃ y, encode (decode y) ≠ y := by
  obtain ⟨_,_,hne,he⟩ := pwpp_of_ppp decode 0 (padSucc h) answer
  obtain ⟨y,_,hy⟩ := rwphp_of_pwpp encode decode hne he
  exact ⟨y,hy⟩

theorem empty_iff_rwphp_with_oracle (find : ∀ y ∈ Set.range C, C (D y) = y) (y : β) :
    y ∉ Set.range C ↔ C (D y) ≠ y :=
  ⟨fun hn he => hn ⟨_,he⟩,fun hn hr => hn (find y hr)⟩

abbrev Bits := Fin 4 → Bool

def pred_1ee1 (x : Bits) := ((!x 0 && !x 1) ^^ x 2 ^^ x 3)
def pred_1be4 (x : Bits) := (x 1 ^^ (x 0 && x 1) ^^ (x 0 && x 2) ^^ x 3)
def pred_0359 (x : Bits) :=
  (!x 0 ^^ x 1 ^^ (x 1 && x 2) ^^ (x 0 && x 3) ^^ (x 2 && x 3))
def pred_6aaa (x : Bits) := (x 0 ^^ (x 1 && x 2 && x 3))

def tableIndex (x : Bits) :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat

theorem truth_masks : ∀ x, pred_1ee1 x = Nat.testBit 0x1ee1 (tableIndex x) ∧
    pred_1be4 x = Nat.testBit 0x1be4 (tableIndex x) ∧
    pred_0359 x = Nat.testBit 0x0359 (tableIndex x) ∧
    pred_6aaa x = Nat.testBit 0x6aaa (tableIndex x) := by decide +kernel

def agl (x : Bits) : Bits := ![!x 0, !x 1 ^^ x 2, x 1, x 3]
def aglInv (y : Bits) : Bits := ![!y 0, y 2, !y 1 ^^ y 2, y 3]

def aglIso : Bits ≃ Bits where
  toFun := agl
  invFun := aglInv
  left_inv := by intro x; funext i; fin_cases i <;> simp [aglInv,agl]; cases x 1 <;> cases x 2 <;> rfl
  right_inv := by intro x; funext i; fin_cases i <;> simp [aglInv,agl]; cases x 1 <;> cases x 2 <;> rfl

theorem agl_affine (x y : Bits) :
    agl (fun i => x i ^^ y i) = fun i => agl x i ^^ agl y i ^^ agl (fun _ => false) i := by
  funext i
  fin_cases i <;> simp [agl]; cases x 1 <;> cases y 1 <;> simp

theorem agl_collapse : ∀ x, pred_1ee1 (aglIso x) = pred_1be4 x := by decide +kernel

def linCNF (x : Bits) (y : Bool) : Prop :=
  (x 0 = false ∨ (x 2 ^^ x 3) = y) ∧
  (x 1 = false ∨ (x 2 ^^ x 3) = y) ∧
  ((x 0 ^^ x 1) = true ∨ (x 0 ^^ x 2 ^^ x 3) = !y)

theorem lin_cnf_1ee1 : ∀ x y, pred_1ee1 x = y ↔ linCNF x y := by
  unfold linCNF
  decide +kernel

theorem lin_cnf_1be4 (x : Bits) (y : Bool) : pred_1be4 x = y ↔
    (x 0 = true ∨ (x 1 ^^ x 3) = y) ∧
    ((x 1 ^^ x 2) = true ∨ (x 1 ^^ x 3) = y) ∧
    ((x 0 ^^ x 1 ^^ x 2) = true ∨ (x 0 ^^ x 1 ^^ x 3) = y) := by
  revert x y
  decide +kernel

end RhoFloor.Track71
