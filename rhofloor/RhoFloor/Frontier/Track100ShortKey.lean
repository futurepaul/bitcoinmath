module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

def preliminary (d : ℕ) := 64*(d+1)

def shortLength (N A d Q : ℕ) :=
  let H := preliminary d
  let l := max (128*A) (4096*N^2)
  Q*(2*l+2*H*(H+1))

def cutoff (A N : ℕ) := (16*A+N-1)/N

/-- A chronological prefix including a possible partial layer. -/
def recordPrefix {X : Type} (A N : ℕ) (layers : List (List X)) :=
  layers.flatten.take (cutoff A N)

theorem middle_cut {X : Type} (A N : ℕ) (layers : List (List X)) (hn : 0 < N)
    (many : cutoff A N ≤ layers.flatten.length) :
    (recordPrefix A N layers).length = cutoff A N ∧
    16*A ≤ cutoff A N * N ∧ cutoff A N * N < 16*A+N ∧
    ∀ j < cutoff A N, (recordPrefix A N layers)[j]? = layers.flatten[j]? := by
  refine ⟨by simp only [recordPrefix,List.length_take,min_eq_left many],?_,?_,?_⟩
  · have e := Nat.mod_add_div (16*A+N-1) N
    have r := Nat.mod_lt (16*A+N-1) hn
    rw [mul_comm (cutoff A N)]
    unfold cutoff
    omega
  · have e := Nat.div_mul_le_self (16*A+N-1) N
    unfold cutoff
    omega
  intro j hj
  simp [recordPrefix,hj]

theorem legal_preliminary (A d l : ℕ) (layers : preliminary d+1 ≤ A)
    (space : 128*A ≤ l) :
    Odd (preliminary d + 1) ∧ 2*preliminary d ≤ l ∧
    ∃ f : Fin (preliminary d+1) ↪ Fin A, ∀ i, (f i).val = i.val := by
  refine ⟨⟨32*(d+1),by unfold preliminary; ring⟩,by omega,Fin.castLEEmb layers,fun _ => rfl⟩

theorem short_scale (A N d Q : ℕ) (large : N^2 ≤ A)
    (logCost : preliminary d*(preliminary d+1) ≤ A) (qlo : N ≤ 2*Q) (qhi : Q ≤ 4*N) :
    128*A*N ≤ shortLength N A d Q ∧ shortLength N A d Q ≤ 32776*A*N := by
  let l := max (128*A) (4096*N^2)
  have lo : 128*A ≤ l := le_max_left ..
  have hi : l ≤ 4096*A := max_le (by omega) (by omega)
  have bound : 2*l+2*preliminary d*(preliminary d+1) ≤ 8194*A := by nlinarith
  unfold shortLength
  change _ ≤ Q*(2*l+_) ∧ Q*(2*l+_) ≤ _
  constructor
  · have hb := Nat.mul_le_mul qlo (show 256*A ≤ 2*l+2*preliminary d*(preliminary d+1) by omega)
    nlinarith
  · nlinarith [Nat.mul_le_mul qhi bound]

/-- Costs include the embeddings and all syntax. Keep the rounding loss
of one half-bit per record on the middle branch. -/
theorem branch_savings (N A d early middle tail pairs : ℕ) (hn : 4 ≤ N)
    (earlyBill : early ≤ 4*N*(d+1)) (lateBill : tail ≤ 5*A)
    (survive : 7*A ≤ pairs) :
    N*(d+1) + early ≤ preliminary d*(N/2) ∧
    8*A ≤ cutoff A N*(N/2)+cutoff A N ∧
    8*A ≤ (cutoff A N*(N/2)-middle) + middle + cutoff A N ∧
    2*A + tail ≤ pairs := by
  have h0 := (middle_cut A N [List.replicate (cutoff A N) true] (by omega)
    (by simp)).2.1
  have half : N ≤ 2*(N/2)+1 := by omega
  have boost : 8*A ≤ cutoff A N*(N/2)+cutoff A N := by
    nlinarith [Nat.mul_le_mul_left (cutoff A N) half]
  refine ⟨?_,by omega,by omega,by omega⟩
  unfold preliminary
  nlinarith [Nat.mul_le_mul_right (d+1) (show 5*N ≤ 64*(N/2) by omega)]

theorem net_minimum (N A d early middle tail pairs : ℕ) (hn : 4 ≤ N)
    (earlyBill : early ≤ 4*N*(d+1)) (middleBill : middle+cutoff A N ≤ A)
    (lateBill : tail ≤ 5*A) (survive : 7*A ≤ pairs) (wide : N*(d+1) ≤ A) :
    N*(d+1) ≤ min (preliminary d*(N/2)-early)
      (min (cutoff A N*(N/2)-middle) (pairs-tail)) := by
  obtain ⟨a,_,b,c⟩ := branch_savings N A d early middle tail pairs hn earlyBill lateBill survive
  omega

/-- Padding an ordinary decoder preserves every output whenever the
original descriptions fit. The hole has both universal list contracts. -/
theorem pad_decoder {X Y Z : Type} (decode : X → Y) (drop : Z → X)
    (onto : Function.Surjective drop) (mask pair : Y → Prop)
    (cover : ∀ y, ¬(mask y ∧ pair y) → ∃ x, decode x = y)
    (y : Y) (hole : ∀ z, decode (drop z) ≠ y) :
    mask y ∧ pair y := by
  by_contra bad
  obtain ⟨x,hx⟩ := cover y bad
  obtain ⟨z,rfl⟩ := onto x
  exact hole z hx

/-- Backward inversion of a layered network. Each lift is the result of
one prefix-search stage. A failure returns a missing value at that layer. -/
theorem reverse_layers (X : ℕ → Type) (step : ∀ i, X i → X (i+1)) (source : ∀ i, X 0 → X i)
    (start : ∀ x, source 0 x = x)
    (next : ∀ i x, source (i+1) x = step i (source i x))
    (search : ∀ i, X (i+1) → Option (X i))
    (sound : ∀ i y x, search i y = some x → step i x = y)
    (complete : ∀ i y, search i y = none → ∀ x, step i x ≠ y)
    (d : ℕ) (y : X d) (miss : ∀ x, source d x ≠ y) :
    ∃ i < d, ∃ z : X (i+1), search i z = none ∧ ∀ x, step i x ≠ z := by
  induction d with
  | zero => exact (miss y (start y)).elim
  | succ d ih =>
    cases h : search d y with
    | none => exact ⟨d,by omega,y,h,complete d y h⟩
    | some v =>
      have no (x) : source d x ≠ v := fun e => miss x (by rw [next,e,sound d y v h])
      obtain ⟨i,lt,z,hz⟩ := ih v no
      exact ⟨i,by omega,z,hz⟩

theorem short_witness :
    let N := 1048576
    let A := 6597076058115
    let Q := 524288
    let H := preliminary 48
    H = 3136 ∧ H*(H+1) ≤ A ∧ N^2 ≤ A ∧ cutoff A N = 100663393 ∧
      2*Q = N ∧ Q ≤ 4*N ∧ shortLength N A 48 Q = 4722366493185150025728 ∧
      (128*A*N ≤ shortLength N A 48 Q ∧ shortLength N A 48 Q ≤ 32776*A*N) ∧
      3*N*49 ≤ 4*N*49 ∧ 200*cutoff A N + cutoff A N ≤ A ∧
      N*49 ≤ A ∧ recordPrefix 1 8 [[1],[2,3]] = [1,2] := by
  intro N A Q H
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    short_scale A N 48 Q (by decide) (by decide) (by decide) (by decide),by decide⟩

theorem inversion_witness :
    let step := fun (_ : ℕ) (_ : Bool) => false
    let oracle := fun (_ : ℕ) (y : Bool) => if y then (none : Option Bool) else some false
    (∀ i y x, oracle i y = some x → step i x = y) ∧
    (∀ i y, oracle i y = none → ∀ x, step i x ≠ y) ∧
    (∀ x, step 0 x ≠ true) := by
  simp


/-- Each active shear uses a fresh triple. The first component of a
triple updates the left, the second updates the right. -/
theorem schedule_embedding (A d l : ℕ) (layers : preliminary d+1 ≤ A) (space : 128*A ≤ l) :
    let H := preliminary d
    let S := (Fin (H+1) × Fin (2*H)) ⊕ (Fin 2 × Fin l)
    ∃ e : S ↪ Fin (20*A) × Fin 3 × Fin l,
      (∀ i j, (e (.inl (i,j))).1.val = i.val ∧
        (e (.inl (i,j))).2.1.val = i.val%2 ∧ (e (.inl (i,j))).2.2.val = j.val) ∧
      (∀ i j, (e (.inr (i,j))).1.val = H+1+i.val ∧
        (e (.inr (i,j))).2.1.val = 1-i.val ∧ (e (.inr (i,j))).2.2 = j) ∧
      Fintype.card S = 2*l+2*H*(H+1) := by
  intro H S
  have lo : H+1 ≤ A := layers
  let left := fun x : Fin (H+1) × Fin (2*H) =>
    ((⟨x.1.val,by omega⟩ : Fin (20*A)),(⟨x.1.val%2,by omega⟩ : Fin 3),(⟨x.2.val,by omega⟩ : Fin l))
  let right := fun x : Fin 2 × Fin l =>
    ((⟨H+1+x.1.val,by omega⟩ : Fin (20*A)),(⟨1-x.1.val,by omega⟩ : Fin 3),x.2)
  have inj : Function.Injective (Sum.elim left right) := by
    rintro (⟨i,j⟩|⟨i,j⟩) (⟨u,v⟩|⟨u,v⟩) h <;> simp [left,right,Fin.ext_iff] at * <;> omega
  refine ⟨⟨_,inj⟩,fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl⟩,?_⟩
  simp [S]; ring

theorem zero_fill {S X : Type} (e : S ↪ X) {K : Type} [Zero K] :
    ∃ pad : (S → K) ↪ (X → K), (∀ f i, pad f (e i) = f i) ∧
      ∀ f j, j ∉ Set.range e → pad f j = 0 := by
  let g (f : S → K) := Function.extend e f 0
  have eq (f : S → K) (i) : g f (e i) = f i := e.injective.extend_apply _ _ _
  have inj : Function.Injective g := by
    intro f h a
    exact funext fun i => (eq f i).symm.trans ((congrFun a (e i)).trans (eq h i))
  exact ⟨⟨g,inj⟩,eq,fun _ _ h => Function.extend_apply' _ _ _ h⟩

end RhoFloor.Track100
