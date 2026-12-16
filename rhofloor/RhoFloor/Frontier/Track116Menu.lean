module
public import RhoFloor.Frontier.Track116Pieces

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {n K : ℕ} {X : Type} [DecidableEq X]

def unpack [Fintype X] (code : Fin K → Option X) : Finset X :=
  univ.filter fun x => ∃ i, code i = some x

theorem pack [Fintype X] (s : Finset X) (fit : #s ≤ K) :
    ∃ code : Fin K → Option X, unpack code = s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin K) by simpa)
  let code := fun i => if h : ∃ x, f x = i then some h.choose.val else none
  refine ⟨code,?_⟩
  ext x
  simp only [unpack,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    unfold code at h
    split at h
    · rename_i k
      exact Option.some.inj h ▸ k.choose.property
    contradiction
  intro hx
  let v : s := ⟨x,hx⟩
  have h : ∃ y, f y = f v := ⟨_,rfl⟩
  exact ⟨f v,by simp only [code,dite_eq_left h,f.injective h.choose_spec]; rfl⟩

abbrev Menu (n K : ℕ) := Shape n × (Slot n → Bool) × (Slot n → Bool) ×
  Finset (Fin n) × Finset (Slot n) × Finset (Slot n) ×
  (Fin K → Option (Fin n × Slot n)) × (Fin (2*K) → Option (Slot n × Slot n))

def cell (A : Oracle) (d : Menu n K) :=
  let (t,c,b,F,U,H,r,w) := d
  checks F U H b (lookup A t c (unpack r) (unpack w))

theorem menu_count (n L : ℕ) (pos : 1 ≤ n) (large : 128 ≤ L) (width : n ≤ 2^L) :
    Fintype.card (Menu n (cutSize n L)) ≤ 2^(1000000*n) := by
  let K := cutSize n L
  let m := 32*n+1
  have e : m ≤ 2^(L+6) := by unfold m; rw [pow_add]; omega
  have ptr : m*m+1 ≤ 2^(2*L+13) := by
    have h := Nat.mul_le_mul e e
    rw [← pow_add,show L+6+(L+6) = 2*L+12 by omega] at h
    rw [show 2*L+13 = (2*L+12)+1 by omega,pow_succ]
    have : 0 < 2^(2*L+12) := by positivity
    omega
  have ptr' : n*m+1 ≤ 2^(2*L+13) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by unfold m; omega : n ≤ m)) _) ptr
  have budget : K*L ≤ 100000*n := Nat.div_mul_le_self _ _
  have km : K ≤ K*L := Nat.le_mul_of_pos_right _ (by omega)
  have limit : 5*m+(m+(m+(n+(m+(m+((2*L+13)*K+(2*L+13)*(2*K))))))) ≤ 1000000*n := by
    unfold m; nlinarith [Nat.mul_le_mul_left K large]
  simp only [Menu,Shape,Slot,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_finset]
  change (2^5)^m*(2^m*(2^m*(2^n*(2^m*(2^m*((n*m+1)^K*(m*m+1)^(2*K))))))) ≤ _
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) limit)
  simp only [pow_add (2:ℕ),pow_mul]
  gcongr
  · simpa [pow_add,pow_mul] using ptr'
  · simpa [pow_add,pow_mul] using ptr

-- The bank is reset at every piece. The base row supplies every boundary
-- signal including inputs to other retained pieces.
theorem menu_recovery (A : Oracle) (t : Shape n) (c : Slot n → Bool)
    (raw : Fin n → Slot n) (wire : Slot n → Finset (Slot n))
    (order : ∀ k j, j ∈ wire k → k < owner t j)
    (run : Row n → Slot n → Bool) (eq : ∀ x i, run x i = compiled A t c raw wire i x (run x))
    (o : Slot n) (l : ℕ) (win : Window (owner t ∘ raw) (fun v => (wire v).image (owner t))
      (fun i => #(wire i)) o K l) :
    ∃ (d : Menu n K) (b : Bool), 2^l ≤ #(cell A d) ∧ ∀ x ∈ cell A d, run x o = b := by
  obtain ⟨F,U,H,out,small,gain,reads,heads,bill⟩ := win
  have cover : U ∪ (H \ U) = U ∪ H := by ext; simp
  rw [← cover] at reads heads
  have h := (Nat.add_le_add_right (card_le_card (show H \ U ⊆ H from sdiff_subset)) l).trans gain
  obtain ⟨y,off,many⟩ := heaviest F (H \ U) run l h
  obtain ⟨r,hr⟩ := pack (taps raw F) (card_image_le.trans small)
  obtain ⟨w,hw⟩ := pack (K := 2*K) (links wire U) (by rw [named_leaf_cost]; exact bill)
  obtain ⟨replay,constant⟩ := head_intervention _ _ _ run eq (formula_local A t c raw wire)
    (by intro i j hj; obtain ⟨v,hv,rfl⟩ := mem_image.mp hj; exact order j v hv)
    F U (H \ U) (disjoint_left.mpr fun _ hu he => (mem_sdiff.mp he).2 hu) reads heads y off
  rw [substitution] at replay
  refine ⟨(t,frozenPins c wire U (run y),run y,F,U,H \ U,r,w),run y o,?_⟩
  simp only [cell,hr,hw,replay]
  exact ⟨many,fun x hx => constant x hx o out⟩

end RhoFloor.Track116
