module
public import RhoFloor.Frontier.Track104Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

def addr (N s : ℕ) := Nat.clog 2 (s+N+2)
def width (N s : ℕ) := Nat.clog 2 (2 * descBits N s)

theorem exact_scale (N s : ℕ) (pos : 0 < s) :
    s+N+2 ≤ 2^addr N s ∧
    2 * descBits N s ≤ 2^width N s ∧ 2^width N s < 4 * descBits N s ∧
    4 * addr N s * s < 2^width N s := by
  obtain ⟨lo,hi⟩ := table_length N s pos
  refine ⟨Nat.le_pow_clog (by decide) _,lo,hi,lt_of_lt_of_le ?_ lo⟩
  unfold descBits addr
  nlinarith

abbrev Record (a : ℕ) := Fin (2^a) × Fin (2^a) × (Bool → Bool → Bool)
abbrev Code (a s : ℕ) := (Fin s → Record a) × Fin (2^a)

theorem description_count (N s : ℕ) :
    Fintype.card (Code (addr N s) s) = 2^descBits N s := by
  simp only [Code, Record, Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [show (2^2)^2 = (2:ℕ)^4 by decide,← pow_add,← pow_add,← pow_mul,← pow_add]
  congr 1
  unfold addr descBits
  ring

-- Read only earlier slots. A malformed pointer invalidates the entire record stream.
def legal {a s : ℕ} (d : ℕ) (c : Code a s) :=
  c.2.val < d+2+s ∧ ∀ i, (c.1 i).1.val < d+2+i.val ∧ (c.1 i).2.1.val < d+2+i.val

def step {a : ℕ} (id : ℕ) (g : Record a) (bank : ℕ → Bool) :=
  Function.update bank id (g.2.2 (bank g.1.val) (bank g.2.1.val))

def evaluateCode {a s d : ℕ} (c : Code a s) (x : Fin d → Bool) :=
  let bank := fun j => if h : j < d then x ⟨j,h⟩ else decide (j = d+1)
  if legal d c then ((List.finRange s).foldl
    (fun b i => step (d+2+i.val) (c.1 i) b) bank) c.2.val else false

theorem one_xor :
    let c : Code 3 1 := (fun _ => (0,1,Bool.xor),4)
    ∀ x : Fin 2 → Bool, evaluateCode c x = (x 0 ^^ x 1) := by
  intro c x
  have h : legal 2 c := by unfold c legal; decide
  unfold evaluateCode
  rw [ite_eq_left h]
  simp [c,List.finRange,step]

theorem dense_bound (N s d : ℕ) :
    #(univ.image (evaluateCode (d := d) (a := addr N s) (s := s))) ≤ 2^descBits N s := by
  exact card_image_le.trans (by rw [card_univ, description_count])

def lookupPrice (R L r : ℕ) := 2*(R/L+L)+r+L*2^L+2*(R/L)

theorem subset_ors (A : Type) [Fintype A] [DecidableEq A] :
    #{p : Finset (A) | 2 ≤ #p} = 2^Fintype.card A-Fintype.card A-1 := by
  let f (i : A) := ({i} : Finset (A))
  have e : ({p : Finset (A) | 2 ≤ #p} : Finset _) = (insert ∅ (univ.image f))ᶜ := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_insert,mem_image,f]
    simp_rw [← card_eq_zero,show ∀ a, ({a} : Finset (A)) = p ↔ p = {a} from fun _ => eq_comm,← card_eq_one]
    omega
  have inj : Function.Injective f := by intro i j; simp [f]
  rw [e,card_compl,card_insert_of_notMem (by simp [f]),card_image_of_injective _ inj]
  simp only [Fintype.card_finset,card_univ]
  omega

theorem lookup_select {A B : Type} [Fintype A] (y : A → B → Bool) (x : A) (j : B) :
    (univ.toList.any fun i => decide (x = i) && (fun b => y i b) j) = y x j := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem lookup_ledger (r R L : ℕ) (pos : 0 < L) :
    2*(R/L+L)+r+#{p : Finset (Fin L) | 2 ≤ #p}+2*(R/L) ≤ lookupPrice R L r := by
  rw [subset_ors,Fintype.card_fin]
  unfold lookupPrice
  have := Nat.mul_le_mul_right (2^L) pos
  omega

-- Every payload occurs as a restriction. Distinct descriptions are unnecessary.
theorem payload_card {A X Y : Type} [Fintype A] [Fintype X]
    (U : A → Y) (read : Y → X → Bool)
    (lookup : ∀ y, ∃ c, read (U c) = y) :
    2^Fintype.card X ≤ #(univ.image U) := by
  have full : (univ.image U).image read = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨c,h⟩ := lookup y
    exact mem_image.mpr ⟨U c,mem_image_of_mem U (mem_univ c),h⟩
  have b := card_image_le (s := univ.image U) (f := read)
  simpa [full] using b

theorem test_one (b s R N : ℕ → ℕ) (C : ℕ)
    (scale : ∀ᶠ i in Filter.atTop, b i ≤ C * (s i * Nat.log 2 (s i)))
    (library : ∀ᶠ i in Filter.atTop, s i * Nat.log 2 (s i) ≤ C * R i)
    (large : ∀ k, ∀ᶠ i in Filter.atTop, k*N i < b i) (k : ℕ) :
    ∀ᶠ i in Filter.atTop, 2^(k*N i) < (2:ℕ)^R i := by
  filter_upwards [scale,library,large (C*C*k)] with i hi hj hk
  apply Nat.pow_lt_pow_right (by decide)
  by_contra! h
  apply hk.not_ge
  calc
    _ ≤ _ := hi
    _ ≤ C*(C*(k*N i)) := Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_left _ h))
    _ = _ := by ring

theorem screening_transfer (s b d : ℕ → ℕ) (fit : ∀ n, d n ≤ n)
    (U : ∀ n, Bits (b n) → Bits (d n) → Bit) (L : ∀ n, List (Bits (d n) → Bit))
    (cost : ∀ n, (Bits n → Bit) → ℕ)
    (pin : ∀ n y, cost (d n) y ≤ cost n (padded (fit n) y))
    (complete : ∀ n y, cost (d n) y ≤ s n → ∃ z, U n z = y) :
    ∃ lang : ∀ n, Bits n → Bit, ∀ n,
      lang n = padded (fit n) (screen (U n) (L n)) ∧
      ((∃ y ∈ L n, ¬∃ z, ∀ i, U n z i = y i) → s n < cost n (lang n)) := by
  refine ⟨fun n => padded (fit n) (screen (U n) (L n)),fun n => ⟨rfl,?_⟩⟩
  simp only [← image_certificate]
  intro hit
  by_contra! bad
  exact (screened _ _ hit).2 (complete _ _ ((pin _ _).trans bad))

theorem exponential_screen (N c t trials print verify : ℕ)
    (h : trials ≤ 2^(c*N)) (p : print ≤ 2^(t*N)) (v : verify ≤ 2^(t*N)) :
    trials * (print + verify) ≤ 2^((c+t)*N+1) := oracle_clock _ _ _ _ _ _ h p v

end RhoFloor.Track107
