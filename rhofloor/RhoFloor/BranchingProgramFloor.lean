module

public import RhoFloor.FormulaHittingFloor
public import RhoFloor.BitTensorGauge
public import RhoFloor.MAJ3SpectralPush

/-!
# Branching programs and key distinctness

General programs may query a bit repeatedly. Their size counts decision nodes.
The ordered model records the reachable states at each bit boundary and includes
the output layer in its total size.

For a fixed word block, fixing the other words determines a forbidden set of
letters. Varying that set gives the binomial residual count. The same argument
applies to any injectively encoded alphabet of valid keys, without a circuit
for converting raw input bits into curve points.
-/

@[expose] public section

namespace RhoFloor.BranchingProgramFloor

open FormulaHittingFloor
variable {n : ℕ}

/-- Internal references are relative to the remaining suffix of the node array. -/
abbrev Target (s : ℕ) := Sum (Fin s) Bool

/-- At position zero in an array of length s+1 both edges address only the last s
nodes or a Boolean sink. The same invariant holds recursively at every position. -/
def Edges : ℕ → Type
  | 0 => Unit
  | s + 1 => (Bool → Target s) × Edges s

instance (s : ℕ) : Fintype (Edges s) := by
  induction s with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ s ih => exact inferInstanceAs (Fintype ((_ → Target s) × Edges s))

structure BranchingProgram (n : ℕ) where
  labels : List (Fin n)
  edges : Edges labels.length
  start : Target labels.length

def BranchingProgram.size (P : BranchingProgram n) := P.labels.length

def extend {s : ℕ} {α : Type} (a : α) (f : Target s → α) :
    Target (s+1) → α
  | .inl i => Fin.cases a (fun j => f (.inl j)) i
  | .inr b => f (.inr b)

/-- Evaluate the suffix first, by structural recursion on its length. -/
def run (x : Cube n) : (vs : List (Fin n)) → Edges vs.length → Target vs.length → Bool
  | [], _, .inl i => i.elim0
  | [], _, .inr b => b
  | v :: vs, e, t =>
    let tail := run x vs e.2
    extend (tail (e.1 (x v))) tail t

def BranchingProgram.eval (P : BranchingProgram n) (x : Cube n) :=
  run x P.labels P.edges P.start

private def liftTarget {s : ℕ} : Target s → Target (s+1) := Sum.map Fin.succ id

private theorem extend_lift {s : ℕ} {α : Type} (a : α) (f : Target s → α) (t : Target s) :
    extend a f (liftTarget t) = f t := by
  cases t <;> simp [extend, liftTarget]

/-- Compile with two exit continuations and preserve references to the entire old suffix. -/
private theorem compileInto (p : DeMorganFormula n) (vs : List (Fin n)) (e : Edges vs.length)
    (out : Bool → Target vs.length) :
    ∃ (ws : List (Fin n)) (d : Edges ws.length) (t : Target ws.length)
      (keep : Target vs.length → Target ws.length),
      ws.length = p.leafSize + vs.length ∧
      (∀ x, run x ws d t = run x vs e (out (p.eval x))) ∧
      ∀ x j, run x ws d (keep j) = run x vs e j := by
  induction p generalizing vs with
  | const b => exact ⟨vs, e, out b, id, by simp, fun _ => rfl, fun _ _ => rfl⟩
  | var i =>
    exact ⟨i :: vs, (out, e), .inl 0, liftTarget, by simp [Nat.add_comm],
      fun _ => rfl, fun _ _ => extend_lift ..⟩
  | not p ih =>
    simpa [DeMorganFormula.eval] using ih vs e (fun b => out (!b))
  | and p q hp hq =>
    obtain ⟨ws, d, t, keep, hlen, ht, hk⟩ := hq vs e out
    obtain ⟨zs, g, u, k, hl, hu, hkeep⟩ := hp ws d (fun b => if b then t else keep (out false))
    exact ⟨zs, g, u, k ∘ keep, by simp [hl, hlen, Nat.add_assoc],
      fun x => by rw [hu]; cases h : p.eval x <;> simp [h, ht, hk, DeMorganFormula.eval],
      fun x j => (hkeep x _).trans (hk x j)⟩
  | or p q hp hq =>
    obtain ⟨ws, d, t, keep, hlen, ht, hk⟩ := hq vs e out
    obtain ⟨zs, g, u, k, hl, hu, hkeep⟩ := hp ws d (fun b => if b then keep (out true) else t)
    exact ⟨zs, g, u, k ∘ keep, by simp [hl, hlen, Nat.add_assoc],
      fun x => by rw [hu]; cases h : p.eval x <;> simp [h, ht, hk, DeMorganFormula.eval],
      fun x j => (hkeep x _).trans (hk x j)⟩

theorem deMorganFormula_to_bp (p : DeMorganFormula n) :
    ∃ P : BranchingProgram n, P.size = p.leafSize ∧ P.eval = p.eval := by
  obtain ⟨vs, e, t, _, h, he, _⟩ := compileInto p [] () Sum.inr
  exact ⟨⟨vs, e, t⟩, by simpa [BranchingProgram.size] using h, funext he⟩

def blockNodes (P : BranchingProgram n) (B : Finset (Fin n)) :=
  (P.labels.filter (· ∈ B)).length

noncomputable def subfuncCount (f : Cube n → Bool) (B : Finset (Fin n)) :=
  (subfunctions f B).card

private theorem collapse (B : Finset (Fin n)) (x : Cube n) (vs : List (Fin n))
    (e : Edges vs.length) :
    let ws := vs.filter (· ∈ B)
    ∃ (d : Edges ws.length) (skipTo : Target vs.length → Target ws.length),
      ∀ y t, run (blockInput B x y) vs e t = run y ws d (skipTo t) := by
  dsimp only
  induction vs with
  | nil => exact ⟨(), id, fun y t => by cases t with | inl i => exact i.elim0 | inr b => rfl⟩
  | cons v vs ih =>
    obtain ⟨d, k, hk⟩ := ih e.2
    let Fits (ws : List (Fin n)) := ∃ (d : Edges ws.length)
        (k : Target (v :: vs).length → Target ws.length), ∀ y t,
        run (blockInput B x y) (v :: vs) e t = run y ws d (k t)
    change Fits _
    by_cases hv : v ∈ B
    · simp only [List.filter_cons, decide_eq_true hv, ite_true]
      refine ⟨(k ∘ e.1, d), extend (.inl 0) (liftTarget ∘ k), ?_⟩
      intro y t
      rcases t with i | b
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa [run, extend, blockInput, hv] using hk y (e.1 (y v))
        · change run (blockInput B x y) vs e.2 (.inl j) = extend _ _ (liftTarget _)
          rw [extend_lift, hk]
      · change run (blockInput B x y) vs e.2 (.inr b) = extend _ _ (liftTarget _)
        rw [extend_lift, hk]
    · simp only [List.filter_cons, decide_eq_false hv, Bool.false_eq_true, ite_false]
      refine ⟨d, extend (k (e.1 (x v))) k, ?_⟩
      intro y t
      rcases t with i | b
      · refine Fin.cases ?_ (fun j => hk y (.inl j)) i
        simpa [run, extend, blockInput, hv] using hk y (e.1 (x v))
      · exact hk y (.inr b)

private theorem card_edges (s : ℕ) : Fintype.card (Edges s) ≤ (s+2)^(2*s) := by
  induction s with
  | zero => decide
  | succ s ih =>
    change Fintype.card ((Bool → Target s) × Edges s) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Target,
      Fintype.card_sum, Fintype.card_fin]
    calc
      _ ≤ (s+2)^2 * (s+2)^(2*s) := Nat.mul_le_mul_left _ ih
      _ = (s+2)^(2*(s+1)) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem neciporuk_bp_block_bound (P : BranchingProgram n) (B : Finset (Fin n)) :
    subfuncCount P.eval B ≤ (blockNodes P B + 2) ^ (2 * blockNodes P B + 1) := by
  classical
  let ws := P.labels.filter (· ∈ B)
  let decode (g : Edges ws.length × Target ws.length) := fun y => run y ws g.1 g.2
  have hs : subfunctions P.eval B ⊆ Finset.univ.image decode := by
    intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨d, k, hk⟩ := collapse B x P.labels P.edges
    exact Finset.mem_image.mpr ⟨(d, k P.start), Finset.mem_univ _, funext fun y => (hk y _).symm⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_image_le.trans
  simp only [Finset.card_univ, Fintype.card_prod, Target, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, pow_succ]
  exact Nat.mul_le_mul_right _ (card_edges _)

private theorem sum_blocks {ι : Type*} (I : Finset ι) (B : ι → Finset (Fin n))
    (hd : (I : Set ι).PairwiseDisjoint B) (vs : List (Fin n)) :
    ∑ j ∈ I, (vs.filter (· ∈ B j)).length ≤ vs.length := by
  classical
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h (j : ι) : ((v :: vs).filter (· ∈ B j)).length =
        (if v ∈ B j then 1 else 0) + (vs.filter (· ∈ B j)).length := by
      by_cases hv : v ∈ B j <;> simp [hv, Nat.add_comm]
    simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, mul_one, List.length_cons]
    have hc : (I.filter (fun j => v ∈ B j)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hvb⟩ := Finset.mem_filter.mp hb
      by_contra hn
      exact Finset.disjoint_left.mp (hd ha hb hn) hva hvb
    omega

theorem neciporuk_bp_lower {ι : Type*} (I : Finset ι) (B : ι → Finset (Fin n))
    (hd : (I : Set ι).PairwiseDisjoint B) (P : BranchingProgram n) (k : ι → ℕ)
    (hk : ∀ j ∈ I, ∀ c < k j, (c+2)^(2*c+1) < subfuncCount P.eval (B j)) :
    ∑ j ∈ I, k j ≤ P.size := by
  apply le_trans _ (sum_blocks I B hd P.labels)
  apply Finset.sum_le_sum
  intro j hj
  by_contra! h
  exact (neciporuk_bp_block_bound P (B j)).not_gt (hk j hj _ h)


/-- Flatten a tuple in key-major order. -/
def pack {m w : ℕ} (z : Fin m → Cube w) : Cube (m*w) :=
  fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def elemDistinct (m w : ℕ) (x : Cube (m*w)) : Bool := by
  classical
  exact decide (Function.Injective (fun j i => x (finProdFinEquiv (j, i)) : Fin m → Cube w))

@[simp] theorem elemDistinct_pack {m w : ℕ} (z : Fin m → Cube w) :
    elemDistinct m w (pack z) = decide (Function.Injective z) := by
  classical
  simp [elemDistinct, pack]

/-- Bits belonging to the indicated set of key positions. -/
def keyBits {m : ℕ} (w : ℕ) (R : Finset (Fin m)) : Finset (Fin (m*w)) :=
  Finset.univ.filter (fun i => (finProdFinEquiv.symm i).1 ∈ R)

private def batch {m : ℕ} {α : Type} (L : Finset (Fin m)) (a : L → α) (b : ↥Lᶜ → α)
    (i : Fin m) : α :=
  if hi : i ∈ L then a ⟨i,hi⟩ else b ⟨i,Finset.mem_compl.mpr hi⟩

private theorem batch_inj {m : ℕ} {α : Type} (L : Finset (Fin m)) (S T : Finset α)
    (a : L ≃ S) (b : ↥Lᶜ ≃ T) :
    Function.Injective (batch L (fun i => (a i).val) (fun i => (b i).val)) ↔ Disjoint S T := by
  classical
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hs ht
    let i := a.symm ⟨x,hs⟩
    let j := b.symm ⟨x,ht⟩
    have hi := i.property
    have hj := Finset.mem_compl.mp j.property
    have eq : i.val = j.val := h (by simp [batch, hi, hj, i, j])
    exact hj (eq ▸ hi)
  · intro hd i j hij
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [batch, hi, hj] at hij
    · exact hij
    · exact False.elim (Finset.disjoint_left.mp hd (a ⟨i,hi⟩).property
        (hij ▸ (b ⟨j,Finset.mem_compl.mpr hj⟩).property))
    · exact False.elim (Finset.disjoint_left.mp hd (a ⟨j,hj⟩).property
        (hij ▸ (b ⟨i,Finset.mem_compl.mpr hi⟩).property))
    · exact hij

private def partialPack {m w : ℕ} (L : Finset (Fin m)) (a : L → Cube w) :
    Cube (m*w) := pack fun j => if hj : j ∈ L then a ⟨j,hj⟩ else fun _ => false

private theorem mixed_pack {m w : ℕ} {α : Type} (enc : α → Cube w)
    (L : Finset (Fin m)) (a : L → α) (b : ↥Lᶜ → α) :
    blockInput (keyBits w Lᶜ) (partialPack L (enc ∘ a)) (partialPack Lᶜ (enc ∘ b)) =
      pack (enc ∘ batch L a b) := by
  funext i
  by_cases hi : i.divNat ∈ L <;>
    simp [blockInput, keyBits, partialPack, pack, batch, hi]

/-- The alphabet can be any promised subset of valid words. Both the fixing and
the separating completion use encoded letters only. -/
theorem distinct_subfunctions {m w : ℕ} {α : Type} [Fintype α] [DecidableEq α] (enc : α → Cube w)
    (f : Cube (m*w) → Bool) (hf : ∀ z, f (pack (enc ∘ z)) = decide (Function.Injective z))
    (L : Finset (Fin m)) (hm : m ≤ Fintype.card α) (hr : L.card < m) :
    (Fintype.card α).choose L.card ≤ subfuncCount f (keyBits w Lᶜ) := by
  classical
  let sets := (Finset.univ : Finset α).powersetCard L.card
  have len (S : ↥sets) : S.val.card = L.card := (Finset.mem_powersetCard.mp S.property).2
  let enumS (S : ↥sets) := Finset.equivOfCardEq (len S).symm
  let fixS (S : ↥sets) := partialPack L (fun j => enc ((enumS S j).val))
  let res (S : ↥sets) := fun y => f (blockInput (keyBits w Lᶜ) (fixS S) y)
  have probe (S : ↥sets) (T : Finset α) (ht : T.card = Lᶜ.card) :
      res S (partialPack Lᶜ (fun j => enc ((Finset.equivOfCardEq ht.symm j).val))) =
        decide (Disjoint S.val T) := by
    let a := enumS S
    let b := Finset.equivOfCardEq ht.symm
    change f (blockInput _ (partialPack L (enc ∘ fun j => (a j).val))
      (partialPack Lᶜ (enc ∘ fun j => (b j).val))) = _
    rw [mixed_pack, hf]; simp only [batch_inj]
  have hinj : Function.Injective res := by
    intro S U eq
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [len, len])
    intro x hx
    by_contra hu
    have h1 : ({x} : Finset α) ⊆ U.valᶜ := by simpa
    have h2 : ({x} : Finset α).card ≤ Lᶜ.card := by simp [Finset.card_compl]; omega
    have h3 : Lᶜ.card ≤ U.valᶜ.card := by simp [Finset.card_compl, len]; omega
    obtain ⟨T, hxT, hT, ht⟩ := Finset.exists_subsuperset_card_eq h1 h2 h3
    have he := congrFun eq (partialPack Lᶜ (fun j => enc ((Finset.equivOfCardEq ht.symm j).val)))
    rw [probe S T ht, probe U T ht] at he
    have hd : Disjoint U.val T := Finset.disjoint_left.mpr fun i hi hit =>
      Finset.mem_compl.mp (hT hit) hi
    have hs : Disjoint S.val T := by simpa [hd] using he
    exact Finset.disjoint_left.mp hs hx (hxT (Finset.mem_singleton_self x))
  have hmem (S : ↥sets) : res S ∈ subfunctions f (keyBits w Lᶜ) :=
    Finset.mem_image.mpr ⟨fixS S, Finset.mem_univ _, rfl⟩
  have hc := Fintype.card_le_of_injective (fun S => (⟨res S, hmem S⟩ :
    ↥(subfunctions f (keyBits w Lᶜ)))) (fun _ _ h => hinj (congrArg Subtype.val h))
  simpa [sets, subfuncCount, Finset.card_powersetCard] using hc

theorem elemDistinct_block_subfunctions {m w : ℕ} (j : Fin m) (hm : m ≤ 2^w) :
    (2^w).choose (m-1) ≤ subfuncCount (elemDistinct m w) (keyBits w {j}) := by
  simpa [Finset.card_compl] using distinct_subfunctions (id : Cube w → Cube w) (elemDistinct m w)
    (fun z => elemDistinct_pack z) {j}ᶜ (by simpa using hm) (by have := j.isLt; simp [Finset.card_compl]; omega)


/-- Choose one letter from each of r disjoint groups of q letters. -/
private theorem pow_le_choose_groups (q r : ℕ) : q^r ≤ (r*q).choose r := by
  classical
  let graph (a : Fin r → Fin q) := Finset.univ.image (fun i => (i, a i))
  let sets := (Finset.univ : Finset (Fin r × Fin q)).powersetCard r
  have hg (a : Fin r → Fin q) : graph a ∈ sets := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp only [graph]
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have hi : Function.Injective (fun a => (⟨graph a, hg a⟩ : ↥sets)) := by
    intro a b h
    have he : graph a = graph b := congrArg Subtype.val h
    funext i
    have hx : (i, a i) ∈ graph b := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
    obtain rfl : j = i := congrArg Prod.fst hj
    exact (congrArg Prod.snd hj).symm
  simpa [sets, Finset.card_powersetCard] using Fintype.card_le_of_injective _ hi

private theorem keyBits_disjoint {m w : ℕ} :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun j => keyBits w {j}) := by
  intro a _ b _ hn
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp [keyBits] at hi hj
  exact hn (hi.symm.trans hj)

/-- Multiply the exact block bounds over the disjoint key positions. -/
theorem neciporuk_bp_product {m w : ℕ} (P : BranchingProgram (m*w)) :
    ∏ j : Fin m, subfuncCount P.eval (keyBits w {j}) ≤
      (P.size+2)^(2*P.size+m) := by
  let c (j : Fin m) := blockNodes P (keyBits w {j})
  have hsum : ∑ j, c j ≤ P.size := sum_blocks Finset.univ _ keyBits_disjoint P.labels
  calc
    _ ≤ ∏ j : Fin m, (P.size+2)^(2*c j+1) := by
      apply Finset.prod_le_prod
      intro j _
      apply (neciporuk_bp_block_bound P _).trans
      apply Nat.pow_le_pow_left
      have h := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ j)
      exact Nat.add_le_add_right (h.trans hsum) 2
    _ = (P.size+2)^(2*(∑ j, c j)+m) := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem block_log {m w D e : ℕ} (P : BranchingProgram (m*w))
    (hD : (m-1)*2^e ≤ D)
    (hs : ∀ j : Fin m, D.choose (m-1) ≤ subfuncCount P.eval (keyBits w {j})) :
    m * ((m-1)*e) ≤ (2*P.size+m) * Nat.clog 2 (P.size+2) := by
  let c (j : Fin m) := blockNodes P (keyBits w {j})
  have hsum : ∑ j, c j ≤ P.size := sum_blocks Finset.univ _ keyBits_disjoint P.labels
  have h (j : Fin m) : (m-1)*e ≤ (2*c j+1) * Nat.clog 2 (P.size+2) := by
    have hj : c j ≤ P.size := (Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le (c i))
      (Finset.mem_univ j)).trans hsum
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^((m-1)*e) = (2^e)^(m-1) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_choose_groups _ _
      _ ≤ _ := Nat.choose_le_choose _ hD
      _ ≤ _ := hs j
      _ ≤ _ := neciporuk_bp_block_bound P _
      _ ≤ (2^(Nat.clog 2 (P.size+2)))^(2*c j+1) := by
        apply Nat.pow_le_pow_left
        exact (Nat.add_le_add_right hj 2).trans (Nat.le_pow_clog (by decide) _)
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

theorem elemDistinct_bp_lower {m w e : ℕ} (P : BranchingProgram (m*w))
    (hp : P.eval = elemDistinct m w) (hm : m ≤ 2^w) (he : (m-1)*2^e ≤ 2^w) :
    m * ((m-1)*e) ≤ (2*P.size+m) * Nat.clog 2 (P.size+2) :=
  block_log P he (fun j => hp ▸ elemDistinct_block_subfunctions j hm)

/-- For unbounded k, 2^k words of 2k bits require quadratically many
decision nodes in the number of words. The bit length is 2k times the word count. -/
theorem elemDistinct_dyadic_quadratic {k m : ℕ} (hk : 2 ≤ k) (hm : m = 2^k)
    (P : BranchingProgram (m*(2*k))) (hp : P.eval = elemDistinct m (2*k)) :
    m*m ≤ 24*P.size := by
  have hm4 : 4 ≤ m := hm ▸ Nat.pow_le_pow_right (n := 2) (by decide) hk
  have hD : 2^(2*k) = m*m := by rw [two_mul, pow_add, hm]
  have h := elemDistinct_bp_lower (e := k) P hp (by rw [hD]; nlinarith)
    (by rw [hD, ← hm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  by_cases hbig : m*m ≤ P.size
  · omega
  have hlog : Nat.clog 2 (P.size+2) ≤ 3*k := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 3 k, pow_mul, ← hm]
    nlinarith [show m*m ≤ m*m*(m-1) from Nat.le_mul_of_pos_right _ (by omega)]
  have hlin : m ≤ P.size := by
    apply le_trans _ (neciporuk_bp_lower Finset.univ (fun j => keyBits (2*k) {j})
      keyBits_disjoint P (fun _ => 1) ?_)
    · simp
    · intro j _ c hc
      have hzero : c = 0 := by omega
      subst c
      rw [hp]
      have hs := elemDistinct_block_subfunctions (w := 2*k) j (by rw [hD]; nlinarith)
      have hu : (m-1)*4 ≤ 2^(2*k) := by rw [hD]; nlinarith [Nat.sub_le m 1]
      have hh := (pow_le_choose_groups 4 (m-1)).trans ((Nat.choose_le_choose _ hu).trans hs)
      have h4 : 4^1 ≤ 4^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hh := h.trans (Nat.mul_le_mul (show 2*P.size+m ≤ 3*P.size by omega) hlog)
  have hcancel : (m*(m-1))*k ≤ (9*P.size)*k := by nlinarith only [hh]
  have hsmall := Nat.le_of_mul_le_mul_right hcancel (by omega)
  have he : m-1+1 = m := by omega
  nlinarith

/-- No constant times the total input bit length suffices along this family. -/
theorem elemDistinct_no_linear_bp (C : ℕ) :
    ∃ k : ℕ, ∀ P : BranchingProgram (2^k*(2*k)),
      P.eval = elemDistinct (2^k) (2*k) → C*(2^k*(2*k)) < P.size := by
  have growth (t : ℕ) : (t+4)^2 ≤ 2^(t+4) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+4 = (t+4)+1 by omega, pow_succ 2]
      nlinarith only [ih, Nat.zero_le (t*t)]
  let k := 48*C+4
  refine ⟨k, fun P hp => ?_⟩
  have h := elemDistinct_dyadic_quadratic (k := k) (by dsimp [k]; omega) rfl P hp
  have hg : k^2 ≤ 2^k := growth _
  have hlt : 48*C*k < 2^k := by dsimp [k] at *; nlinarith only [hg]
  have hh := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 2^k by positivity)
  nlinarith only [hh,h]

open BitTensorGauge (wordToCompressedSecp wordToCompressedSecp_injective)

/-- Correctness is required only on the embedded valid nonzero keys. -/
def BatchSecpCorrect {m : ℕ} (f : Cube (m*257) → Bool) :=
  ∀ z : Fin m → Cube 240, f (pack (wordToCompressedSecp (w := 120) ∘ z)) =
    decide (Function.Injective (wordToCompressedSecp (w := 120) ∘ z))

private theorem secp_count {m : ℕ} {f : Cube (m*257) → Bool} (hf : BatchSecpCorrect f)
    (hm : m ≤ 2^120) (L : Finset (Fin m)) (hr : L.card < m) :
    (2^240).choose L.card ≤ subfuncCount f (keyBits 257 Lᶜ) := by
  have hc := distinct_subfunctions (wordToCompressedSecp (w := 120)) f (fun z => by
    simpa only [(wordToCompressedSecp_injective (by decide : 120 ≤ 120)).of_comp_iff] using hf z)
    L (by simp; omega) hr
  simpa using hc

theorem secp256k1_batch_distinct_bp_log {m : ℕ} (P : BranchingProgram (m*257))
    (hf : BatchSecpCorrect P.eval) (hm : m ≤ 2^120) :
    m * ((m-1)*120) ≤ (2*P.size+m) * Nat.clog 2 (P.size+2) := by
  apply block_log (D := 2^240) P
  · exact Nat.mul_le_mul_right (2^120) (show m-1 ≤ 2^120 by omega)
  · intro j
    simpa [Finset.card_compl] using secp_count hf hm {j}ᶜ
      (by have := j.isLt; simp [Finset.card_compl]; omega)

private theorem secp_linear {m : ℕ} (P : BranchingProgram (m*257))
    (hf : BatchSecpCorrect P.eval) (hm : m ≤ 2^120) (h2 : 2 ≤ m) : m ≤ P.size := by
  let c (j : Fin m) := blockNodes P (keyBits 257 {j})
  have hc (j : Fin m) : 1 ≤ c j := by
    by_contra! hz
    have hzero : c j = 0 := by omega
    have hB := neciporuk_bp_block_bound P (keyBits 257 {j})
    change _ ≤ (c j+2)^(2*c j+1) at hB
    rw [hzero] at hB
    have hsub := secp_count hf hm {j}ᶜ (by simp [Finset.card_compl]; omega)
    simp [Finset.card_compl] at hsub
    have hg := pow_le_choose_groups 4 (m-1)
    have hD : (m-1)*4 ≤ 2^240 := by omega
    have h4 : 4^1 ≤ 4^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := h4.trans (hg.trans (Nat.choose_le_choose (m-1) hD))
    norm_num only [Nat.reducePow] at hh
    omega
  have hs := sum_blocks Finset.univ _ (keyBits_disjoint (w := 257)) P.labels
  exact (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j) :
    m ≤ ∑ j, c j) |>.trans hs

theorem secp256k1_batch_distinct_bp_power {m : ℕ} (P : BranchingProgram (m*257))
    (hf : BatchSecpCorrect P.eval) (hm : m ≤ 2^120) (h2 : 2 ≤ m) :
    2^(120*(m-1)*m) ≤ (P.size+2)^(3*P.size) := by
  have h (j : Fin m) : 2^(120*(m-1)) ≤ subfuncCount P.eval (keyBits 257 {j}) := by
    rw [pow_mul]
    apply (pow_le_choose_groups _ _).trans
    have hD : (m-1)*2^120 ≤ 2^240 := Nat.mul_le_mul_right _ (show m-1 ≤ 2^120 by omega)
    apply (Nat.choose_le_choose _ hD).trans
    simpa [Finset.card_compl] using secp_count hf hm {j}ᶜ (by simp [Finset.card_compl]; omega)
  have hh := Finset.prod_le_prod (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hh
  apply (hh.trans (neciporuk_bp_product P)).trans
  have hlin := secp_linear P hf hm h2
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- A finite-range real lower bound with the logarithm expressed in input parameters. -/
theorem secp256k1_batch_distinct_bp_lower {m : ℕ} (P : BranchingProgram (m*257))
    (hf : BatchSecpCorrect P.eval) (hm : m ≤ 2^120) (h2 : 2 ≤ m) :
    (m : ℝ) * (m-1) / (6 * (Nat.clog 2 (m+1) : ℝ)) ≤ P.size := by
  let s := P.size
  let l := Nat.clog 2 (m+1)
  have hl : 1 ≤ l := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simp; omega)
  have hn : m*(m-1) ≤ 6*s*l := by
    by_cases hlarge : m*m ≤ s
    · nlinarith [Nat.mul_le_mul_left m (Nat.sub_le m 1), Nat.mul_le_mul_left s hl]
    · have hlog : Nat.clog 2 (s+2) ≤ 2*l := by
        apply Nat.clog_le_of_le_pow
        rw [Nat.mul_comm, pow_mul]
        have hpow : m+1 ≤ 2^l := Nat.le_pow_clog (by decide) _
        nlinarith [Nat.pow_le_pow_left hpow 2]
      have hlin := secp_linear P hf hm h2
      change m ≤ s at hlin
      have h := secp256k1_batch_distinct_bp_log P hf hm
      change _ ≤ (2*s+m)*_ at h
      have hh := h.trans (Nat.mul_le_mul (show 2*s+m ≤ 3*s by omega) hlog)
      nlinarith
  have hreal : (m : ℝ) * (m-1) ≤ 6*(s : ℝ)*l := by
    have hcast : ((m-1 : ℕ) : ℝ) = (m : ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (l : ℝ))).mpr
  change _ ≤ (s : ℝ) * (6*l)
  linarith


/-- The 240-bit embedded alphabet gives a uniform quadratic bound on the stated
finite range: the possible program sizes below m² have at most 241 address bits. -/
theorem secp256k1_batch_distinct_bp_quadratic {m : ℕ} (P : BranchingProgram (m*257))
    (hf : BatchSecpCorrect P.eval) (hm : m ≤ 2^120) (h2 : 2 ≤ m) : m*m ≤ 8*P.size := by
  by_cases hbig : m*m ≤ P.size
  · omega
  have hm2 : m*m ≤ 2^240 := by simpa only [← pow_add] using Nat.mul_le_mul hm hm
  have hlog : Nat.clog 2 (P.size+2) ≤ 241 := Nat.clog_le_of_le_pow (by omega)
  have hlin := secp_linear P hf hm h2
  have h := (secp256k1_batch_distinct_bp_log P hf hm).trans
    (Nat.mul_le_mul (show 2*P.size+m ≤ 3*P.size by omega) hlog)
  have he : m-1+1 = m := by omega
  nlinarith only [h, hlin, congrArg (m * ·) he]

/-- Layered OBDD. Every layer reads its designated bit exactly once. Unused
state identifiers contribute nothing to width or size. -/
structure OBDD (n : ℕ) where
  order : Equiv.Perm (Fin n)
  states : ℕ
  start : Fin states
  step : Fin states → Fin n → Bool → Fin states
  accept : Fin states → Bool

namespace OBDD
variable (O : OBDD n)

def queryOrder := List.ofFn O.order
def scan (is : List (Fin n)) (s : Fin O.states) (x : Cube n) :=
  is.foldl (fun t i => O.step t i (x i)) s

def eval (x : Cube n) := O.accept (O.scan O.queryOrder O.start x)

def reachable (l : List (Fin n)) :=
  Finset.univ.image (O.scan l O.start)

def width (l : List (Fin n)) := (O.reachable l).card

/-- Count reachable states at all layers, including the output layer. -/
def size := ∑ k ∈ Finset.range (n+1), O.width (O.queryOrder.take k)

theorem width_le_size {l r : List (Fin n)} (h : O.queryOrder = l ++ r) :
    O.width l ≤ O.size := by
  have he : O.queryOrder.length = n := by simp [queryOrder]
  rw [h, List.length_append] at he
  have hw := Finset.single_le_sum (s := Finset.range (n+1))
    (f := fun k => O.width (O.queryOrder.take k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (show l.length < n+1 by omega))
  unfold size
  simpa only [h, List.take_left] using hw

private theorem scan_agrees (is : List (Fin n)) (s : Fin O.states) (x y : Cube n)
    (h : ∀ i ∈ is, x i = y i) : O.scan is s x = O.scan is s y := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    change O.scan is (O.step s i (x i)) x = O.scan is (O.step s i (y i)) y
    rw [h i (List.mem_cons_self ..)]
    exact ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))

end OBDD

theorem obdd_width_ge_subfunc_count (O : OBDD n) (l r : List (Fin n))
    (h : O.queryOrder = l ++ r) :
    subfuncCount O.eval r.toFinset ≤ O.width l := by
  classical
  have hn : (l ++ r).Nodup := by
    rw [← h]
    exact List.nodup_ofFn.mpr O.order.injective
  have hd := (List.pairwise_append.mp hn).2.2
  let finish (s : Fin O.states) := fun y => O.accept (O.scan r s y)
  apply le_trans _ (Finset.card_image_le (f := finish) (s := O.reachable l))
  apply Finset.card_le_card
  intro f hf
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
  refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
  funext y
  have hL := O.scan_agrees l O.start (blockInput r.toFinset x y) x (fun i hi => by
    have hni : i ∉ r := fun hir => hd i hi i hir rfl
    simp [blockInput, hni])
  have hR := O.scan_agrees r (O.scan l O.start x) (blockInput r.toFinset x y) y
    (fun i hi => by simp [blockInput, hi])
  change O.accept (O.scan r (O.scan l O.start x) y) = O.accept (O.scan O.queryOrder O.start _)
  rw [h]
  simp only [OBDD.scan, List.foldl_append] at hL hR ⊢
  rw [hL, hR]

/-- The prefix may interleave bits of the keys in L in any order. -/
theorem secp256k1_batch_distinct_obdd_exp {m : ℕ} (O : OBDD (m*257))
    (hf : BatchSecpCorrect O.eval) (hm : m ≤ 2^120) (hpos : 0 < m)
    (L : Finset (Fin m)) (half : L.card = m/2) (l r : List (Fin (m*257)))
    (ho : O.queryOrder = l ++ r) (hr : r.toFinset = keyBits 257 Lᶜ) :
    (2^240).choose (m/2) ≤ O.width l := by
  have h := obdd_width_ge_subfunc_count O l r ho
  rw [hr] at h
  exact half ▸ (secp_count hf hm L (by omega)).trans h


theorem secp256k1_batch_distinct_obdd_size {m : ℕ} (O : OBDD (m*257))
    (hf : BatchSecpCorrect O.eval) (hm : m ≤ 2^120) (hpos : 0 < m)
    (L : Finset (Fin m)) (half : L.card = m/2) (l r : List (Fin (m*257)))
    (ho : O.queryOrder = l ++ r) (hr : r.toFinset = keyBits 257 Lᶜ) :
    (2^240).choose (m/2) ≤ O.size ∧ 2^(120*(m/2)) ≤ O.size := by
  have hs := (secp256k1_batch_distinct_obdd_exp O hf hm hpos L half l r ho hr).trans
    (O.width_le_size ho)
  refine ⟨hs, ?_⟩
  rw [pow_mul]
  have hD : (m/2)*2^120 ≤ 2^240 := Nat.mul_le_mul_right _ (show m/2 ≤ 2^120 by omega)
  exact (pow_le_choose_groups _ _).trans ((Nat.choose_le_choose _ hD).trans hs)

open AC0Floor AC0ECBridge

/-- Three decision nodes suffice for XOR, while every De Morgan formula needs four leaves. -/
theorem bp_strict_leaf_size :
    ∃ P : BranchingProgram 2, P.eval = parityFn 2 ∧
      ∀ p : DeMorganFormula 2, p.eval = P.eval → P.size < p.leafSize := by
  let P : BranchingProgram 2 := ⟨[0, 1, 1],
    ((fun b => if b then .inl 1 else .inl 0),
     (fun b => .inr b), (fun b => .inr (!b)), ()), .inl 0⟩
  have he : P.eval = parityFn 2 := by decide
  refine ⟨P, he, fun p hp => ?_⟩
  have h := khrapchenko_parity_lower p (congrFun (hp.trans he))
  change 3 < _
  omega

/-- Equality on the codebook of an arbitrary alphabet. -/
theorem split_equality_obdd {α : Type} [Fintype α] [DecidableEq α] {w : ℕ}
    (enc : α → Cube w) (O : OBDD (2*w)) (hα : 2 ≤ Fintype.card α)
    (hf : ∀ z : Fin 2 → α, O.eval (pack (enc ∘ z)) = decide (z 0 = z 1))
    (l r : List (Fin (2*w))) (ho : O.queryOrder = l ++ r)
    (hr : r.toFinset = keyBits w ({0} : Finset (Fin 2))ᶜ) :
    Fintype.card α ≤ O.width l := by
  let D := {O with accept := fun s => !(O.accept s)}
  have hh (z : Fin 2 → α) : D.eval (pack (enc ∘ z)) = decide (Function.Injective z) := by
    change (!(O.eval (pack (enc ∘ z)))) = _
    rw [hf]
    have hinj : Function.Injective z ↔ z 0 ≠ z 1 := by
      constructor
      · intro hz he
        exact (by decide : (0 : Fin 2) ≠ 1) (hz he)
      · intro hn i j he
        fin_cases i <;> fin_cases j <;> first | rfl | exact (hn he).elim | exact (hn he.symm).elim
    simp [hinj]
  have hc := distinct_subfunctions enc D.eval hh ({0} : Finset (Fin 2)) hα (by decide)
  have hcut := obdd_width_ge_subfunc_count D l r ho
  rw [hr] at hcut
  change Fintype.card α ≤ D.width l
  simpa using hc.trans hcut

/-- The repository's full subgroup encoding uses the all-zero word for the identity. -/
theorem secp256k1_split_equality_obdd (O : OBDD (2*257))
    (hf : ∀ z : Fin 2 → Secp256k1.Subgroup, O.eval (pack (encodeCompressedSecpPoint ∘ z)) =
      decide (encodeCompressedSecpPoint (z 0) = encodeCompressedSecpPoint (z 1)))
    (l r : List (Fin (2*257))) (ho : O.queryOrder = l ++ r)
    (hr : r.toFinset = keyBits 257 ({0} : Finset (Fin 2))ᶜ) :
    Secp256k1.n ≤ O.width l := by
  classical
  rw [← Secp256k1.card_subgroup]
  apply split_equality_obdd encodeCompressedSecpPoint O _ _ l r ho hr
  · rw [Secp256k1.card_subgroup]; decide
  · intro z
    simpa only [encodeCompressedSecpPoint_injective.eq_iff] using hf z

/-- Genuine SEC1 public keys omit the identity. -/
theorem secp256k1_nonzero_split_equality_obdd (O : OBDD (2*257))
    (hf : ∀ z : Fin 2 → ↥(Finset.Icc 1 (Secp256k1.n-1)),
      O.eval (pack (fun j => encodeCompressedSecp (z j))) =
        decide (encodeCompressedSecp (z 0) = encodeCompressedSecp (z 1)))
    (l r : List (Fin (2*257))) (ho : O.queryOrder = l ++ r)
    (hr : r.toFinset = keyBits 257 ({0} : Finset (Fin 2))ᶜ) :
    Secp256k1.n-1 ≤ O.width l := by
  let enc (k : ↥(Finset.Icc 1 (Secp256k1.n-1))) := encodeCompressedSecp k.val
  have hi : Function.Injective enc := fun a b h =>
    Subtype.ext (encodeCompressedSecp_injOn a.property b.property h)
  have card : Fintype.card ↥(Finset.Icc 1 (Secp256k1.n-1)) = Secp256k1.n-1 := by
    simp [Nat.card_Icc]
  rw [← card]
  apply split_equality_obdd enc O _ _ l r ho hr
  · rw [card]; decide
  · intro z
    have he := hf z
    change O.eval (pack (enc ∘ z)) = decide (enc (z 0) = enc (z 1)) at he
    simpa only [hi.eq_iff] using he

theorem secp256k1_equality_memory_bits {width bits : ℕ}
    (hw : Secp256k1.n - 1 ≤ width) (hb : width ≤ 2^bits) : 256 ≤ bits := by
  by_contra! h
  have hpow : 2^bits ≤ 2^255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 2^255 < Secp256k1.n-1 := by decide
  omega

private theorem two_residuals {f : Cube n → Bool} (B : Finset (Fin n)) (x y : Cube n)
    (ha : ∀ i ∈ B, x i = y i) (hf : f x ≠ f y) : 2 ≤ subfuncCount f B := by
  classical
  let res (u : Cube n) := fun z => f (blockInput B u z)
  have mem (u : Cube n) : res u ∈ subfunctions f B :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  apply Finset.one_lt_card.mpr
  refine ⟨_, mem x, _, mem y, fun eq => hf ?_⟩
  have h := congrFun eq x
  have hxx : blockInput B x x = x := by funext i; simp [blockInput]
  have hyx : blockInput B y x = y := by
    funext i; by_cases hi : i ∈ B <;> simp [blockInput, hi, ha]
  simpa only [res, hxx, hyx] using h

/-- Both cuts between the sign and the x-coordinate require at least one bit of memory. -/
theorem secp256k1_lsb_obdd_cut (O : OBDD 257)
    (hf : ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1),
      O.eval (encodeCompressedSecp k) = decide (k%2 = 1))
    (l r : List (Fin 257)) (ho : O.queryOrder = l ++ r)
    (hr : r.toFinset = {256} ∨ r.toFinset = ({256} : Finset (Fin 257))ᶜ) :
    2 ≤ O.width l := by
  apply le_trans _ (obdd_width_ge_subfunc_count O l r ho)
  rcases hr with hr | hr <;> rw [hr]
  · obtain ⟨k, hk, sk, bk⟩ := secp256k1_all_four_sign_lsb_classes false false
    obtain ⟨j, hj, sj, bj⟩ := secp256k1_all_four_sign_lsb_classes false true
    apply two_residuals _ (encodeCompressedSecp k) (encodeCompressedSecp j)
    · intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact sk.trans sj.symm
    · rw [hf _ hk, hf _ hj, bk, bj]; decide
  · apply two_residuals _ (encodeCompressedSecp 1) (encodeCompressedSecp (Secp256k1.n-1))
    · intro i hi
      have hn : i ≠ 256 := by simpa using hi
      rw [encodeCompressedSecp_neg (by decide) (by decide)]; simp [hn]
    · rw [hf 1 (Finset.mem_Icc.mpr (by decide)), hf _ (Finset.mem_Icc.mpr (by decide))]; decide

/-- Every nonempty prefix contains a sensitive x-coordinate, in any bit order. -/
theorem secp256k1_curve_membership_obdd_cut (O : OBDD 256)
    (hf : O.eval = MAJ3SpectralPush.isValidSecpXBool) (l r : List (Fin 256))
    (ho : O.queryOrder = l ++ r) (j : Fin 256) (hj : j ∉ r) : 2 ≤ O.width l := by
  obtain ⟨x, _, _, _, _, h⟩ := MAJ3SpectralPush.secp256k1_isValidSecpX_all_256_coords_sensitive j
  apply le_trans _ (obdd_width_ge_subfunc_count O l r ho)
  rw [hf]
  apply two_residuals _ x _ _ h
  intro i hi
  have hne : i ≠ j := fun he => hj (he ▸ List.mem_toFinset.mp hi)
  simp [PTFSensitivityFloor.flip, hne]

end RhoFloor.BranchingProgramFloor
