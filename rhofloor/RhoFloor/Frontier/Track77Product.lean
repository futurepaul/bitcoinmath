module

public import RhoFloor.Frontier.Track71AFKL

@[expose] public section

namespace RhoFloor.Track77
open Track71 Finset

variable {n ctrl : ℕ} {V : Type} [DecidableEq V]

abbrev Messages (n : ℕ) := Fin n → Fin n → Bool

/-- One independent bit per ordered pair, one broadcast of width n per node.
Each neighbor can use only the broadcast of an earlier vertex. -/
structure ProductProtocol (G : UGraph V) (X Y : Fin n → V) where
  time : V → ℕ
  compute : V → Messages n → (V → Fin n → Bool) → Fin n → Bool
  word : Messages n → V → Fin n → Bool
  causal : ∀ m v, word m v = compute v
    (fun i j => if X i = v then m i j else false)
    (fun w k => if G.adj w v ∧ time w < time v then word m w k else false)
  decode : Fin n → Fin n → (Fin n → Bool) → Bool
  recover : ∀ m i j, decode i j (word m (Y j)) = m i j

def productPairs (X Y : Fin n → V) (ij : Fin n × Fin n) := (X ij.1, Y ij.2)

/-- Only the rate-one consequence on degree at most four, with weight 1/n
per commodity. No premise about arbitrary matching demands. -/
def ProductLiLi (α : ℚ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] {k : ℕ} [NeZero k]
    (G : UGraph W) (X Y : Fin k → W), MaxDeg G 4 → Function.Injective X →
    Function.Injective Y → ProductProtocol G X Y →
    Nonempty (MCFlow G (productPairs X Y) ((1 / α) / k))

section
variable [NeZero n] {G : UGraph V} {X Y : Fin n → V}

def slice (m : Messages n) (k i : Fin n) := m i (i - k)

/-- Multiplex Track 71 protocols coordinatewise, with no change of orientation. -/
def parallelShifts (t : V → ℕ)
    (P : ∀ k : Fin n, BitProtocol G (fun i => (X i, Y (i - k))))
    (same : ∀ k, (P k).time = t) : ProductProtocol G X Y where
  time := t
  word m v k := (P k).bit (slice m k) v
  compute v data recv k := (P k).compute v (slice data k) (fun w => recv w k)
  causal := by
    intro m v
    funext k
    exact (P k).causal (slice m k) v |>.trans (by rw [same]; rfl)
  decode i j w := w (i - j)
  recover := by
    intro m i j
    have h := (P (i - j)).recover (slice m (i - j)) i
    simpa only [slice, sub_sub_cancel] using h

variable {C : BoolCircuit n ctrl} {enc : Fin n → Fin ctrl → Bool}

noncomputable def circuitProduct (hc : C.ComputesShift enc) :
    ProductProtocol C.balancedGraph C.inputNode C.outputNode :=
  parallelShifts C.time (C.shiftProtocol hc) (fun _ => rfl)

theorem shift_universal_product (hc : C.ComputesShift enc) :
    ∃ P : ProductProtocol C.balancedGraph C.inputNode C.outputNode,
      P.time = C.time ∧ ∀ m i j, P.word m (C.outputNode j) (i - j) = m i j :=
  ⟨circuitProduct hc, rfl, (circuitProduct hc).recover⟩

end

theorem product_distance [Fintype V] {G : UGraph V} {X Y : Fin n → V}
    {d : ℕ} (hd : MaxDeg G 4) (hn : 4 * 3^d ≤ n) (hy : Function.Injective Y) :
    n * (n * (d + 1)) ≤
      2 * ∑ ij, clippedDist G d (productPairs X Y ij).1 (productPairs X Y ij).2 := by
  rw [Fintype.sum_prod_type, mul_sum]
  simpa only [productPairs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => row_distance hd hn (X i) hy)

variable {C : BoolCircuit n ctrl} {enc : Fin n → Fin ctrl → Bool} {α : ℚ}

theorem product_afkl (ha : 0 < α) (net : ProductLiLi α) (hc : C.ComputesShift enc)
    {d : ℕ} (hn : 4 * 3^d ≤ n) :
    (n : ℚ) * (d + 1) ≤ 8 * α * C.size := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have : NeZero n := ⟨hp.ne'⟩
  have hy : Function.Injective C.outputNode :=
    fun _ _ h => C.computesShift_outWire_injective hc (Sum.inl.inj h)
  have hx : Function.Injective C.inputNode :=
    fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
  obtain ⟨F⟩ := net _ _ _ C.balanced_bounds.1 hx hy (circuitProduct hc)
  let D := productPairs C.inputNode C.outputNode
  let L := ∑ ij, clippedDist C.balancedGraph d (D ij).1 (D ij).2
  have hf : 1 / α / (n : ℚ) * L ≤ 4 * (C.size : ℚ) :=
    (flow_capacity F d).trans (by exact_mod_cast C.balanced_edges)
  have hl : (n : ℚ) * (n * (d + 1)) ≤ 2 * L := by
    exact_mod_cast product_distance (X := C.inputNode) C.balanced_bounds.1 hn hy
  have hn' : (0 : ℚ) < n := by exact_mod_cast hp
  field_simp at hf
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem product_afkl_log (ha : 0 < α) (net : ProductLiLi α)
    (hc : C.ComputesShift enc) (hn : 4 ≤ n) :
    (n : ℚ) * (Nat.log 3 (n / 4) + 1) ≤ 8 * α * C.size := by
  apply product_afkl ha net hc
  have := Nat.pow_log_le_self 3 (x := n / 4) (by omega)
  omega

end RhoFloor.Track77
