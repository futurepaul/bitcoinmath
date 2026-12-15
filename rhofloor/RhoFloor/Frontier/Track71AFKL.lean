module

public import RhoFloor.Frontier.Track71Circuit

@[expose] public section

namespace RhoFloor.Track71
open Finset
export BoolCircuit (eval ComputesShift computesShift_outWire_injective balancedGraph
  balanced_degree balanced_edges)

variable {n ctrl : ℕ} {V : Type}

/-- A one-use protocol on an undirected graph. At time t a node broadcasts
one bit to higher-time neighbors. Its only inputs are its own source bits
and the bits broadcast by earlier neighbors. Ties do not communicate. -/
structure BitProtocol [DecidableEq V] (G : UGraph V) (D : Fin n → V × V) where
  time : V → ℕ
  compute : V → (Fin n → Bool) → (V → Bool) → Bool
  bit : (Fin n → Bool) → V → Bool
  causal : ∀ x v, bit x v = compute v
    (fun i => if (D i).1 = v then x i else false)
    (fun w => if G.adj w v ∧ time w < time v then bit x w else false)
  recover : ∀ x i, bit x (D i).2 = x i

/-- One-bit, unit-capacity consequence of Li–Li (intended domain `0 < α`; `α = 0` is vacuous). -/
def UndirNetCodingHyp (α : ℚ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (G : UGraph V) (D : Fin n → V × V),
    BitProtocol G D → Nonempty (MCFlow G D (1 / α))

namespace BoolCircuit

variable (C : BoolCircuit n ctrl)

def inputNode (i : Fin n) : C.Node := .inl (.inl (.inl i))
def outputNode (j : Fin n) : C.Node := .inl (C.outWire j)
def demands (k i : Fin n) := (C.inputNode i, C.outputNode (i - k))

noncomputable def localGate (y : Fin ctrl → Bool) (v : C.Node)
    (data : Fin n → Bool) (recv : C.Node → Bool) : Bool :=
  match v with
  | .inl (.inl (.inl i)) => data i
  | .inl (.inl (.inr j)) => y j
  | .inl (.inr g) => C.gate g (recv (.inr (g,false))) (recv (.inr (g,true)))
  | .inr a => recv (C.parent a)

noncomputable def shiftProtocol {enc : Fin n → Fin ctrl → Bool}
    (hc : C.ComputesShift enc) (k : Fin n) :
    BitProtocol C.balancedGraph (C.demands k) where
  time := C.time
  compute := C.localGate (enc k)
  bit x z := C.eval x (enc k) (C.origin z)
  causal := by
    intro x z
    rcases z with ((i|j)|g)|a
    · simp [localGate,origin,eval,demands,inputNode]
    · simp [localGate,origin,eval]
    · have hl (b : Bool) : C.balancedGraph.adj (.inr (g,b)) (.inl (.inr g)) ∧
          C.time (.inr (g,b)) < C.time (.inl (.inr g)) :=
        ⟨Or.inl (Or.inr ⟨(g,b),rfl,rfl⟩),C.target_time (g,b)⟩
      simp only [localGate,hl,true_and,↓reduceIte,origin,source,eval]
    · have hl : C.balancedGraph.adj (C.parent a) (.inr a) ∧
          C.time (C.parent a) < C.time (.inr a) :=
        ⟨Or.inl (Or.inl ⟨a,rfl,rfl⟩),C.parent_time a⟩
      rw [localGate,ite_eq_left hl,(C.parent_spec a).1]
      rfl
  recover := by
    intro x i
    have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt k.isLt)⟩
    change C.eval x (enc k) (C.outWire (i - k)) = x i
    rw [hc, sub_add_cancel]

theorem balanced_bounds : MaxDeg C.balancedGraph 4 ∧
    #(edgeSet C.balancedGraph) ≤ 4 * C.size + 2 * n :=
  ⟨fun v => (C.balanced_degree v).trans (by decide),
   C.balanced_edges.trans (Nat.le_add_right _ _)⟩

end BoolCircuit

variable {α : ℚ} {C : BoolCircuit n ctrl} {enc : Fin n → Fin ctrl → Bool}

theorem afkl_strong (ha : 0 < α) (net : UndirNetCodingHyp α) (hc : C.ComputesShift enc)
    {d : ℕ} (hn : 4 * 3^d ≤ n) :
    (n : ℚ) * (d + 1) ≤ (2 * α) * (4 * C.size) := by
  have hv : Function.Injective C.outputNode :=
    fun _ _ h => C.computesShift_outWire_injective hc (Sum.inl.inj h)
  obtain ⟨k,hk⟩ := cyclic_shift_averaging C.balanced_bounds.1 hn C.inputNode hv
  obtain ⟨F⟩ := net C.balancedGraph (C.demands k) (C.shiftProtocol hc k)
  let L := ∑ i, clippedDist C.balancedGraph d (C.inputNode i) (C.outputNode (i - k))
  have hf : (1 / α) * L ≤ (4 : ℚ) * C.size :=
    (flow_capacity F d).trans (by exact_mod_cast C.balanced_edges)
  have h1 : (n : ℚ) * (d + 1) ≤ 2 * L := by exact_mod_cast hk
  field_simp at hf
  linarith

theorem afkl_shift_circuit_lower_bound (ha : 0 < α) (net : UndirNetCodingHyp α)
    (hc : C.ComputesShift enc) {d : ℕ} (hn : 4 * 3^d ≤ n) :
    (n : ℚ) * (d + 1) ≤ (2 * α) * (4 * C.size + 2 * n) :=
  (afkl_strong ha net hc hn).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem afkl_shift_circuit_omega_n_log_n (ha : 0 < α) (net : UndirNetCodingHyp α)
    (hc : C.ComputesShift enc) (hn : 4 ≤ n) :
    (n : ℚ) * (Nat.log 3 (n / 4) + 1) ≤ (2 * α) * (4 * C.size + 2 * n) := by
  apply afkl_shift_circuit_lower_bound ha net hc
  have := Nat.pow_log_le_self 3 (x := n / 4) (by omega)
  omega

end RhoFloor.Track71
