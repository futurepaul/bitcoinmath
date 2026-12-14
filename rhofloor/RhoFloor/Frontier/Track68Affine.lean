module

public import RhoFloor.Frontier.Track68Rank

/-! A strict separation for all binary inner products with at least two pairs. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {m n t : ℕ}

def IP (m : ℕ) (x : Input (m+m)) :=
  ∑ i : Fin m, x (Fin.castAdd m i) * x (Fin.natAdd m i)

def ipKernel (m : ℕ) : Kernel (m+m) :=
  Fin.addCases (fun i x _ => x (Fin.natAdd m i)) (fun i _ y => y (Fin.castAdd m i))

theorem ip_member : ipKernel m ∈ MKW (IP m) := by
  intro x y
  rw [Fin.sum_univ_add, IP, IP, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ipKernel, Fin.addCases_left, Fin.addCases_right]
  rw [← CharTwo.sub_eq_add (x _), ← CharTwo.sub_eq_add (x _),
    ← CharTwo.sub_eq_add (x _ * x _) (y _ * y _)]
  ring

def Affine (f : Input n → Bit) := ∃ c : Bit, ∃ a : Input n, ∀ x, f x = c + a ⬝ᵥ x

def AffineDet (f : Input n → Bit) (s : ℕ) :=
  ∃ A B : Fin n → Input n → Matrix (Fin s) (Fin s) Bit,
    (∀ k i j, Affine (fun x => A k x i j) ∧ Affine (fun y => B k y i j)) ∧
    (fun k x y => (A k x + B k y).det) ∈ MKW f

theorem ip_affine : AffineDet (IP m) 1 := by
  let A := fun k (x : Input (m+m)) => of fun (_ _ : Fin 1) => ipKernel m k x 0
  let B := fun k (y : Input (m+m)) => of fun (_ _ : Fin 1) => ipKernel m k 0 y
  have zero : Affine (fun _ : Input (m+m) => 0) := ⟨0,0,fun _ => by simp⟩
  have coord : ∀ i, Affine (fun x : Input (m+m) => x i) :=
    fun i => ⟨0,Pi.single i 1,fun _ => by simp⟩
  refine ⟨A,B,?_,?_⟩
  · intro k i j
    induction k using Fin.addCases <;> simp only [A, B, of_apply, ipKernel, Fin.addCases_left,
      Fin.addCases_right, Pi.zero_apply]
    · exact ⟨coord _,zero⟩
    · exact ⟨zero,coord _⟩
  · have e : (fun k x y => (A k x + B k y).det) = ipKernel m := by
      funext k x y
      induction k using Fin.addCases <;> simp only [A,B,ipKernel,det_unique,Matrix.add_apply,of_apply,
        Fin.addCases_left,Fin.addCases_right,Pi.zero_apply,add_zero,zero_add]
    rw [e]
    exact ip_member

def Net.signature (C : Net n t Bit) (x : Input n) : Input t × Input t :=
  (fun i => (C.a i).inp ⬝ᵥ x, fun i => (C.b i).inp ⬝ᵥ x)

theorem Net.constant_difference (C : Net n t Bit) (h : C.Legal) {d : Input n}
    (hd : C.signature d = 0) (x : Input n) :
    C.eval (x+d) - C.eval x = C.out.inp ⬝ᵥ d := by
  have ha : ∀ i, (C.a i).inp ⬝ᵥ d = 0 := congrFun (congrArg Prod.fst hd)
  have hb : ∀ i, (C.b i).inp ⬝ᵥ d = 0 := congrFun (congrArg Prod.snd hd)
  have hw : C.run x = C.run (x+d) := by
    apply C.unique h
    intro i
    rw [C.run_fixed h x i]
    simp [Port.eval, dotProduct_add, ha, hb]
  rw [Net.eval, Net.eval, ← hw, Port.difference, sub_self, dotProduct_zero, add_zero,
    add_sub_cancel_left]

theorem ip_nondegenerate (d : Input (m+m)) (h : ∀ x, IP m (x+d) - IP m x =
    IP m (0+d) - IP m 0) : d = 0 := by
  have pair : ∀ x : Input (m+m), ∑ i : Fin m,
      (x (Fin.castAdd m i) * d (Fin.natAdd m i) +
      d (Fin.castAdd m i) * x (Fin.natAdd m i)) = 0 := by
    intro x
    have hx := sub_eq_zero.mpr (h x)
    refine Eq.trans ?_ hx
    simp only [IP, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.zero_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext j
  induction j using Fin.addCases with
  | left i =>
    simpa only [Fin.addCases_left, Fin.addCases_right, Pi.single_apply, mul_ite, ite_mul,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply]
      using pair (Fin.addCases (fun _ => 0) (Pi.single i 1))
  | right i =>
    simpa only [Fin.addCases_left, Fin.addCases_right, Pi.single_apply, mul_ite, ite_mul,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply]
      using pair (Fin.addCases (Pi.single i 1) (fun _ => 0))

theorem ip_lower (C : Net (m+m) t Bit) (h : C.Legal) (he : C.eval = IP m) : m ≤ t := by
  have inj : Function.Injective C.signature := by
    intro x y e
    have hd : C.signature (x-y) = 0 := by
      have eq : C.signature (x-y) = C.signature x - C.signature y := by
        ext <;> simp [Net.signature, dotProduct_sub]
      rw [eq,e,sub_self]
    apply sub_eq_zero.mp
    apply ip_nondegenerate
    intro v
    rw [← he,C.constant_difference h hd, C.constant_difference h hd]
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Input, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card,
    ← pow_add, Nat.pow_le_pow_iff_right (show 1 < 2 by decide)] at bound
  omega

def ipCircuit (m : ℕ) : Net (m+m) m Bit :=
  ⟨fun i => ⟨0,Pi.single (Fin.castAdd m i) 1,0⟩,
   fun i => ⟨0,Pi.single (Fin.natAdd m i) 1,0⟩, ⟨0,0,1⟩⟩

theorem ip_upper : (ipCircuit m).Legal ∧ (ipCircuit m).eval = IP m := by
  have h : (ipCircuit m).Legal := by intro i j _; exact ⟨rfl,rfl⟩
  refine ⟨h,?_⟩
  funext x
  have hw := (ipCircuit m).run_fixed h x
  unfold Net.eval
  change (0 : Bit) + (0 : Input (m+m)) ⬝ᵥ x + (1 : Input m) ⬝ᵥ _ = _
  rw [zero_dotProduct, zero_add, zero_add, one_dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simpa [ipCircuit, Port.eval] using hw i

theorem affine_separation (hm : 1 < m) :
    AffineDet (IP m) 1 ∧ ((ipCircuit m).Legal ∧ (ipCircuit m).eval = IP m) ∧
    ∀ s, ∀ C : Net (m+m) s Bit, C.Legal → C.eval = IP m → 1 < s :=
  ⟨ip_affine, ip_upper, fun _ C h he => hm.trans_le (ip_lower C h he)⟩

end RhoFloor.Track68
