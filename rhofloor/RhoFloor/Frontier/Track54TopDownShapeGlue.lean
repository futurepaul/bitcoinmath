module

public import Mathlib
public import RhoFloor.NaturalProofs
public import RhoFloor.ComplexityBridge

@[expose] public section

/-! Quadratic flags, the formula and affine ceilings, and elimination of gate variables. -/
noncomputable section
namespace RhoFloor.Frontier.Track54
open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.ComplexityBridge

abbrev F := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F
abbrev BFun (n : ℕ) := Vec n → F
abbrev Space (n : ℕ) := Submodule F (BFun n)

-- Same affine-mask presentation as the lightweight Track 40 core.
structure MCAffine (k : ℕ) where
  const : F
  mask : Vec k

variable {n k s m : ℕ}

def MCAffine.eval (a : MCAffine k) (x : Vec k) := a.const + ∑ i, a.mask i * x i

structure MCGate (n g : ℕ) where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

structure MCCircuit (n m : ℕ) where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires : ∀ {g}, MCProgram n g → Vec n → Vec (n + g)
  | 0, .empty, x => x
  | _ + 1, .gate p l, x =>
    let w := p.allWires x
    Fin.snoc w (l.lhs.eval w * l.rhs.eval w)

def MCCircuit.eval (C : MCCircuit n m) (x : Vec n) (j : Fin m) :=
  (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes1 (C : MCCircuit n 1) (f : BFun n) := ∀ x, C.eval x 0 = f x

def wireSpace (p : MCProgram n s) : Space n where
  carrier := {f | ∃ a : MCAffine (n+s), (fun x => a.eval (p.allWires x)) = f}
  zero_mem' := ⟨⟨0,0⟩, by ext x; simp [MCAffine.eval]⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨⟨a.const + b.const, a.mask + b.mask⟩, ?_⟩
    ext x
    simp only [MCAffine.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    refine ⟨⟨c * a.const, c • a.mask⟩, ?_⟩
    ext x
    simp [MCAffine.eval, mul_add, Finset.mul_sum, mul_assoc]

def affineSubspace (n : ℕ) : Space n := wireSpace .empty

def extend (W : Space n) (z : BFun n) : Space n := W ⊔ Submodule.span F {z}

lemma extend_mem (W : Space n) (z : BFun n) : z ∈ extend W z :=
  (le_sup_right : Submodule.span F {z} ≤ extend W z) (Submodule.subset_span rfl)

private lemma eval_snoc (a : MCAffine (n + (s+1))) (w : Vec (n+s)) (t : F) :
    a.eval (Fin.snoc w t) = a.const + (∑ i : Fin (n+s), a.mask i.castSucc * w i) +
      a.mask (Fin.last (n+s)) * t := by
  unfold MCAffine.eval
  change a.const + (∑ i : Fin ((n+s)+1), a.mask i * Fin.snoc (α := fun _ => F) w t i) = _
  rw [Fin.sum_univ_castSucc]
  simp [add_assoc]

theorem wireSpace_gate (p : MCProgram n s) (l : MCGate n s) :
    wireSpace (p.gate l) = extend (wireSpace p)
      ((l.lhs.eval ∘ p.allWires) * (l.rhs.eval ∘ p.allWires)) := by
  ext f
  rw [extend, Submodule.mem_sup]
  constructor
  · rintro ⟨a,rfl⟩
    let b : MCAffine (n+s) := ⟨a.const, fun i => a.mask i.castSucc⟩
    refine ⟨_, ⟨b,rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨a.mask (Fin.last (n+s)),rfl⟩, ?_⟩
    funext x
    simp only [MCProgram.allWires, eval_snoc]
    simp [MCAffine.eval, b]
  · rintro ⟨_, ⟨b,rfl⟩, z, hz, rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨⟨b.const, Fin.snoc b.mask c⟩, ?_⟩
    funext x
    simp only [MCProgram.allWires, eval_snoc]
    simp [MCAffine.eval]

structure StratifiedCircuitObstruction (n : ℕ) (α : Type*) [Preorder α] where
  phi : Space n → α
  phiTgt : BFun n → α
  baseBound : α
  step : α → α
  step_mono : Monotone step
  step_infl : baseBound ≤ step baseBound
  base_le : phi (affineSubspace n) ≤ baseBound
  gate_step : ∀ W u v, u ∈ W → v ∈ W → phi (extend W (u*v)) ≤ step (phi W)
  tgt_pullback : ∀ W f, f ∈ W → phiTgt f ≤ phi W

variable {α : Type*} [Preorder α]

theorem stratified_obstruction_mc_lb (O : StratifiedCircuitObstruction n α) (f : BFun n)
    (hsep : ¬ O.phiTgt f ≤ O.step^[s] O.baseBound)
    (C : MCCircuit n 1) (hC : C.computes1 f) : s < C.mcSize := by
  have h : ∀ {g} (p : MCProgram n g), O.phi (wireSpace p) ≤ O.step^[g] O.baseBound := by
    intro g p
    induction p with
    | empty => exact O.base_le
    | gate p l ih =>
      rw [wireSpace_gate, Function.iterate_succ_apply']
      exact (O.gate_step (wireSpace p) (l.lhs.eval ∘ p.allWires) (l.rhs.eval ∘ p.allWires) ⟨l.lhs,rfl⟩ ⟨l.rhs,rfl⟩).trans (O.step_mono ih)
  by_contra! hs
  exact hsep (((O.tgt_pullback (wireSpace C.program) f ⟨C.outputs 0, funext hC⟩).trans
    (h C.program)).trans (O.step_mono.monotone_iterate_of_le_map O.step_infl hs))

/-- Downward closure retains the joint availability of every pair of inputs. -/
def flagClosure (n : ℕ) : StratifiedCircuitObstruction n (Set (Space n)) where
  phi W := Set.Iic W
  phiTgt f := {Submodule.span F {f}}
  baseBound := Set.Iic (affineSubspace n)
  step S := {V | ∃ W ∈ S, ∃ u ∈ W, ∃ v ∈ W, V ≤ extend W (u*v)}
  step_mono := by
    rintro S T h V ⟨W,hW,u,hu,v,hv,hV⟩
    exact ⟨W,h hW,u,hu,v,hv,hV⟩
  step_infl := fun W h => ⟨W,h,0,W.zero_mem,0,W.zero_mem,le_sup_left⟩
  base_le := le_rfl
  gate_step := fun W u v hu hv _ h => ⟨W,Set.mem_Iic.mpr le_rfl,u,hu,v,hv,h⟩
  tgt_pullback := by
    intro W f hf
    exact Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hf))

theorem stratified_obstruction_universal_exact (f : BFun n) (s : ℕ) :
    (flagClosure n).phiTgt f ≤ (flagClosure n).step^[s] (flagClosure n).baseBound ↔
      ∃ C : MCCircuit n 1, C.computes1 f ∧ C.mcSize ≤ s := by
  constructor
  · have aux : ∀ t, ∀ W ∈ (flagClosure n).step^[t] (flagClosure n).baseBound,
        ∃ p : MCProgram n t, W ≤ wireSpace p := by
      intro t
      induction t with
      | zero => exact fun _ h => ⟨.empty,h⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rintro V ⟨W,hW,u,hu,v,hv,hV⟩
        obtain ⟨p,hp⟩ := ih W hW
        obtain ⟨a,rfl⟩ := hp hu
        obtain ⟨b,rfl⟩ := hp hv
        refine ⟨p.gate ⟨a,b⟩, ?_⟩
        rw [wireSpace_gate]
        exact hV.trans (sup_le_sup_right hp _)
    intro h
    obtain ⟨p,hp⟩ := aux s _ (h (Set.mem_singleton _))
    obtain ⟨a,ha⟩ := (Submodule.span_singleton_le_iff_mem _ _).mp hp
    exact ⟨⟨s,p,fun _ => a⟩,congrFun ha,le_rfl⟩
  · rintro ⟨C,hC,hs⟩
    exact of_not_not fun h => (stratified_obstruction_mc_lb _ f h C hC).not_ge hs

theorem flagClosure_separates_and :
    ¬ (flagClosure 2).phiTgt (fun x => x 0 * x 1) ≤ (flagClosure 2).baseBound := by
  intro h
  have ht : Submodule.span F {(fun x : Vec 2 => x 0 * x 1)} ≤ affineSubspace 2 :=
    h (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := (Submodule.span_singleton_le_iff_mem _ _).mp ht
  have hv (x y : F) : a.const + (a.mask 0 * x + a.mask 1 * y) = x*y := by
    simpa [MCAffine.eval,MCProgram.allWires,Fin.sum_univ_two] using congrFun ha ![x,y]
  have h0 : a.const = 0 := by simpa using hv 0 0
  have h1 : a.mask 0 = 0 := by simpa [h0] using hv 1 0
  have h2 : a.mask 1 = 0 := by simpa [h0] using hv 0 1
  simpa [h0,h1,h2] using hv 1 1

def bit (b : Bool) : F := if b then 1 else 0

def liftBool (f : (Fin n → Bool) → Bool) : BFun n :=
  fun x => bit (f fun i => decide (x i = 1))

private lemma affine_one : (1 : BFun n) ∈ affineSubspace n :=
  ⟨⟨1,0⟩, by funext x; simp [MCAffine.eval]⟩

private lemma affine_input (i : Fin n) : (fun x => x i) ∈ affineSubspace n :=
  ⟨⟨0,fun j => if j = i then 1 else 0⟩, by
    funext x
    change (0 : F) + ∑ j, (if j = i then (1 : F) else 0) * x j = x i
    simp⟩

private lemma bool_step (p : Program Boolean.signature n s) (l : Line Boolean.signature n s)
    (W : Space n) (ho : 1 ∈ W)
    (hw : ∀ w, liftBool (fun x => p.trace Boolean.interpretation x w) ∈ W) :
    ∃ u ∈ W, ∃ v ∈ W, liftBool (fun x => l.eval Boolean.interpretation x
      (p.eval Boolean.interpretation x)) ∈ extend W (u*v) := by
  rcases l with ⟨op,w⟩
  cases op with
  | const b =>
    refine ⟨0,W.zero_mem,0,W.zero_mem, (le_sup_left : W ≤ extend W _) ?_⟩
    cases b
    · exact W.zero_mem
    · exact ho
  | not =>
    refine ⟨0,W.zero_mem,0,W.zero_mem, (le_sup_left : W ≤ extend W _) ?_⟩
    convert W.add_mem ho (hw (w 0)) using 1
    funext x
    change bit (!(p.trace _ _ (w 0))) = 1 + bit (p.trace _ _ (w 0))
    cases p.trace Boolean.interpretation (fun i => decide (x i = 1)) (w 0) <;> decide
  | and => exact ⟨_,hw (w 0),_,hw (w 1),by
      convert extend_mem W _ using 1
      funext x
      change bit (p.trace _ _ (w 0) && p.trace _ _ (w 1)) = bit _ * bit _
      exact (show ∀ x y, bit (x && y) = bit x * bit y by decide) _ _⟩
  | or =>
    let u := liftBool (fun x => p.trace Boolean.interpretation x (w 0))
    let v := liftBool (fun x => p.trace Boolean.interpretation x (w 1))
    refine ⟨u,hw _,v,hw _,?_⟩
    have h : W ≤ extend W (u*v) := le_sup_left
    convert (extend W (u*v)).add_mem (h (W.add_mem (hw (w 0)) (hw (w 1))))
      (extend_mem W (u*v)) using 1
    funext x
    change bit (p.trace _ _ (w 0) || p.trace _ _ (w 1)) = (bit _ + bit _) + bit _ * bit _
    exact (show ∀ x y, bit (x || y) = bit x + bit y + bit x * bit y by decide) _ _

theorem bool_program_flag (p : Program Boolean.signature n s) :
    ∃ q : MCProgram n s, 1 ∈ wireSpace q ∧
      ∀ w, liftBool (fun x => p.trace Boolean.interpretation x w) ∈ wireSpace q := by
  induction p with
  | empty =>
    refine ⟨.empty,affine_one,?_⟩
    rintro (i|i)
    · change liftBool _ ∈ affineSubspace n
      convert affine_input i using 1
      funext x
      change bit (decide (x i = 1)) = x i
      exact (show ∀ a : F, bit (decide (a = 1)) = a by decide) _
    · exact Fin.elim0 i
  | gate p l ih =>
    obtain ⟨q,ho,hw⟩ := ih
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩ := bool_step p l _ ho hw
    refine ⟨q.gate ⟨a,b⟩,?_⟩
    rw [wireSpace_gate]
    refine ⟨(le_sup_left : wireSpace q ≤ extend _ _) ho, ?_⟩
    rintro (i|i)
    · exact (le_sup_left : wireSpace q ≤ extend _ _) (hw (.input i))
    · cases i using Fin.lastCases with
      | last => simpa only [extend, Function.comp_def, liftBool, Program.trace, Wire.elim, Program.eval_gate_last] using h
      | cast i =>
        simpa only [extend, Function.comp_def, liftBool, Program.trace, Wire.elim, Program.eval_gate_castSucc] using
          (le_sup_left : wireSpace q ≤ extend _ ((a.eval ∘ q.allWires)*(b.eval ∘ q.allWires)))
            (hw (.gate i))

theorem stratified_obstruction_superpoly_not_ppoly (f : ∀ n, (Fin n → Bool) → Bool)
    (O : ∀ n, StratifiedCircuitObstruction n α)
    (h : ∀ c d : ℕ, ∃ n, ¬ (O n).phiTgt (liftBool (f n)) ≤
      (O n).step^[c * n ^ d + c] (O n).baseBound) :
    ¬ HasPolySizeCircuits id f := by
  rintro ⟨c,d,hpoly⟩
  obtain ⟨n,hn⟩ := h c d
  obtain ⟨C,hs,hC⟩ := hpoly n
  obtain ⟨q,_,hw⟩ := bool_program_flag C.program
  obtain ⟨a,ha⟩ := hw (C.outputs 0)
  have he : (fun x => C.program.trace Boolean.interpretation x (C.outputs 0)) = f n :=
    funext hC
  rw [he] at ha
  exact (stratified_obstruction_mc_lb (O n) _ hn ⟨C.size,q,fun _ => a⟩ (congrFun ha)).not_ge hs

section Ceilings
open MvPolynomial

def diamond : ℕ → MvPolynomial Bool ℤ × MvPolynomial Bool ℤ
  | 0 => (X false,X true)
  | d+1 =>
    let (u,v) := diamond d
    ((u+v)*u,(u+v)*v)

theorem diamond_formula_ceiling (d : ℕ) :
    (diamond d).1.totalDegree = 2^d ∧ (3 ≤ d → 2*d < 2^d) := by
  have h : ∀ i, (diamond i).1.totalDegree = 2^i ∧
      ((diamond i).1 + (diamond i).2).totalDegree = 2^i := by
    intro i
    induction i with
    | zero =>
      have hn : (X false + X true : MvPolynomial Bool ℤ) ≠ 0 := by
        intro he
        simpa using congrArg (eval fun _ => (1 : ℤ)) he
      exact ⟨by simp [diamond], (show IsHomogeneous (X false + X true : MvPolynomial Bool ℤ) 1
        from (isHomogeneous_X _ _).add (isHomogeneous_X _ _)).totalDegree hn⟩
    | succ i ih =>
      obtain ⟨hu,hw⟩ := ih
      have nz : ∀ p : MvPolynomial Bool ℤ, p.totalDegree = 2^i → p ≠ 0 := by
        rintro _ h rfl
        simp at h
        exact (by positivity : 0 < (2:ℕ)^i).ne h
      simp only [diamond, ← mul_add, totalDegree_mul_of_isDomain (nz _ hw) (nz _ hu),
        totalDegree_mul_of_isDomain (nz _ hw) (nz _ hw), hu, hw, pow_succ, mul_two, and_self]
  refine ⟨(h d).1, ?_⟩
  intro hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

theorem vector_space_functor_cap (φ : Space n → ℕ)
    (step : ∀ W z, φ (extend W z) ≤ φ W + 1) (f : Fin m → BFun n) :
    ∃ W, affineSubspace n ≤ W ∧ (∀ i, f i ∈ W) ∧ φ W ≤ φ (affineSubspace n) + m := by
  induction m with
  | zero => exact ⟨_,le_rfl,fun i => Fin.elim0 i,le_rfl⟩
  | succ m ih =>
    obtain ⟨W,hW,hf,h⟩ := ih (fun i => f i.succ)
    refine ⟨extend W (f 0),hW.trans le_sup_left,?_,(step _ _).trans (Nat.add_le_add_right h 1)⟩
    intro i
    cases i using Fin.cases with
    | zero => exact extend_mem _ _
    | succ i => exact (le_sup_left : W ≤ extend W _) (hf i)

theorem vector_space_single_cap (φ : Space n → ℕ) (step : ∀ W z, φ (extend W z) ≤ φ W + 1)
    (f : BFun n) : ∃ W, affineSubspace n ≤ W ∧ f ∈ W ∧ φ W ≤ φ (affineSubspace n) + 1 :=
  ⟨_,le_sup_left,extend_mem _ _,step _ _⟩

/-- The bijection simultaneously witnesses coverage, disjointness and parametrization. -/
theorem universal_affine_partition_le_two_pow_pred (hn : 1 ≤ n) (f : BFun n) :
    Fintype.card (Vec (n-1)) = 2^(n-1) ∧
    ∃ e : F × Vec (n-1) ≃ Vec n, ∃ v : Vec n, v ≠ 0 ∧ ∀ y,
      (∀ t, e (t,y) = e (0,y) + t • v) ∧ ∃ a b : F, ∀ t, f (e (t,y)) = a + b*t := by
  cases n with
  | zero => omega
  | succ n =>
    let e : F × Vec n ≃ Vec (n+1) := Fin.consEquiv (fun _ => F)
    refine ⟨by simp [Vec,F,ZMod.card],e,Pi.single 0 1,by simp,?_⟩
    intro y
    constructor
    · intro t
      ext i
      cases i using Fin.cases <;> simp [e,Fin.consEquiv]
    · refine ⟨f (e (0,y)),f (e (1,y)) - f (e (0,y)),?_⟩
      intro t
      rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) t with rfl|rfl <;> simp

end Ceilings

section Gates
open MvPolynomial
variable {R : Type*} [CommRing R]
abbrev Poly (R : Type*) [CommRing R] (n s : ℕ) := MvPolynomial (Fin n ⊕ Fin s) R

/-- General triangular right sides. In particular one may take the product of two affine forms. -/
abbrev GateSeq (R : Type*) [CommRing R] (n s : ℕ) := (j : Fin s) → Poly R n j.val

def earlier (j : Fin s) (i : Fin j.val) : Fin s := ⟨i.val,i.isLt.trans j.isLt⟩

def gateRhs (C : GateSeq R n s) (j : Fin s) : Poly R n s :=
  rename (Sum.map id (earlier j)) (C j)

def gateIdeal (C : GateSeq R n s) :=
  Ideal.span (Set.range fun j => X (Sum.inr j) - gateRhs C j)

def expanded (C : GateSeq R n s) (j : Fin s) : MvPolynomial (Fin n) R :=
  aeval (Sum.elim X fun i => expanded C (earlier j i)) (C j)
termination_by j.val
decreasing_by exact i.isLt

def incl : MvPolynomial (Fin n) R →ₐ[R] Poly R n s := rename Sum.inl

def shift (p : Fin s → MvPolynomial (Fin n) R) : Poly R n s →ₐ[R] Poly R n s :=
  aeval (Sum.elim (fun i => X (.inl i)) (fun j => X (.inr j) + incl (p j)))

lemma shift_incl (p : Fin s → MvPolynomial (Fin n) R) (q : MvPolynomial (Fin n) R) :
    shift p (incl q) = incl q := by
  have h : (shift p).comp incl = incl := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [incl,shift]
  exact DFunLike.congr_fun h q

lemma shift_cancel (p q : Fin s → MvPolynomial (Fin n) R) (h : p + q = 0) :
    (shift p).comp (shift q) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  rintro (i|j)
  · simp [shift]
  · have hj : p j + q j = 0 := congrFun h j
    have hx : ∀ a : Fin s → MvPolynomial (Fin n) R,
        shift a (X (.inr j)) = X (.inr j) + incl (a j) := by simp [shift]
    rw [AlgHom.comp_apply, hx, map_add, hx, shift_incl, add_assoc, ← map_add, hj,
      map_zero, add_zero, AlgHom.id_apply]

def sigmaC (C : GateSeq R n s) : Poly R n s ≃+* Poly R n s :=
  (AlgEquiv.ofAlgHom (shift (expanded C)) (shift (-expanded C))
    (shift_cancel _ _ (add_neg_cancel _)) (shift_cancel _ _ (neg_add_cancel _))).toRingEquiv

def varIdeal (R : Type*) [CommRing R] (n s : ℕ) : Ideal (Poly R n s) :=
  Ideal.span (Set.range fun j => X (Sum.inr j))

/-- Universal test in an arbitrary quotient. -/
private theorem shifted_test (C : GateSeq R n s) (I : Ideal (Poly R n s)) (j : Fin s)
    (h : ∀ i : Fin j.val, X (.inr (earlier j i)) ∈ I) :
    sigmaC C (X (.inr j) - gateRhs C j) ∈ I ↔ X (.inr j) ∈ I := by
  let π := Ideal.Quotient.mkₐ R I
  have he : π (shift (expanded C) (gateRhs C j)) = π (incl (expanded C j)) := by
    conv_rhs => rw [expanded]
    unfold gateRhs
    change ((π.comp (shift (expanded C))).comp (rename _)) (C j) =
      ((π.comp incl).comp (aeval _)) (C j)
    apply DFunLike.congr_fun
    apply MvPolynomial.algHom_ext
    rintro (i|i)
    · simp [shift,incl]
    · have hz : π (X (.inr (earlier j i))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
      simp [shift,hz]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  change π (shift (expanded C) (_ - _)) = 0 ↔ π _ = 0
  have hx : shift (expanded C) (X (.inr j)) = X (.inr j) + incl (expanded C j) := by
    simp [shift]
  rw [map_sub, map_sub, hx, map_add, he, add_sub_cancel_right]

theorem gateIdeal_triangular_automorphism_eq_vars (C : GateSeq R n s) :
    Ideal.map (sigmaC C) (gateIdeal C) =
      Ideal.span (Set.range fun j : Fin s => (X (Sum.inr j) : Poly R n s)) := by
  rw [gateIdeal,Ideal.map_span,← Set.range_comp]
  let I := Ideal.span (Set.range fun j => sigmaC C (X (.inr j) - gateRhs C j))
  have hv (j : Fin s) : (X (.inr j) : Poly R n s) ∈ varIdeal R n s :=
    Ideal.subset_span ⟨j,rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact fun j => (shifted_test C _ j (fun _ => hv _)).mpr (hv j)
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    change (X (Sum.inr j) : Poly R n s) ∈ I
    induction j using WellFounded.induction (measure (fun i : Fin s => i.val)).wf with
    | h j ih =>
      exact (shifted_test C I j (fun i => ih (earlier j i) i.isLt)).mp
        (Ideal.subset_span ⟨j,rfl⟩)

def dropGates : Poly R n s →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Sum.elim X fun _ => 0)

theorem dropGates_ker : RingHom.ker (dropGates (n := n) (s := s) (R := R)).toRingHom =
    varIdeal R n s := by
  let I := varIdeal R n s
  let π := Ideal.Quotient.mkₐ R I
  have he : (π.comp incl).comp dropGates = π := by
    apply MvPolynomial.algHom_ext
    rintro (i|j)
    · simp [dropGates,incl]
    · have hz : π (X (.inr j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span ⟨j,rfl⟩)
      simp [dropGates,hz]
  apply le_antisymm
  · intro p hp
    change dropGates p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [← he, AlgHom.comp_apply,hp,map_zero]
  · rw [varIdeal,Ideal.span_le,Set.range_subset_iff]
    intro j
    simp [RingHom.mem_ker, dropGates]

def gateIdeal_quotient_equiv (C : GateSeq R n s) :
    (Poly R n s ⧸ gateIdeal C) ≃+* MvPolynomial (Fin n) R := by
  refine (Ideal.quotientEquiv _ _ (sigmaC C)
    (dropGates_ker.trans (gateIdeal_triangular_automorphism_eq_vars C).symm)).trans
      (RingHom.quotientKerEquivOfSurjective ?_)
  intro p
  refine ⟨incl p, ?_⟩
  have h : (dropGates (s := s) (n := n) (R := R)).comp incl = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [incl,dropGates]
  exact DFunLike.congr_fun h p
end Gates

/-- Each recursive clause adds one quadratic equation on a candidate complete assignment. -/
def gateCheck : ∀ {g}, MCProgram n g → Vec (n+g) → Prop
  | 0, .empty, _ => True
  | _+1, .gate p l, w => gateCheck p (Fin.init w) ∧
    w (Fin.last _) = l.lhs.eval (Fin.init w) * l.rhs.eval (Fin.init w)

theorem gateCheck_iff (p : MCProgram n s) (w : Vec (n+s)) :
    gateCheck p w ↔ ∃ x, p.allWires x = w := by
  induction p with
  | empty => exact ⟨fun _ => ⟨w,rfl⟩,fun _ => trivial⟩
  | gate p l ih =>
    rw [gateCheck, ih]
    constructor
    · rintro ⟨⟨x,hx⟩,hl⟩
      exact ⟨x,by rw [MCProgram.allWires,hx,← hl,Fin.snoc_init_self]⟩
    · rintro ⟨x,rfl⟩
      simp [MCProgram.allWires]

def quadLift (C : MCCircuit n n) (y : Vec n) (w : Vec (n + C.mcSize)) : Prop :=
  gateCheck C.program w ∧ ∀ j, (C.outputs j).eval w = y j

theorem quadLift_collapse_of_bijection (C : MCCircuit n n) (e : Vec n ≃ Vec n)
    (h : ∀ x, C.eval x = e x) (y : Vec n) :
    (∃! w, quadLift C y w) ∧ ∀ w, quadLift C y w → w = C.program.allWires (e.symm y) := by
  have hex : quadLift C y (C.program.allWires (e.symm y)) :=
    ⟨(gateCheck_iff _ _).mpr ⟨_,rfl⟩,congrFun ((h _).trans (e.apply_symm_apply _))⟩
  have hu : ∀ w, quadLift C y w → w = C.program.allWires (e.symm y) := by
    rintro w ⟨hw,hy⟩
    obtain ⟨x,rfl⟩ := (gateCheck_iff _ _).mp hw
    have he : e x = y := (h x).symm.trans (funext hy)
    rw [← he, e.symm_apply_apply]
  exact ⟨⟨_,hex,hu⟩,hu⟩

theorem quadLift_reads_inverse (C : MCCircuit n n) (e : Vec n ≃ Vec n)
    (h : ∀ x, C.eval x = e x) (y : Vec n) (w : Vec (n+C.mcSize)) (hw : quadLift C y w)
    (i : Fin n) : w (Fin.castAdd C.mcSize i) = e.symm y i := by
  have aux : ∀ {s} (p : MCProgram n s) (x : Vec n), p.allWires x (Fin.castAdd s i) = x i := by
    intro s p x
    induction p with
    | empty => rfl
    | @gate s p l ih =>
      rw [MCProgram.allWires,show Fin.castAdd (s+1) i = (Fin.castAdd s i).castSucc from rfl,
        Fin.snoc_castSucc]
      exact ih
  rw [(quadLift_collapse_of_bijection C e h y).2 w hw]
  exact aux _ _

abbrev GF32 := GaloisField 2 5

theorem gf32_inverse_quadLift (y : GF32) :
    (∃! x : GF32, x^3 = y) ∧ (y^21)^3 = y ∧
    ∀ x t : GF32, (x+t)^3 - x^3 - t^3 = x^2*t + x*t^2 := by
  let _ := Fintype.ofFinite GF32
  have hc : Fintype.card GF32 = 32 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide)]
    decide
  have hp (x : GF32) : x^63 = x := by
    have he := FiniteField.pow_card x
    rw [hc] at he
    calc
      x^63 = x^32*x^31 := pow_add _ 32 31
      _ = x^32 := by rw [show x^32*x^31 = x*x^31 by rw [he], ← pow_succ']
      _ = x := he
  have hy : (y^21)^3 = y := by rw [← pow_mul]; exact hp _
  refine ⟨⟨_,hy,?_⟩,hy,?_⟩
  · rintro x rfl
    rw [← pow_mul]
    exact (hp x).symm
  · intro x t
    have h2 : (2 : GF32) = 0 := by exact_mod_cast CharP.cast_eq_zero GF32 2
    rw [pow_succ, add_sq, h2]
    ring

end RhoFloor.Frontier.Track54
