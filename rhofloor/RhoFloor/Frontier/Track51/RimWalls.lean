module

public import RhoFloor.Frontier.Track51.AllSExterior
public import RhoFloor.Frontier.Track43.GaloisHodgeDet3

/-! # Sharpness examples for the two exterior alternatives -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Classical
open RhoFloor.Frontier.Track38 RhoFloor.Frontier.Track43

noncomputable section

local notation "𝔽" => ZMod 2
local notation "V" n:max => (Fin n → 𝔽)
local notation "X" n:max => (Fin n → Bool)

variable {n k s : ℕ}

def evenIdx (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
def oddIdx (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩

def pairSum (k : ℕ) : F2Fun (2*k) := fun x =>
  ∑ i : Fin k, bits x (evenIdx i) * bits x (oddIdx i)

private def symp (k : ℕ) : V (2*k) →ₗ[𝔽] Dual 𝔽 (V (2*k)) where
  toFun x := {
    toFun := fun y => ∑ i : Fin k, (x (evenIdx i) * y (oddIdx i) + x (oddIdx i) * y (evenIdx i))
    map_add' := fun y z => by
      simp only [Pi.add_apply,mul_add,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    map_smul' := fun a y => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' x y := by
    apply LinearMap.ext; intro z
    simp only [Pi.add_apply,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' a x := by
    apply LinearMap.ext; intro z
    simp only [Pi.smul_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma symp_inj (k : ℕ) : Function.Injective (symp k) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  have ho (i : Fin k) : x (oddIdx i) = 0 := by
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single (evenIdx i) 1)
    have h₁ (j : Fin k) : oddIdx j ≠ evenIdx i := by simp [evenIdx,oddIdx,Fin.ext_iff]; omega
    have h₂ (j : Fin k) : evenIdx j = evenIdx i ↔ j = i := by simp [evenIdx,Fin.ext_iff]
    simpa [symp,Pi.single_apply,h₁,h₂] using h
  have he (i : Fin k) : x (evenIdx i) = 0 := by
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single (oddIdx i) 1)
    have h₂ (j : Fin k) : oddIdx j = oddIdx i ↔ j = i := by simp [oddIdx,Fin.ext_iff]
    simpa [symp,Pi.single_apply,h₂,ho] using h
  apply (Submodule.mem_bot 𝔽).mpr
  funext i
  let j : Fin k := ⟨i.val/2,by omega⟩
  rcases (show i = evenIdx j ∨ i = oddIdx j by
    simp only [Fin.ext_iff,evenIdx,oddIdx,j]; omega) with h | h
  · rw [h]; exact he j
  rw [h]; exact ho j

private lemma pair_polar (u v : V (2*k)) :
    boolDiff (asBool u) (boolDiff (asBool v) (pairSum k)) = fun _ => symp k u v := by
  funext x
  simp only [boolDiff,pairSum,bits_xor,bits_asBool,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  grind

private lemma pair_no_blade (L : Fin s → V (2*(s+1))) (hi : LinearIndependent 𝔽 L) :
    linProd L * pairSum (s+1) ∉ PolyLe (2*(s+1)) (s+1) := by
  intro hh
  let T : V (2*(s+1)) →ₗ[𝔽] V s := LinearMap.pi fun i => dotProductEquiv 𝔽 _ (L i)
  let U := LinearMap.ker T
  have ha (u : V (2*(s+1))) (hu : u ∈ U) :
      boolDiff (asBool u) (linProd L) = 0 := by
    rw [← linProdOn_univ]
    refine boolDiff_linProdOn_of_ann _ _ _ fun i _ => ?_
    change dotProduct (L i) (bits (asBool u)) = _
    rw [bits_asBool]; exact congrFun (LinearMap.mem_ker.mp hu) i
  have hs : U.map (symp (s+1)) ≤ U.dualAnnihilator := by
    rintro _ ⟨u,hu,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    by_contra hne
    have hone := (z2_eq_zero_or_one _).resolve_left hne
    have h := boolDiff_mem_polyLt (asBool u) (boolDiff_mem_polyLe (asBool v) hh)
    rw [boolDiff_mul,ha v hv,zero_mul,zero_mul,zero_add,add_zero,boolDiff_mul,ha u hu,
      zero_mul,zero_mul,zero_add,add_zero,pair_polar,hone,show (fun _ : X (2*(s+1)) => (1:𝔽)) = 1
        from rfl,mul_one] at h
    cases s with
    | zero =>
      have he := congrFun (mem_polyLt_zero_iff.mp h) (fun _ => false)
      simp [linProd] at he
    | succ s =>
      obtain ⟨c,hc,he⟩ := exists_row_linDep_of_linProd_mem_polyLe L h
      exact hc (funext (Fintype.linearIndependent_iff.mp hi c he))
  have h1 := Submodule.finrank_mono hs
  rw [← (Submodule.equivMapOfInjective _ (symp_inj _) _).finrank_eq] at h1
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h3 := T.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range T).finrank_le
  rw [finrank_fin_fun] at h2 h3 h4
  unfold U at *
  omega

private lemma wire_read {m : ℕ} (v : X m) (i : Fin m) :
    boolToZ2 ((mcAffVar i).eval v) = boolToZ2 (v i) := by
  rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha; simp [beq_false_of_ne ha]
  · simp

private lemma wire_add {m : ℕ} (v : X m) (A B : MCAffine m) :
    boolToZ2 ((mcAffAdd A B).eval v) = boolToZ2 (A.eval v) + boolToZ2 (B.eval v) := by
  simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
  simp_rw [add_mul, Finset.sum_add_distrib]; ring

private def pairGatesProg (k : ℕ) : ∀ (j : ℕ), j ≤ k → MCProgram (2 * k) j
  | 0, _ => MCProgram.nil
  | j + 1, hj =>
      let prev := pairGatesProg k j (by omega)
      let g : MCGate (2 * k + j) := ⟨mcAffVar ⟨2 * j, by omega⟩, mcAffVar ⟨2 * j + 1, by omega⟩⟩
      MCProgram.snoc prev g

private lemma pairGatesProg_eval_gate (k : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ k) (i : Fin j) (x : Fin (2 * k) → Bool),
      boolToZ2 ((pairGatesProg k j hj).evalWires x ⟨2 * k + i.1, by omega⟩) =
        boolToZ2 (x ⟨2 * i.1, by omega⟩) * boolToZ2 (x ⟨2 * i.1 + 1, by omega⟩)
  | 0, _, i, _ => Fin.elim0 i
  | j + 1, hj, i, x => by
      by_cases hi : i.1 = j
      · have hlast : (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + (j + 1))) = Fin.last (2 * k + j) := by
          ext; simp [Fin.last, hi]
        rw [hlast]
        simp only [pairGatesProg, MCProgram.evalWires]
        have hsnoc := congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool)
          ((mcAffVar (⟨2 * j, by omega⟩ : Fin (2 * k + j))).eval ((pairGatesProg k j (by omega)).evalWires x) &&
           (mcAffVar (⟨2 * j + 1, by omega⟩ : Fin (2 * k + j))).eval ((pairGatesProg k j (by omega)).evalWires x))
          ((pairGatesProg k j (by omega)).evalWires x))
        rw [hsnoc, boolToZ2_and]
        have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (idx : Fin m),
            boolToZ2 ((mcAffVar idx).eval v) = boolToZ2 (v idx) := fun m v idx => by
          rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
          rw [Finset.sum_eq_single idx]
          · simp
          · intro a _ ha; simp [beq_false_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ idx) h
        rw [heval_var, heval_var]
        have h1 : (⟨2 * j, by omega⟩ : Fin (2 * k + j)) = Fin.castAdd j ⟨2 * j, by omega⟩ := rfl
        have h2 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k + j)) = Fin.castAdd j ⟨2 * j + 1, by omega⟩ := rfl
        rw [h1, h2, mcProgram_input_wire, mcProgram_input_wire]
        simp [hi]
      · have hilt : i.1 < j := by omega
        have hcs : (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + (j + 1))) =
            (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + j)).castSucc := by ext; simp
        rw [hcs]
        simp only [pairGatesProg, MCProgram.evalWires, Fin.snoc_castSucc]
        exact pairGatesProg_eval_gate k j (by omega) ⟨i.1, hilt⟩ x


private lemma pair_circuit (k : ℕ) :
    ∃ C : MCCircuit (2*k) 1, C.mcSize = k ∧ (fun x => boolToZ2 (C.eval x 0)) = pairSum k := by
  let A : MCAffine (2*k+k) := ⟨false, fun i => decide (2*k ≤ i.val)⟩
  refine ⟨⟨k,pairGatesProg k k le_rfl,fun _ => A⟩,rfl,?_⟩
  funext x
  change boolToZ2 (A.eval _) = _
  rw [mcAffine_eval_z2,Fin.sum_univ_add]
  have h₁ (i : Fin (2*k)) : boolToZ2 (A.mask (Fin.castAdd k i)) = 0 := by simp [A,Nat.not_le_of_lt i.isLt]
  have h₂ (i : Fin k) : boolToZ2 (A.mask (Fin.natAdd (2*k) i)) = 1 := by simp [A]
  simp only [h₁,h₂,zero_mul,one_mul,Finset.sum_const_zero,zero_add]
  change 0 + _ = _
  rw [zero_add]
  exact Finset.sum_congr rfl fun i _ => pairGatesProg_eval_gate k k _ i x

theorem rimWall51A (s : ℕ) (_hs : 1 ≤ s) :
    (∃ C : MCCircuit (2*(s+1)) 1, C.mcSize = s+1 ∧
      (fun x => boolToZ2 (C.eval x 0)) = pairSum (s+1)) ∧
    pairSum (s+1) ∈ PolyLe (2*(s+1)) 2 ∧
    (∀ u : V (2*(s+1)), boolDiff (asBool u) (pairSum (s+1)) ∈ PolyLe (2*(s+1)) 0 → u = 0) ∧
    ∀ L : Fin s → V (2*(s+1)), LinearIndependent 𝔽 L →
      linProd L * pairSum (s+1) ∉ PolyLe (2*(s+1)) (s+1) := by
  refine ⟨pair_circuit _,?_,?_,pair_no_blade⟩
  · have ht (i : Fin (2*(s+1))) : (fun x => bits x i) ∈ PolyLe (2*(s+1)) 1 := by
      have he : (fun x => bits x i) = evalLin (Pi.single i 1) := by
        funext x; simp [evalLin,Pi.single_apply,bits]
      rw [he]; exact evalLin_mem_polyLe _
    convert Submodule.sum_mem (PolyLe (2*(s+1)) 2)
      (fun i (_ : i ∈ Finset.univ) => polyLe_mul (ht (evenIdx i)) (ht (oddIdx i))) using 1
    funext x; simp [pairSum,Finset.sum_apply]
  intro u hu
  apply symp_inj (s+1)
  rw [map_zero]
  apply LinearMap.ext
  intro v
  have h := boolDiff_mem_polyLt (asBool v) hu
  rw [boolDiff_comm,pair_polar,mem_polyLt_zero_iff] at h
  exact congrFun h (fun _ => false)


/-! ## Four factors with a shared cubic wire -/

def coord (i : Fin 14) : F2Fun 14 := fun x => bits x i

def aux0 := (coord 0 + coord 2)*(coord 4 + coord 6)
def aux1 := (aux0 + coord 9)*coord 8
def q0 := coord 0*coord 1 + coord 10
def q1 := coord 2*coord 3 + coord 11
def q2 := coord 4*coord 5 + coord 12
def q3 := coord 6*coord 7 + coord 13

def hEight : F2Fun 14 := ((q0+aux1)*(q1+aux1))*((q2+aux1)*(q3+aux1))

def program8 : MCProgram 14 9 :=
  let p0 : MCProgram 14 0 := .nil
  let p1 := p0.snoc ⟨mcAffAdd (mcAffVar 0) (mcAffVar 2),mcAffAdd (mcAffVar 4) (mcAffVar 6)⟩
  let p2 := p1.snoc ⟨mcAffAdd (mcAffVar 14) (mcAffVar 9),mcAffVar 8⟩
  let p3 := p2.snoc ⟨mcAffVar 0,mcAffVar 1⟩
  let p4 := p3.snoc ⟨mcAffVar 2,mcAffVar 3⟩
  let p5 := p4.snoc ⟨mcAffVar 4,mcAffVar 5⟩
  let p6 := p5.snoc ⟨mcAffVar 6,mcAffVar 7⟩
  let p7 := p6.snoc ⟨mcAffAdd (mcAffAdd (mcAffVar 16) (mcAffVar 10)) (mcAffVar 15),
    mcAffAdd (mcAffAdd (mcAffVar 17) (mcAffVar 11)) (mcAffVar 15)⟩
  let p8 := p7.snoc ⟨mcAffAdd (mcAffAdd (mcAffVar 18) (mcAffVar 12)) (mcAffVar 15),
    mcAffAdd (mcAffAdd (mcAffVar 19) (mcAffVar 13)) (mcAffVar 15)⟩
  p8.snoc ⟨mcAffVar 20,mcAffVar 21⟩

def hEightCircuit : MCCircuit 14 1 := ⟨9,program8,fun _ => mcAffVar 22⟩

private lemma wire_step {n j : ℕ} (P : MCProgram n j) (G : MCGate (n+j)) (x : X n)
    (i : Fin (n+(j+1))) :
    boolToZ2 ((P.snoc G).evalWires x i) =
      if h : i.val < n+j then boolToZ2 (P.evalWires x ⟨i.val,h⟩)
      else boolToZ2 (G.left.eval (P.evalWires x)) * boolToZ2 (G.right.eval (P.evalWires x)) := by
  cases i using Fin.lastCases with
  | last => simp [MCProgram.evalWires,boolToZ2_and]
  | cast i => simp [MCProgram.evalWires]

lemma hEight_eval : (fun x => boolToZ2 (hEightCircuit.eval x 0)) = hEight := by
  funext x
  change boolToZ2 ((mcAffVar (22 : Fin 23)).eval (program8.evalWires x)) = _
  simp only [program8,wire_read,wire_step,wire_add,Nat.reduceAdd]
  rfl

private def support8 (m : ℕ) := Finset.univ.filter fun i : Fin 14 => m.testBit i.val

private lemma support_or (a b : ℕ) : support8 (a ||| b) = support8 a ∪ support8 b := by
  ext i; simp [support8,Nat.testBit_or]

private lemma support_coord (i : Fin 14) : monom (support8 (2^i.val)) = coord i := by
  have he : support8 (2^i.val) = {i} := by
    ext j; simp [support8,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  funext x; simp [he,monom,coord,bits]

private def value8 (l : List ℕ) : F2Fun 14 := (l.map fun i => monom (support8 i)).sum
private def mul8 (a b : List ℕ) := a.flatMap fun i => b.map fun j => i ||| j

private lemma value_append (a b : List ℕ) : value8 (a++b) = value8 a + value8 b := by
  simp [value8]

private lemma value_mul (a b : List ℕ) : value8 (mul8 a b) = value8 a * value8 b := by
  induction a with
  | nil => simp [value8,mul8]
  | cons i a ih =>
    have he : value8 (b.map fun j => i ||| j) = monom (support8 i) * value8 b := by
      simp only [value8,List.map_map,Function.comp_def,support_or,← monom_mul_monom,List.sum_map_mul_left]
    change value8 ((b.map fun j => i ||| j) ++ mul8 a b) = _
    rw [value_append,he,ih,show value8 (i::a) = monom (support8 i)+value8 a from rfl,add_mul]

private def var8 (i : Fin 14) := [2^i.val]
private def or8 (a b c : Fin 14) := mul8 (var8 a) (var8 b) ++ var8 c
private def listG := mul8 (mul8 (var8 0 ++ var8 2) (var8 4 ++ var8 6) ++ var8 9) (var8 8)
private def raw8 :=
  let a := or8 0 1 10
  let b := or8 2 3 11
  let c := or8 4 5 12
  let d := or8 6 7 13
  let P := mul8 a b
  let Q := mul8 c d
  let R := a++b++[0]
  let S := c++d++[0]
  mul8 P Q ++ mul8 listG (mul8 P S ++ mul8 R Q ++ mul8 R S)

private lemma raw8_value : value8 raw8 = hEight := by
  have hv (i : Fin 14) : value8 (var8 i) = coord i := by simp [value8,var8,support_coord]
  have ho : value8 [0] = 1 := by funext x; simp [value8,support8,monom]
  have hg : value8 listG = aux1 := by
    simp only [listG,value_mul,value_append,hv,aux1,aux0]
  have hq (a b c : Fin 14) : value8 (or8 a b c) = coord a*coord b + coord c := by
    rw [or8,value_append,value_mul,hv,hv,hv]
  simp only [raw8,value_append,value_mul,hg,hq,ho]
  have hpair (a b : F2Fun 14) :
      (a+aux1)*(b+aux1) = a*b+aux1*(a+b+1) := by
    have h : aux1*aux1=aux1 := funext fun x => z2_mul_self (aux1 x)
    linear_combination h
  rw [hEight,hpair,hpair]
  have h : aux1*aux1=aux1 := funext fun x => z2_mul_self (aux1 x)
  change q0*q1*(q2*q3)+aux1*(q0*q1*(q2+q3+1)+(q0+q1+1)*(q2*q3)+(q0+q1+1)*(q2+q3+1)) = _
  linear_combination - (q0+q1+1)*(q2+q3+1) * h

private def big8 (i : ℕ) := decide (8 ≤ (support8 i).card)

private def high8 : List ℕ :=
  [0xff,0x1df,0x5dd,0x1fd,0x11dd,0x17f,0x57d,0x1fd,0x217d,0x1df,0x9d7,
   0x1f7,0x11d7,0x17f,0x977,0x1f7,0x2177,0x33f,0x3cf,0x3f3,0x3fc]

private lemma high_cert : raw8.filter big8 = high8 := by decide


private def top8 : List ℕ :=
  [0xff,0x5dd,0x11dd,0x57d,0x217d,0x9d7,0x11d7,0x977,0x2177,0x33f,0x3cf,0x3f3,0x3fc]

private lemma cancel8 : value8 high8 = value8 top8 := by
  funext x
  simp only [high8,top8,value8,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Pi.add_apply,add_zero]
  grind

private lemma cut8 (k : ℕ) (l : List ℕ) :
    value8 l - value8 (l.filter (fun i => decide (k+1 ≤ (support8 i).card))) ∈ PolyLe 14 k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.filter_cons,show value8 (i::l) = monom (support8 i) + value8 l from rfl]
    split
    · rw [show ∀ t, value8 (i::t) = monom (support8 i)+value8 t from fun _ => rfl,add_sub_add_left_eq_sub]
      exact ih
    · next h =>
        rw [add_sub_assoc]
        exact Submodule.add_mem _ (monom_mem_polyLe _ (by simpa using h)) ih

private lemma diff_top : hEight - value8 top8 ∈ PolyLe 14 7 := by
  have h : value8 raw8 - value8 (raw8.filter big8) ∈ PolyLe 14 7 := cut8 7 raw8
  rwa [high_cert,cancel8,raw8_value] at h

private lemma value_degree (l : List ℕ) (h : ∀ i ∈ l, (support8 i).card ≤ k) :
    value8 l ∈ PolyLe 14 k := by
  induction l with
  | nil => simp [value8]
  | cons i l ih =>
    exact Submodule.add_mem _ (monom_mem_polyLe _ (h i List.mem_cons_self))
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

private lemma top_size : ∀ i ∈ top8, (support8 i).card = 8 := by decide

lemma hEight_degree : hEight ∈ PolyLe 14 8 := by
  simpa only [sub_add_cancel] using Submodule.add_mem _ (polyLe_mono (by decide : 7 ≤ 8) diff_top)
    (value_degree top8 fun i hi => (top_size i hi).le)


private def grows (a b : ℕ) (i : Fin 14) : Bool :=
  !a.testBit i.val && (((a ||| 2^i.val) &&& (2^14-1)) == (b &&& (2^14-1)))

private lemma support_eq (a b : ℕ) :
    (a &&& (2^14-1)) = (b &&& (2^14-1)) ↔ support8 a = support8 b := by
  constructor
  · intro h
    ext i
    have he := congrArg (fun m : ℕ => m.testBit i.val) h
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt,Bool.and_true] at he
    simp [support8,he]
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 14
  · have he := Finset.ext_iff.mp h ⟨i,hi⟩
    simp [support8] at he
    simp [Nat.testBit_and, he]
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hi,Bool.and_false]

private lemma grows_iff (a b : ℕ) (i : Fin 14) :
    grows a b i ↔ i ∉ support8 a ∧ insert i (support8 a) = support8 b := by
  have he : support8 (2^i.val) = {i} := by
    ext j; simp [support8,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  simp only [grows,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,support_eq,support_or,he,
    Finset.union_singleton]
  simp [support8]

private def row8 (dir : Bool) (t : ℕ) (l : List ℕ) : List (Fin 14) :=
  l.flatMap fun a => (List.ofFn (fun i : Fin 14 => i)).filter (if dir then grows t a else grows a t)

private lemma row_sum (f : V 14) (p : Fin 14 → Bool) :
    (((List.ofFn (fun i : Fin 14 => i)).filter p).map f).sum =
      ∑ i, if p i then f i else 0 := by
  rw [← List.sum_ofFn]
  have he : List.ofFn (fun i => if p i then f i else 0) =
      (List.ofFn (fun i : Fin 14 => i)).map (fun i => if p i then f i else 0) := by
    simp
  rw [he]
  generalize List.ofFn (fun i : Fin 14 => i) = l
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp [h,ih]

private def apply8 (dir : Bool) (x : V 14) (F : F2Fun 14) :=
  if dir then boolDiff (asBool x) F else evalLin x * F

private lemma row_eval8 (dir : Bool) (x : V 14) (t : ℕ) (l : List ℕ)
    (ht : (support8 t).card = if dir then 7 else 9)
    (hl : ∀ i ∈ l, (support8 i).card = 8) :
    faceSum (zeroFace (support8 t)) (apply8 dir x (value8 l)) = ((row8 dir t l).map x).sum := by
  induction l with
  | nil => cases dir <;> simp [value8,apply8,row8,boolDiff_zero_fun,faceSum]
  | cons i l ih =>
    have hi := hl _ List.mem_cons_self
    have hh : ∀ i ∈ l, (support8 i).card = 8 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have he : apply8 dir x (value8 (i::l)) =
        apply8 dir x (monom (support8 i)) + apply8 dir x (value8 l) := by
      rw [show value8 (i::l) = monom (support8 i)+value8 l from rfl]
      cases dir <;> simp [apply8,boolDiff_add,mul_add]
    rw [he,faceSum_add,ih hh,row8,row8,List.flatMap_cons,List.map_append,List.sum_append,row_sum]
    congr 1
    cases dir
    · simp only [Bool.false_eq_true,↓reduceIte,apply8]
      rw [faceSum_zeroFace_evalLin_mul_monom _ _ _ (by simp at ht; omega)]
      simp only [grows_iff]
    · simp only [↓reduceIte,apply8]
      rw [faceSum_zeroFace_boolDiff_monom _ _ _ (by simp at ht; omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h : j ∈ support8 i ∧ (support8 i).erase j = support8 t ↔
          j ∉ support8 t ∧ insert j (support8 t) = support8 i := by
        constructor
        · rintro ⟨h,h'⟩
          rw [← h']; simp [h]
        rintro ⟨h,h'⟩
        rw [← h']; simp [h]
      simp [grows_iff,h,asBool]

private lemma h8_constraint (dir : Bool) (x : V 14)
    (h : apply8 dir x hEight ∈ PolyLe 14 (if dir then 6 else 8)) (t : ℕ) (l : List (Fin 14))
    (ht : (support8 t).card = if dir then 7 else 9) (he : row8 dir t top8 = l) :
    (l.map x).sum = 0 := by
  rw [← he,← row_eval8 dir x t top8 ht top_size]
  have hsmall : apply8 dir x (value8 top8) ∈ PolyLe 14 (if dir then 6 else 8) := by
    have he : hEight = hEight - value8 top8 + value8 top8 := (sub_add_cancel ..).symm
    rw [he] at h
    cases dir
    · simp only [apply8,Bool.false_eq_true,↓reduceIte,mul_add] at h ⊢
      exact (Submodule.add_mem_iff_right _ (polyLe_mul (evalLin_mem_polyLe x) diff_top)).mp h
    simp only [apply8,↓reduceIte,boolDiff_add] at h ⊢
    exact (Submodule.add_mem_iff_right _ (boolDiff_mem_polyLe _ diff_top)).mp h
  exact faceSum_eq_zero_of_mem_polyLe _ hsmall (by
    simp only [zeroFace,CoordFace.dim,ht]; split <;> decide)


lemma hEight_no_linear (x : V 14) (h : evalLin x * hEight ∈ PolyLe 14 8) : x = 0 := by
  funext i
  fin_cases i
  · simpa using h8_constraint false x h 0x3fd [0] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3fe [1] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3f7 [2] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3fb [3] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3df [4] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3ef [5] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x37f [6] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x3bf [7] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x1ff [8] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x2ff [9] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x4ff [10] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x8ff [11] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x10ff [12] (by decide) (by decide)
  · simpa using h8_constraint false x h 0x20ff [13] (by decide) (by decide)

def yShift : V 14 := fun i => if i.val < 10 then 0 else 1

private lemma hEight_necessary (x : V 14) (h : boolDiff (asBool x) hEight ∈ PolyLe 14 6) :
    x = 0 ∨ x = yShift := by
  have h0 := h8_constraint true x h 0xfe [0] (by decide) (by decide)
  have h1 := h8_constraint true x h 0xfd [1] (by decide) (by decide)
  have h2 := h8_constraint true x h 0xfb [2] (by decide) (by decide)
  have h3 := h8_constraint true x h 0xf7 [3] (by decide) (by decide)
  have h4 := h8_constraint true x h 0xef [4] (by decide) (by decide)
  have h5 := h8_constraint true x h 0xdf [5] (by decide) (by decide)
  have h6 := h8_constraint true x h 0xbf [6] (by decide) (by decide)
  have h7 := h8_constraint true x h 0x7f [7] (by decide) (by decide)
  have h8 := h8_constraint true x h 0x23f [8] (by decide) (by decide)
  have h9 := h8_constraint true x h 0x13f [9] (by decide) (by decide)
  have h10 := h8_constraint true x h 0x17d [10, 13] (by decide) (by decide)
  have h11 := h8_constraint true x h 0x177 [11, 13] (by decide) (by decide)
  have h12 := h8_constraint true x h 0x1d7 [11, 12] (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have he : x = x 13 • yShift := by
    funext i
    fin_cases i <;> norm_num [yShift] <;> grind
  rcases z2_eq_zero_or_one (x 13) with hz|hz <;> rw [hz] at he <;> simp [he]


private lemma top_shift :
    boolDiff (asBool yShift) (value8 top8) = 0 := by
  funext x
  let y := fun i => xor (x i) (asBool yShift i)
  have hy : bits y = bits x + yShift := (bits_xor _ _).trans (by rw [bits_asBool])
  let m := fun a => monom (support8 a)
  have hfix (a : ℕ) (h : ∀ i ∈ support8 a, i.val < 10) : m a y = m a x := by
    exact Finset.prod_congr rfl fun i hi => (congrFun hy i).trans (by
      simp [h i hi,yShift]; rfl)
  have hp (t : ℕ) (i j : Fin 14) (hi : 10 ≤ i.val) (hj : 10 ≤ j.val)
      (ht : ∀ k ∈ support8 t, k.val < 10) :
      m (t ||| 2^i.val) y + m (t ||| 2^j.val) y = m (t ||| 2^i.val) x + m (t ||| 2^j.val) x := by
    have hh (r : Fin 14) : m (t ||| 2^r.val) = m t * coord r := by
      unfold m; rw [support_or,← monom_mul_monom,support_coord]
    rw [hh,hh,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,hfix _ ht]
    simp only [coord,hy,Pi.add_apply,yShift,ite_eq_right (not_lt.mpr hi),ite_eq_right (not_lt.mpr hj)]
    grind
  have h1 : m 0x5dd y + m 0x11dd y = m 0x5dd x + m 0x11dd x :=
    hp 0x1dd 10 12 (by decide) (by decide) (by decide)
  have h2 : m 0x57d y + m 0x217d y = m 0x57d x + m 0x217d x :=
    hp 0x17d 10 13 (by decide) (by decide) (by decide)
  have h3 : m 0x9d7 y + m 0x11d7 y = m 0x9d7 x + m 0x11d7 x :=
    hp 0x1d7 11 12 (by decide) (by decide) (by decide)
  have h4 : m 0x977 y + m 0x2177 y = m 0x977 x + m 0x2177 x :=
    hp 0x177 11 13 (by decide) (by decide) (by decide)
  suffices h : value8 top8 y = value8 top8 x by
    change value8 top8 y + _ = 0
    rw [h,z2_add_self]
  change (top8.map m).sum y = (top8.map m).sum x
  simp only [top8,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Pi.add_apply,add_zero]
  rw [hfix 0xff (by decide),hfix 0x33f (by decide),hfix 0x3cf (by decide),
      hfix 0x3f3 (by decide),hfix 0x3fc (by decide)]
  grind

lemma hEight_kernel (x : V 14) :
    boolDiff (asBool x) hEight ∈ PolyLe 14 6 ↔ x = 0 ∨ x = yShift := by
  refine ⟨hEight_necessary x,?_⟩
  rintro (rfl|rfl)
  · have h : boolDiff (asBool (0 : V 14)) hEight = 0 := by
      funext x; simp [asBool,show z2ToBool 0 = false from rfl,boolDiff,z2_add_self]
    rw [h]; exact Submodule.zero_mem _
  rw [← sub_add_cancel hEight (value8 top8),boolDiff_add,top_shift,add_zero]
  exact boolDiff_mem_polyLe _ diff_top

def hEightLeft : V 14 := Pi.single 0 1 + Pi.single 2 1
def hEightRight : V 14 := Pi.single 8 1

lemma hEight_blade :
    LinearIndependent 𝔽 ![hEightLeft,hEightRight] ∧
    evalLin hEightLeft * evalLin hEightRight * hEight ∈ PolyLe 14 9 := by
  refine ⟨pair_li (by decide) (by decide) (by decide),?_⟩
  let a := evalLin hEightLeft * evalLin hEightRight
  have ha : a = value8 [0x101,0x104] := by
    have hv (i : Fin 14) : evalLin (Pi.single i 1) = monom (support8 (2^i.val)) := by
      rw [support_coord]; funext x; simp [evalLin,Pi.single_apply,coord,bits]
    unfold a hEightLeft hEightRight
    rw [evalLin_add_eq,hv,hv,hv,add_mul,monom_mul_monom,monom_mul_monom,← support_or,← support_or]
    simp only [value8,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rfl
  have hh : a * value8 top8 ∈ PolyLe 14 9 := by
    rw [ha,← value_mul]; exact value_degree _ (by decide)
  have hl : a * (hEight - value8 top8) ∈ PolyLe 14 9 :=
    polyLe_mul (polyLe_mul (evalLin_mem_polyLe _) (evalLin_mem_polyLe _)) diff_top
  rw [mul_sub] at hl
  simpa only [sub_add_cancel] using Submodule.add_mem _ hl hh


theorem rimWall51B :
    hEightCircuit.mcSize = 9 ∧ (fun x => boolToZ2 (hEightCircuit.eval x 0)) = hEight ∧
    hEight ∈ PolyLe 14 8 ∧ hEight ∉ PolyLe 14 7 ∧
    (∀ x : V 14, evalLin x * hEight ∈ PolyLe 14 8 → x = 0) ∧
    (∃ W : Submodule 𝔽 (V 14), finrank 𝔽 W = 1 ∧
      ∀ x, x ∈ W ↔ boolDiff (asBool x) hEight ∈ PolyLe 14 6) ∧
    LinearIndependent 𝔽 ![hEightLeft,hEightRight] ∧
    evalLin hEightLeft * evalLin hEightRight * hEight ∈ PolyLe 14 9 := by
  refine ⟨rfl,hEight_eval,hEight_degree,?_,hEight_no_linear,?_,hEight_blade⟩
  · intro h
    exact hEight_blade.1.ne_zero 0 (hEight_no_linear hEightLeft (polyLe_mul (evalLin_mem_polyLe _) h))
  have hn : yShift ≠ 0 := fun h => one_ne_zero (congrFun h 13 : (1:𝔽) = 0)
  refine ⟨span 𝔽 {yShift},finrank_span_singleton hn,fun x => ?_⟩
  rw [hEight_kernel,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    rcases z2_eq_zero_or_one a with rfl|rfl <;> simp
  rintro (rfl | rfl)
  · exact ⟨0,zero_smul ..⟩
  exact ⟨1,one_smul ..⟩

end
end RhoFloor.Frontier.Track51
