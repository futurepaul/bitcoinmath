module

public import RhoFloor.Frontier.Track49DistinctnessMC
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Symmetric derivatives, exact circuit costs, four-forms and signed Walsh tests. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track49

open Finset Track38 Track45

variable {n k m : ℕ}

def flipAt (i : Fin n) (x : Bits n) : Bits n := Function.update x i (!x i)

def coordDeriv (f : Bits n → Bool) (i : Fin n) (x : Bits n) : Bool :=
  xor (f (flipAt i x)) (f x)

theorem symm_jacobian_syzygy_all_n (f : Bits n → Bool)
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Bits n), f (x ∘ σ) = f x)
    (i j : Fin n) (x : Bits n) :
    (xor true (xor (x i) (x j)) && xor (coordDeriv f i x) (coordDeriv f j x)) = false := by
  by_cases h : x i = x j
  · have e : flipAt i x ∘ Equiv.swap i j = flipAt j x := by
      funext a
      simp only [Function.comp_apply, flipAt, Function.update_apply, Equiv.swap_apply_def]
      split_ifs <;> grind
    have he := hs (Equiv.swap i j) (flipAt i x)
    rw [e] at he
    simp [coordDeriv, he]
  cases hi : x i <;> cases hj : x j <;> simp_all

def elementaryF (n k : ℕ) : F2Fun n := ∑ S ∈ powersetCard k univ, monom S

def elementary (n k : ℕ) (x : Bits n) : Bool := z2ToBool (elementaryF n k x)

def weight (x : Bits n) : ℕ := #{i | x i = true}

theorem elementary_choose (k : ℕ) (x : Bits n) :
    elementaryF n k x = (Nat.choose (weight x) k : F) := by
  let s := univ.filter fun i => x i = true
  have hm (S : Finset (Fin n)) : monom S x = if S ⊆ s then 1 else 0 := by
    split
    next h => exact prod_eq_one fun i hi => by simp [(mem_filter.mp (h hi)).2]
    next h =>
      obtain ⟨i, hi, he⟩ := not_subset.mp h
      simp [s] at he
      exact prod_eq_zero hi (by simp [he])
  have he : (powersetCard k univ).filter (fun S => S ⊆ s) = powersetCard k s := by
    ext S; simp [mem_powersetCard, and_comm]
  simp only [elementaryF, Finset.sum_apply, hm, sum_boole, he, card_powersetCard]
  rfl

private lemma monom_face (G : CoordFace n) (S : Finset (Fin n)) (h : S.card = G.dim) :
    faceSum G (monom S) = if S = G.free then 1 else 0 := by
  split
  next he => rw [he, faceSum_monom_self]
  next he =>
    exact faceSum_monom_eq_zero_of_not_subset G S fun hs =>
      he (eq_of_subset_of_card_le hs h.le).symm

private lemma elementary_face (G : CoordFace n) (hk : G.dim = k) :
    faceSum G (elementaryF n k) = 1 := by
  rw [elementaryF, faceSum_sum]
  have hg : G.free ∈ powersetCard k univ := mem_powersetCard.mpr ⟨subset_univ _, hk⟩
  rw [sum_eq_single_of_mem G.free hg, faceSum_monom_self]
  intro S hs hne
  rw [monom_face G S ((mem_powersetCard.mp hs).2.trans hk.symm), ite_eq_right hne]

def partialF (f : Bits n → Bool) (i : Fin n) : F2Fun n := fun x =>
  boolToZ2 (coordDeriv f i x)

private lemma monom_diff (S : Finset (Fin n)) (i : Fin n) :
    (fun x => monom S (flipAt i x) + monom S x) =
      if i ∈ S then monom (S.erase i) else (0 : F2Fun n) := by
  funext x
  have same (T : Finset (Fin n)) (h : i ∉ T) : monom T (flipAt i x) = monom T x := by
    apply prod_congr rfl
    intro j hj
    simp [flipAt, Function.update_of_ne (show j ≠ i by grind)]
  split
  next h =>
    have he (y : Bits n) : monom S y = boolToZ2 (y i) * monom (S.erase i) y :=
      (mul_prod_erase _ _ h).symm
    rw [he, he, same _ (notMem_erase _ _), ← add_mul]
    simp [flipAt, boolToZ2_not, add_assoc]
  next h => simp [same S h]

private lemma partial_face (G : CoordFace n) (hk : G.dim + 1 = k) (i : Fin n) :
    faceSum G (partialF (elementary n k) i) = if i ∈ G.free then 0 else 1 := by
  have he : partialF (elementary n k) i =
      ∑ S ∈ powersetCard k univ, if i ∈ S then monom (S.erase i) else (0 : F2Fun n) := by
    simp_rw [← monom_diff]
    funext x
    simp [partialF, coordDeriv, boolToZ2_xor, elementary, elementaryF, sum_add_distrib]
  rw [he, faceSum_sum]
  have off (S : Finset (Fin n)) (hs : S ∈ powersetCard k univ)
      (hne : S ≠ insert i G.free) :
      faceSum G (if i ∈ S then monom (S.erase i) else 0) = 0 := by
    split
    next hi =>
      rw [monom_face G _ (by rw [card_erase_of_mem hi, (mem_powersetCard.mp hs).2]; omega),
        ite_eq_right (show S.erase i ≠ G.free by intro h; rw [← h, insert_erase hi] at hne; contradiction)]
    next => simp [faceSum]
  rw [sum_eq_single (insert i G.free) off]
  · by_cases hi : i ∈ G.free
    · rw [ite_eq_left hi, ite_eq_left (mem_insert_self _ _)]
      exact faceSum_monom_eq_zero G _ (by
        rw [insert_eq_of_mem hi, card_erase_of_mem hi, CoordFace.dim]
        exact Nat.sub_lt (card_pos.mpr ⟨i, hi⟩) (by decide))
    · simp [hi, faceSum_monom_self]
  · intro h
    have hi : i ∈ G.free := by
      by_contra hx
      exact h (mem_powersetCard.mpr ⟨subset_univ _, (card_insert_of_notMem hx).trans hk⟩)
    rw [insert_eq_of_mem hi, ite_eq_left hi]
    exact faceSum_monom_eq_zero G _ (by
      rw [card_erase_of_mem hi, CoordFace.dim]
      exact Nat.sub_lt (card_pos.mpr ⟨i, hi⟩) (by decide))

private lemma triple_zero (hn : 4 ≤ n) (g : V n)
    (h : ∀ S : Finset (Fin n), S.card = 3 → ∑ i ∈ S, g i = 0) (i : Fin n) : g i = 0 := by
  have eq (j : Fin n) : g j = g i := by
    have hs : 1 < ((univ.erase i).erase j).card := by
      by_cases he : j = i <;> simp [he, card_erase_of_mem] <;> omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
    simp only [mem_erase, mem_univ, and_true] at ha hb
    have hi := h {a,b,i} (by simp [ha, hb, hab])
    have hj := h {a,b,j} (by simp [ha, hb, hab])
    simp [ha, hb, hab] at hi hj
    exact add_left_cancel (add_left_cancel (hj.trans hi.symm))
  obtain ⟨a,_,b,_,c,_,hab,hac,hbc⟩ := two_lt_card.mp
    (show 2 < (univ : Finset (Fin n)).card by simp; omega)
  have h3 := h {a,b,c} (by simp [hab,hac,hbc])
  simpa [hab, hac, hbc, eq a, eq b, eq c] using h3

theorem deriv_span_e_nm2_eq_n (hn : 4 ≤ n) :
    LinearIndependent F (fun i => (PolyLe n (n-4)).mkQ (partialF (elementary n (n-2)) i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [← map_smul, ← map_sum] at hg
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg
  apply triple_zero hn g
  intro S hs
  let G : CoordFace n := ⟨fun _ => false, Sᶜ⟩
  have hd : G.dim = n-3 := by simp [G, CoordFace.dim, card_compl, hs]
  have hz := faceSum_eq_zero_of_mem_polyLe G hg (by omega)
  rw [faceSum_sum] at hz
  simp only [faceSum_smul, partial_face G (k := n-2) (by omega), G, mem_compl, ite_not,
    mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at hz
  exact hz

theorem derivative_quotient_finrank (hn : 4 ≤ n) :
    Module.finrank F (Submodule.span F (Set.range fun i =>
      (PolyLe n (n-4)).mkQ (partialF (elementary n (n-2)) i))) = n := by
  simpa using finrank_span_eq_card (deriv_span_e_nm2_eq_n hn)

/-- Four distinct nonzero pairs over the two-element field cannot exist. -/
theorem elementary_nm2_mc_floor (hn : 4 ≤ n) (C : MCCircuit n 1)
    (hc : C.computes (fun x _ => elementary n (n-2) x)) : n-2 ≤ C.mcSize := by
  by_contra! h
  obtain ⟨L,hL,_⟩ := mcCircuit_topDegree_blade_det (D := n-2) (by omega) C (by omega)
  obtain ⟨u,v,hv⟩ := hodge_dual_cross_rank_le_two (by omega) L
  have cross (i j : Fin n) (hne : i ≠ j) : u i * v j + v i * u j = 1 := by
    let G : CoordFace n := ⟨fun _ => false, (univ.erase i).erase j⟩
    have hg : G.dim = n-2 := by
      simp [G, CoordFace.dim, card_erase_of_mem, Ne.symm hne]; omega
    let e : Fin (n-2) ≃ G.free := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hg.symm)
    rw [← hv i j hne e, ← hL G e]
    unfold MCCircuit.computes at hc
    simpa only [hc, elementary, boolToZ2_z2ToBool] using elementary_face G hg
  let p := fun i => (u i, v i)
  have inj : Function.Injective p := by
    intro i j he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    by_contra hij
    have hh := cross i j hij
    rw [h1,h2, mul_comm, z2_add_self] at hh
    exact zero_ne_one hh
  have hsub : univ.image p ⊆ univ.erase (0,0) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    obtain ⟨j,_,hj⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin n)).card by simp; omega) i
    have hh := cross i j hj.symm
    simp [h1,h2] at hh
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _)] at hcard
  simp [ZMod.card] at hcard
  omega

theorem elementary_nm2_b2_nl_floor (hn : 4 ≤ n) (B : B2Circuit n 1)
    (hb : B.computes (fun x _ => elementary n (n-2) x)) : n-2 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize]
  exact elementary_nm2_mc_floor hn _ fun x => (b2Circuit_to_mcCircuit_eval B x).trans (hb x)

/-! A wire is any affine readout of an actual program. Extension carries
all old readouts along, which allows the next column to reuse every bit. -/

private def Live (P : MCProgram n m) (a : F2Fun n) : Prop :=
  ∃ L : MCAffine (n+m), ∀ x, boolToZ2 (L.eval (P.evalWires x)) = a x

private def Keeps (P : MCProgram n m) (Q : MCProgram n k) : Prop :=
  ∀ a, Live P a → Live Q a

private lemma live_zero (P : MCProgram n m) : Live P 0 := by
  exact ⟨mcAffConst false, fun x => by simp [mcAffine_eval_z2, mcAffConst]⟩

private lemma eval_var (i : Fin k) (x : Bits k) :
    boolToZ2 ((mcAffVar i).eval x) = boolToZ2 (x i) := by
  rw [mcAffine_eval_z2, sum_eq_single i]
  · simp [mcAffVar]
  · intro j _ hji; simp [mcAffVar, beq_false_of_ne hji]
  · simp

private lemma live_var (i : Fin n) : Live (MCProgram.nil (n := n)) (fun x => boolToZ2 (x i)) :=
  ⟨mcAffVar i, fun x => eval_var i x⟩

private lemma eval_cast (L : MCAffine k) (v : Bits k) (b : Bool) :
    boolToZ2 ((mcAffCastSucc L).eval (Fin.snoc (α := fun _ => Bool) v b)) =
      boolToZ2 (L.eval v) := by
  rw [mcAffine_eval_z2, mcAffine_eval_z2, Fin.sum_univ_castSucc]
  simp [mcAffCastSucc]

private lemma Live.add {P : MCProgram n m} {a b : F2Fun n} (ha : Live P a) (hb : Live P b) :
    Live P (a+b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨mcAffAdd A B, fun x => ?_⟩
  rw [Pi.add_apply, ← hA, ← hB]
  simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor, add_mul, sum_add_distrib]
  ring

private lemma Live.mul {P : MCProgram n m} {a b : F2Fun n} (ha : Live P a) (hb : Live P b) :
    ∃ Q : MCProgram n (m+1), Keeps P Q ∧ Live Q (a*b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨P.snoc ⟨A,B⟩, ?_, mcAffVar (Fin.last (n+m)), fun x => ?_⟩
  · rintro c ⟨L,hL⟩
    refine ⟨mcAffCastSucc L, fun x => ?_⟩
    rw [← hL]
    exact eval_cast L (P.evalWires x) _
  · rw [eval_var]
    simp only [MCProgram.evalWires]
    rw [Fin.snoc_last (α := fun _ => Bool) (n := n+m), boolToZ2_and, hA, hB]
    rfl

private lemma live_output {P : MCProgram n m} {a : F2Fun n} (ha : Live P a) :
    ∃ C : MCCircuit n 1, C.mcSize = m ∧ C.computes (fun x _ => z2ToBool (a x)) := by
  obtain ⟨L,hL⟩ := ha
  exact ⟨⟨m,P,fun _ => L⟩, rfl, fun x => funext fun _ =>
    boolToZ2_injective (by rw [boolToZ2_z2ToBool]; exact hL x)⟩

private def total (s : List (F2Fun n)) (x : Bits n) : ℕ := (s.map fun a => (a x).val).sum

private lemma fa (a b c : F) :
    c.val + a.val + b.val =
      (a+b+c).val + 2 * (((a+c)*(b+c)+c).val) := by revert a b c; decide

private lemma even_column (s : List (F2Fun n)) (heven : s.length % 2 = 0) (P : MCProgram n m)
    (hs : ∀ a ∈ s, Live P a) (c : F2Fun n) (hc : Live P c) :
    ∃ (t : ℕ) (Q : MCProgram n t) (r : F2Fun n) (u : List (F2Fun n)),
      t = m + s.length / 2 ∧ u.length = s.length / 2 ∧ Keeps P Q ∧
      Live Q r ∧ (∀ a ∈ u, Live Q a) ∧
      ∀ x, (c x).val + total s x = (r x).val + 2 * total u x := by
  induction s using List.twoStepInduction generalizing m c with
  | nil => exact ⟨m, P, c, [], by simp, by simp, fun _ h => h, hc, by simp, by simp [total]⟩
  | singleton a => simp at heven
  | cons_cons a b s ih _ =>
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    obtain ⟨Q,hq,hm⟩ := (ha.add hc).mul (hb.add hc)
    obtain ⟨t,R,r,u,ht,hu,hr,hl,hls,he⟩ :=
      ih (by simp only [List.length_cons] at heven; omega) Q (fun f hf => hq _ (hs f (by simp [hf]))) (a+b+c) (hq _ ((ha.add hb).add hc))
    refine ⟨t,R,r,((a+c)*(b+c)+c)::u, ?_, ?_, fun f hf => hr _ (hq f hf), hl, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hr _ (hm.add (hq _ hc))
      · exact hls _ hz
    · intro x
      specialize he x
      have hf := fa (a x) (b x) (c x)
      simp only [total, List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply] at he ⊢
      omega

private lemma column (s : List (F2Fun n)) (P : MCProgram n m) (hs : ∀ a ∈ s, Live P a) :
    ∃ (t : ℕ) (Q : MCProgram n t) (r : F2Fun n) (u : List (F2Fun n)),
      t = m + s.length / 2 ∧ u.length = s.length / 2 ∧ Keeps P Q ∧
      Live Q r ∧ (∀ a ∈ u, Live Q a) ∧
      ∀ x, total s x = (r x).val + 2 * total u x := by
  by_cases he : s.length % 2 = 0
  · simpa using even_column s he P hs 0 (live_zero P)
  cases s with
  | nil => simp at he
  | cons a s =>
    simp only [List.length_cons] at he
    have ht : (a::s).length / 2 = s.length / 2 := by simp only [List.length_cons]; omega
    rw [ht]
    simpa [total] using even_column s (by omega) P (fun f hf => hs f (by simp [hf]))
      a (hs a (by simp))

private lemma lucas_step (a b : ℕ) (r : F) (h : a = r.val + 2*b) (k : ℕ) :
    (Nat.choose a k : F) =
      (if k % 2 = 0 then 1 else r) * (Nat.choose b (k/2) : F) := by
  have hv := r.val_lt
  have he := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := k) (p := 2))
  rw [he, Nat.cast_mul, show a/2 = b by omega, show a%2 = r.val by omega]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with hk|hk <;> simp [hk]

private lemma pop_step (l : ℕ) :
    (Nat.digits 2 l).sum = l%2 + (Nat.digits 2 (l/2)).sum := by
  by_cases hl : l = 0
  · simp [hl]
  rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hl), List.sum_cons]

/-- The same adder prefix works for every k. Each selected bit occurs as
an affine readout and Lucas specifies their product. -/
private lemma all_columns (l : ℕ) (s : List (F2Fun n)) (hl : s.length = l)
    (P : MCProgram n m) (hs : ∀ a ∈ s, Live P a) :
    ∃ (t : ℕ) (Q : MCProgram n t), t = m + (l - (Nat.digits 2 l).sum) ∧ Keeps P Q ∧
      ∀ k ≤ l, ∃ z : List (F2Fun n), z.length = (Nat.digits 2 k).sum ∧
        (∀ f ∈ z, Live Q f) ∧ ∀ x, z.prod x = (Nat.choose (total s x) k : F) := by
  induction l using Nat.strong_induction_on generalizing m s with
  | ind l ih =>
    by_cases h : l = 0
    · rw [h]
      refine ⟨m, P, by simp, fun _ ha => ha, fun k hk => ⟨[], ?_, by simp, ?_⟩⟩ <;>
        simp [Nat.eq_zero_of_le_zero hk]
    obtain ⟨j,R,r,u,hj,hu,hr,ha,hb,he⟩ := column s P hs
    rw [hl] at hj hu
    obtain ⟨t,Q,ht,hq,hk⟩ := ih (l/2) (by omega) u hu R hb
    refine ⟨t, Q, ?_, fun a h' => hq _ (hr a h'), fun k hkl => ?_⟩
    · have := pop_step l
      have := Nat.digit_sum_le 2 (l/2)
      omega
    obtain ⟨z,hz,hf,hp⟩ := hk (k/2) (by omega)
    have hd := pop_step k
    by_cases h0 : k % 2 = 0
    · refine ⟨z, by omega, hf, fun x => ?_⟩
      rw [lucas_step _ _ _ (he x), ite_eq_left h0, one_mul, hp]
    · refine ⟨r::z, by simp only [List.length_cons]; omega, ?_, fun x => ?_⟩
      · intro a h'
        rcases List.mem_cons.mp h' with rfl|hz'
        · exact hq _ ha
        exact hf a hz'
      rw [List.prod_cons, Pi.mul_apply, hp, lucas_step _ _ _ (he x), ite_eq_right h0]

private lemma live_product (z : List (F2Fun n)) (P : MCProgram n m)
    (hz : ∀ a ∈ z, Live P a) :
    ∃ (t : ℕ) (Q : MCProgram n t), t = m + (z.length - 1) ∧ Keeps P Q ∧ Live Q z.prod := by
  induction z with
  | nil =>
    refine ⟨m,P,by simp,fun _ h => h, mcAffConst true, fun x => ?_⟩
    simp [mcAffine_eval_z2, mcAffConst]
  | cons a z ih =>
    have ha := hz a (by simp)
    by_cases he : z = []
    · subst z
      exact ⟨m,P,by simp,fun _ h => h, by simpa using ha⟩
    obtain ⟨t,Q,ht,hq,hp⟩ := ih (fun b hb => hz b (by simp [hb]))
    obtain ⟨R,hr,hl⟩ := (hq _ ha).mul hp
    refine ⟨t+1,R,?_,fun b hb => hr _ (hq b hb),by rwa [List.prod_cons]⟩
    have := List.length_pos_iff.mpr he
    simp only [List.length_cons]; omega

theorem legendre_hamming_adder_mc_le (n k : ℕ) (hk : k ≤ n) :
    ∃ C : MCCircuit n 1, C.mcSize = n - (Nat.digits 2 n).sum + ((Nat.digits 2 k).sum - 1) ∧
      C.computes (fun x _ => elementary n k x) := by
  let s : List (F2Fun n) := List.ofFn fun i : Fin n => fun x => boolToZ2 (x i)
  have hs : ∀ a ∈ s, Live MCProgram.nil a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact live_var i
  have he (x : Bits n) : total s x = weight x := by
    simp only [total, s, List.map_ofFn, List.sum_ofFn, Function.comp_apply, weight, card_filter]
    apply sum_congr rfl
    intro i _
    cases x i <;> decide
  obtain ⟨t,Q,ht,_,hQ⟩ := all_columns n s (by simp [s]) .nil hs
  obtain ⟨z,hz,hl,hp⟩ := hQ k hk
  obtain ⟨j,R,hj,_,hr⟩ := live_product z Q hl
  obtain ⟨C,hc,hf⟩ := live_output hr
  refine ⟨C, by rw [hc, hj, hz, ht, zero_add], fun x => ?_⟩
  rw [hf x]
  funext i
  dsimp only
  rw [hp, he, ← elementary_choose]
  rfl

theorem exact_mc_e_nm2_mod4 (hn : 6 ≤ n) (hr : n%4 = 2 ∨ n%4 = 3) :
    ExactMC (elementary n (n-2)) (n-2) := by
  obtain ⟨C,hc,hf⟩ := legendre_hamming_adder_mc_le n (n-2) (by omega)
  refine ⟨⟨C, ?_, hf⟩, elementary_nm2_mc_floor (by omega)⟩
  have eq : (Nat.digits 2 n).sum = (Nat.digits 2 (n-2)).sum + 1 := by
    rw [pop_step n, pop_step (n-2), pop_step (n/2), pop_step ((n-2)/2),
      show (n-2)/2/2 = n/2/2 by omega]
    omega
  have hp : (Nat.digits 2 (n-2)).sum ≠ 0 := by
    have hd := Nat.digits_ne_nil_iff_ne_zero (b := 2) (n := n-2) |>.mpr (by omega)
    have hpos := Nat.getLast_digit_ne_zero 2 (show n-2 ≠ 0 by omega)
    exact (List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem hd, Nat.pos_of_ne_zero hpos⟩).ne'
  have := Nat.digit_sum_le 2 n
  omega

/-! Dickson reduction. The Hodge dual is the bilinear moment obtained by
multiplying by two linear forms and extracting the full cube coefficient. -/

noncomputable section

private abbrev Pair2 := F × F
private abbrev Triple2 := Pair2 × Pair2 × Pair2

private def symp (x y : Pair2) : F := x.1*y.2 + x.2*y.1

private lemma alt_symm {X : Type} [AddCommGroup X] [Module F X]
    (B : LinearMap.BilinForm F X) (ha : ∀ x, B x x = 0) (x y : X) : B x y = B y x := by
  have h := ha (x+y)
  simp [ha] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (z2_neg_eq _)

private lemma split_alt {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (hd : Module.finrank F X = 2 + Module.finrank F Y)
    (B : LinearMap.BilinForm F X) (ha : ∀ x, B x x = 0) :
    ∃ (E : (Pair2 × Y) ≃ₗ[F] X) (a : F) (D : LinearMap.BilinForm F Y),
      (∀ y, D y y = 0) ∧ ∀ x y, B (E x) (E y) = a * symp x.1 y.1 + D x.2 y.2 := by
  have dim : Module.finrank F (Pair2 × Y) = Module.finrank F X := by
    rw [hd]; simp [Pair2, Module.finrank_prod]
  by_cases hz : ∀ x y, B x y = 0
  · exact ⟨LinearEquiv.ofFinrankEq _ _ dim, 0, 0, by simp, by simp [hz]⟩
  push Not at hz
  obtain ⟨a,b,h⟩ := hz
  have hab := (z2_eq_zero_or_one _).resolve_left h
  have hba := (alt_symm B ha b a).trans hab
  let π := (B b).prod (B a)
  have proj (u v : F) : π (u • a + v • b) = (u,v) := by
    simp [π, ha, hab, hba]
  have surj : Function.Surjective π := fun p => ⟨_, proj p.1 p.2⟩
  have ker : Module.finrank F (LinearMap.ker π) = Module.finrank F Y := by
    have hr := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, hd] at hr
    simpa [Module.finrank_prod] using hr
  let L : Y →ₗ[F] X := (LinearMap.ker π).subtype.comp
    (LinearEquiv.ofFinrankEq Y (LinearMap.ker π) ker.symm).toLinearMap
  have hL (y : Y) : π (L y) = 0 :=
    LinearMap.mem_ker.mp ((LinearEquiv.ofFinrankEq Y (LinearMap.ker π) ker.symm) y).property
  have hi : Function.Injective L :=
    (LinearMap.ker π).subtype_injective.comp (LinearEquiv.ofFinrankEq _ _ ker.symm).injective
  let T : (Pair2 × Y) →ₗ[F] X :=
    (((LinearMap.fst F F F).smulRight a) + ((LinearMap.snd F F F).smulRight b)).coprod L
  have tv (x : Pair2 × Y) : T x = x.1.1 • a + x.1.2 • b + L x.2 := rfl
  have tp (x : Pair2 × Y) : π (T x) = x.1 := by rw [tv, map_add, proj, hL, add_zero]
  have inj : Function.Injective T := by
    intro x y he
    have e1 : x.1 = y.1 := by rw [← tp, ← tp, he]
    rw [tv, tv, e1] at he
    exact Prod.ext e1 (hi (add_left_cancel he))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq T inj dim, 1, B.comp L L, fun y => ha _, ?_⟩
  have hb (y : Y) : B b (L y) = 0 := congrArg Prod.fst (hL y)
  have hc (y : Y) : B a (L y) = 0 := congrArg Prod.snd (hL y)
  have hb' (y : Y) : B (L y) b = 0 := (alt_symm B ha _ _).trans (hb y)
  have hc' (y : Y) : B (L y) a = 0 := (alt_symm B ha _ _).trans (hc y)
  intro x y
  change B (T x) (T y) = _
  simp [tv, ha, hb, hc, hb', hc', hab, hba, symp, LinearMap.BilinForm.comp_apply]

private lemma dickson (B : LinearMap.BilinForm F (V 6)) (ha : ∀ x, B x x = 0) :
    ∃ (E : Triple2 ≃ₗ[F] V 6) (a b c : F), ∀ x y,
      B (E x) (E y) = a * symp x.1 y.1 +
        (b * symp x.2.1 y.2.1 + c * symp x.2.2 y.2.2) := by
  obtain ⟨U,a,D,hd,hu⟩ := split_alt (Y := Pair2 × Pair2)
    (by simp [Pair2, Module.finrank_prod]) B ha
  obtain ⟨W,b,H,hh,hw⟩ := split_alt (Y := Pair2)
    (by simp [Pair2, Module.finrank_prod]) D hd
  let c := H (1,0) (0,1)
  have eq (x y : Pair2) : H x y = c * symp x y := by
    have step (z : Pair2) : z = z.1 • ((1,0) : Pair2) + z.2 • ((0,1) : Pair2) := by
      ext <;> simp
    have hc : H (0,1) (1,0) = c := alt_symm H hh _ _
    conv_lhs => rw [step x, step y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hh, hc, symp, show H (1,0) (0,1) = c from rfl]
    ring
  refine ⟨((LinearEquiv.refl F Pair2).prodCongr W).trans U, a,b,c, fun x y => ?_⟩
  change B (U (x.1,W x.2)) (U (y.1,W y.2)) = _
  rw [hu]
  simp only [hw, eq]

private def linearBit (u : V n) : F2Fun n := fun x => dot u ((encode n).symm x)

private lemma linearBit_live (u : V n) : Live MCProgram.nil (linearBit u) := by
  refine ⟨⟨false, encode n u⟩, fun x => ?_⟩
  change boolToZ2 ((MCAffine.mk false (encode n u)).eval x) = _
  rw [aff_eval]
  simp [aff, lin, linearBit]

private lemma linearBit_degree (u : V n) : linearBit u ∈ PolyLe n 1 := by
  obtain ⟨L,hL⟩ := linearBit_live u
  rw [show linearBit u = (fun x => boolToZ2 (L.eval x)) from (funext hL).symm]
  exact mcAffine_eval_mem_polyLe _

private lemma cube_zero {f : F2Fun 6} {d : ℕ} (hd : d < 6) (hf : f ∈ PolyLe 6 d) :
    ∑ x, f x = 0 := by
  let G : CoordFace 6 := ⟨fun _ => false, univ⟩
  have he : facePoints G = univ := by ext; simp [mem_facePoints_iff, G]
  simpa only [faceSum, he] using faceSum_eq_zero_of_mem_polyLe G hf
    (by simpa [G, CoordFace.dim] using hd)

private def moment (f : F2Fun 6) : LinearMap.BilinForm F (V 6) :=
  ∑ x : Bits 6, f x •
    (dot ((encode 6).symm x)).smulRight (dot ((encode 6).symm x))

private lemma dot_flip (u v : V n) : dot u v = dot v u := by
  simp only [dot_apply]; exact sum_congr rfl fun _ _ => mul_comm _ _

private lemma moment_eval (f : F2Fun 6) (u v : V 6) :
    moment f u v = ∑ x, f x * linearBit u x * linearBit v x := by
  simp only [moment, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_eq_mul, linearBit, mul_assoc]
  exact sum_congr rfl fun _ _ => by rw [dot_flip _ u, dot_flip _ v]

private lemma moment_alt (f : F2Fun 6) (hf : f ∈ PolyLe 6 4) (u : V 6) :
    moment f u u = 0 := by
  rw [moment_eval]
  simp only [mul_assoc, z2_mul_self]
  exact cube_zero (by decide : 4+1 < 6) (polyLe_mul hf (linearBit_degree u))

private lemma moment_drop (f : F2Fun 6) (hf : f ∈ PolyLe 6 4)
    (h : ∀ u v, moment f u v = 0) : f ∈ PolyLe 6 3 := by
  apply mem_polyLe_of_faceSum_zero hf
  intro S hs
  obtain ⟨i,j,hij,hc⟩ := card_eq_two.mp
    (show Sᶜ.card = 2 by rw [card_compl, Fintype.card_fin, hs])
  let d : Fin 6 → F2Fun 6 := fun i x => boolToZ2 (x i)
  have he : ∑ x, f x * d i x * d j x = 0 := by
    simpa [moment_eval, linearBit, dot_apply, Pi.single_apply, encode, d] using
      h (Pi.single i 1) (Pi.single j 1)
  have hz (a : Fin 6) : ∑ x, f x * d a x = 0 :=
    cube_zero (by decide : 4+1 < 6) (polyLe_mul hf (coord_mem_polyLe le_rfl a))
  let G : CoordFace 6 := ⟨fun _ => false, S⟩
  have points : facePoints G = univ.filter (fun x => x i = false ∧ x j = false) := by
    ext x
    have hm (a : Fin 6) : a ∉ S ↔ a = i ∨ a = j := by rw [← mem_compl, hc]; simp
    simp only [mem_facePoints_iff, G, hm, mem_filter, mem_univ, true_and]
    grind
  change ∑ x ∈ facePoints G, f x = 0
  rw [points, sum_filter]
  have step (x : Bits 6) :
      (if x i = false ∧ x j = false then f x else 0) =
      f x + f x * d i x + f x * d j x + f x * d i x * d j x := by
    unfold d
    cases x i <;> cases x j <;> simp
  simp only [step, sum_add_distrib, he, hz, cube_zero (by decide : 4 < 6) hf, add_zero]

private def pairing (p q : Pair2) : F := p.1*q.1 + p.2*q.2

private def trDot (u x : Triple2) : F :=
  pairing u.1 x.1 + pairing u.2.1 x.2.1 + pairing u.2.2 x.2.2

private def coords (E : Triple2 ≃ₗ[F] V 6) (x : Bits 6) : Triple2 :=
  ((linearBit (E ((1,0),0,0)) x, linearBit (E ((0,1),0,0)) x),
   (linearBit (E (0,(1,0),0)) x, linearBit (E (0,(0,1),0)) x),
   (linearBit (E (0,0,(1,0))) x, linearBit (E (0,0,(0,1))) x))

private lemma coord_dot (E : Triple2 ≃ₗ[F] V 6) (x : Bits 6) (u : Triple2) :
    linearBit (E u) x = trDot u (coords E x) := by
  have expand (L : Triple2 →ₗ[F] F) :
      L u = trDot u ((L ((1,0),0,0),L ((0,1),0,0)),
        (L (0,(1,0),0),L (0,(0,1),0)),(L (0,0,(1,0)),L (0,0,(0,1)))) := by
    have e : u = u.1.1 • (((1,0),0,0) : Triple2) + u.1.2 • (((0,1),0,0) : Triple2) +
        (u.2.1.1 • ((0,(1,0),0) : Triple2) + u.2.1.2 • ((0,(0,1),0) : Triple2)) +
        (u.2.2.1 • ((0,0,(1,0)) : Triple2) + u.2.2.2 • ((0,0,(0,1)) : Triple2)) := by
      ext <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul, trDot, pairing]
  simp only [coords, linearBit, dot_flip _ ((encode 6).symm x)]
  exact expand ((dot _).comp E.toLinearMap)

private lemma coords_bij (E : Triple2 ≃ₗ[F] V 6) : Function.Bijective (coords E) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Bits, Triple2, Pair2, F, ZMod.card]⟩
  intro x y h
  apply (encode 6).symm.injective
  funext i
  have he : linearBit (E (E.symm (Pi.single i 1))) x =
      linearBit (E (E.symm (Pi.single i 1))) y := by rw [coord_dot, h, ← coord_dot]
  simpa [linearBit, dot_apply, Pi.single_apply] using he

private def block (p : Pair2) : F := p.1*p.2

private def normal (a b c : F) (x : Triple2) : F :=
  a * (block x.2.1 * block x.2.2) +
  b * (block x.1 * block x.2.2) +
  c * (block x.1 * block x.2.1)

private lemma sum_normal (a b c : F) (g : Triple2 → F) :
    ∑ x, normal a b c x * g x =
    a * (∑ p, g (p,(1,1),(1,1))) + b * (∑ p, g ((1,1),p,(1,1))) +
    c * (∑ p, g ((1,1),(1,1),p)) := by
  have hb : ∀ p : Pair2, block p = if p = (1,1) then 1 else 0 := by decide
  have trip (f : Triple2 → F) : ∑ x, f x = ∑ p, ∑ q, ∑ r, f (p,q,r) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [trip]
  simp [normal, hb, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_sum]

private lemma pair_moment (u v : Pair2) (a b : F) :
    ∑ p, (pairing u p + a) * (pairing v p + b) = symp u v := by
  revert u v a b
  decide +kernel

private lemma normal_moment (a b c : F) (u v : Triple2) :
    ∑ x, normal a b c x * trDot u x * trDot v x =
      a * symp u.1 v.1 + (b * symp u.2.1 v.2.1 + c * symp u.2.2 v.2.2) := by
  simp only [mul_assoc]
  rw [sum_normal]
  have h1 (u : Triple2) (p : Pair2) : trDot u (p,(1,1),(1,1)) =
      pairing u.1 p + (pairing u.2.1 (1,1) + pairing u.2.2 (1,1)) := add_assoc _ _ _
  have h2 (u : Triple2) (p : Pair2) : trDot u ((1,1),p,(1,1)) =
      pairing u.2.1 p + (pairing u.1 (1,1) + pairing u.2.2 (1,1)) := by
    unfold trDot; rw [add_comm (pairing u.1 _), add_assoc]
  have h3 (u : Triple2) (p : Pair2) : trDot u ((1,1),(1,1),p) =
      pairing u.2.2 p + (pairing u.1 (1,1) + pairing u.2.1 (1,1)) := add_comm _ _
  simp only [h1, h2, h3, pair_moment, add_assoc]

private lemma Live.scale {P : MCProgram n m} {f : F2Fun n} (h : Live P f) (a : F) :
    Live P (a • f) := by
  rcases z2_eq_zero_or_one a with rfl|rfl
  · simpa using live_zero P
  · simpa using h

private lemma last_product (R : MCProgram 6 3) (a b c : F) (p q r : F2Fun 6)
    (dp : p ∈ PolyLe 6 2) (dq : q ∈ PolyLe 6 2) (dr : r ∈ PolyLe 6 2)
    (lp : Live R p) (lq : Live R q) (hr : Live R r) :
    ∃ g h : F2Fun 6, g ∈ PolyLe 6 2 ∧ h ∈ PolyLe 6 2 ∧
    ((fun x => a*(q x*r x) + b*(p x*r x) + c*(p x*q x)) - g*h) ∈ PolyLe 6 3 ∧
    ∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ C.computes (fun x _ => z2ToBool ((g*h) x)) := by
  let g := if a = 0 then p else q + b • p
  let h := if a = 0 then c • q + b • r else r + c • p
  refine ⟨g,h,?_,?_,?_,?_⟩
  · unfold g; split
    · exact dp
    exact Submodule.add_mem _ dq (Submodule.smul_mem _ _ dp)
  · unfold h; split
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ dq) (Submodule.smul_mem _ _ dr)
    exact Submodule.add_mem _ dr (Submodule.smul_mem _ _ dp)
  · have e : (fun x => a*(q x*r x) + b*(p x*r x) + c*(p x*q x)) - g*h = (a*b*c) • p := by
      have bit : ∀ A B C P Q R : F,
          A*(Q*R) + B*(P*R) + C*(P*Q) -
          (if A = 0 then P else Q+B*P) * (if A = 0 then C*Q+B*R else R+C*P) =
          A*B*C*P := by decide +kernel
      funext x
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g, h, ite_apply,
        Pi.add_apply]
      exact bit a b c (p x) (q x) (r x)
    rw [e]
    exact polyLe_mono (by decide : 2 ≤ 3) (Submodule.smul_mem _ _ dp)
  · have lg : Live R g := by unfold g; split; exact lp; exact lq.add (lp.scale b)
    have lh : Live R h := by
      unfold h; split
      · exact (lq.scale c).add (hr.scale b)
      exact hr.add (lp.scale c)
    obtain ⟨_,_,hprod⟩ := lg.mul lh
    exact live_output hprod

private lemma build_blocks (i j k l m n : F2Fun 6)
    (hi : Live .nil i) (hj : Live .nil j) (hk : Live .nil k) (hl : Live .nil l)
    (hm : Live .nil m) (hn : Live .nil n) :
    ∃ R : MCProgram 6 3, Live R (i*j) ∧ Live R (k*l) ∧ Live R (m*n) := by
  obtain ⟨P,hP,hp⟩ := hi.mul hj
  obtain ⟨Q,hQ,hq⟩ := (hP k hk).mul (hP l hl)
  obtain ⟨R,hR,hr⟩ := (hQ m (hP m hm)).mul (hQ n (hP n hn))
  exact ⟨R, hR _ (hQ _ hp), hR _ hq, hr⟩

private lemma quadratic (i j : V 6) : linearBit i * linearBit j ∈ PolyLe 6 2 := by
  have h := polyLe_mul (linearBit_degree i) (linearBit_degree j)
  rw [show (1:ℕ)+1 = 2 by decide] at h
  exact h

private lemma three_products (a b c : F) (i j k l m n : V 6) :
    let p := linearBit i * linearBit j
    let q := linearBit k * linearBit l
    let r := linearBit m * linearBit n
    ∃ g h : F2Fun 6, g ∈ PolyLe 6 2 ∧ h ∈ PolyLe 6 2 ∧
    ((fun x => a*(q x*r x) + b*(p x*r x) + c*(p x*q x)) - g*h) ∈ PolyLe 6 3 ∧
    ∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ C.computes (fun x _ => z2ToBool ((g*h) x)) := by
  intro p q r
  obtain ⟨R,hp,hq,hr⟩ := build_blocks _ _ _ _ _ _
    (linearBit_live i) (linearBit_live j) (linearBit_live k) (linearBit_live l)
    (linearBit_live m) (linearBit_live n)
  exact last_product R a b c p q r
    (quadratic i j)
    (quadratic k l)
    (quadratic m n)
    hp hq hr

private lemma normal_circuit (E : Triple2 ≃ₗ[F] V 6) (a b c : F) :
    ∃ g h : F2Fun 6, g ∈ PolyLe 6 2 ∧ h ∈ PolyLe 6 2 ∧
    ((fun x => normal a b c (coords E x)) - g*h) ∈ PolyLe 6 3 ∧
    ∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ C.computes (fun x _ => z2ToBool ((g*h) x)) := by
  simpa only [normal, coords, block, Pi.mul_apply] using three_products a b c
    (E ((1,0),0,0)) (E ((0,1),0,0)) (E (0,(1,0),0)) (E (0,(0,1),0))
    (E (0,0,(1,0))) (E (0,0,(0,1)))

/-- Every quartic class, represented by any polynomial of degree at most
four, is one product of quadratics in the associated graded algebra. -/
theorem lambda4_f2_6_mc_le_4 (f : F2Fun 6) (hf : f ∈ PolyLe 6 4) :
    ∃ g h : F2Fun 6, g ∈ PolyLe 6 2 ∧ h ∈ PolyLe 6 2 ∧ (f - g*h) ∈ PolyLe 6 3 ∧
    ∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ C.computes (fun x _ => z2ToBool ((g*h) x)) := by
  obtain ⟨E,a,b,c,he⟩ := dickson (moment f) (moment_alt f hf)
  obtain ⟨g,h,dg,dh,hsub,hc⟩ := normal_circuit E a b c
  refine ⟨g,h,dg,dh,?_,hc⟩
  let z : F2Fun 6 := fun x => normal a b c (coords E x)
  have dz : z ∈ PolyLe 6 4 := by
    have h' := Submodule.add_mem (PolyLe 6 4) (polyLe_mono (by decide : 3 ≤ 4) hsub)
      (polyLe_mul dg dh)
    rwa [sub_add_cancel] at h'
  have drop : f-z ∈ PolyLe 6 3 := by
    apply moment_drop _ (Submodule.sub_mem _ hf dz)
    intro u v
    obtain ⟨i,rfl⟩ := E.surjective u
    obtain ⟨j,rfl⟩ := E.surjective v
    rw [moment_eval]
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
    rw [← moment_eval, he, ← normal_moment, sub_eq_zero]
    symm
    exact Fintype.sum_equiv (Equiv.ofBijective _ (coords_bij E)) _ _ fun x => by
      rw [coord_dot E x i, coord_dot E x j]; rfl
  have hh := Submodule.add_mem _ drop hsub
  rwa [sub_add_sub_cancel] at hh

/-! Real Walsh duality. The signed measure is twisted by the target phase,
so its constraints are independent of the target. -/

def phase (f : V n → F) (x : V n) : ℝ := sign (f x)

def character (a x : V n) : ℝ := sign (dot a x)

def transform (g : V n → ℝ) (a : V n) : ℝ := ∑ x, g x * character a x

def walshL1 (f : V n → F) : ℝ := (∑ a, |transform (phase f) a|) / 2^n

def feasible (ν : V n → ℝ) : Prop := ∀ a, |transform ν a| ≤ 1

def correlation (ν : V n → ℝ) (f : V n → F) : ℝ := ∑ x, ν x * phase f x

private lemma sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  revert a b; decide

private lemma char_symm (a x : V n) : character a x = character x a := by
  rw [character, character, dot_flip a]

private lemma char_orth (a b : V n) :
    ∑ x, character a x * character b x = if a = b then (2:ℝ)^n else 0 := by
  have step (x : V n) :
      character a x * character b x = (sign (0 + dot (a+b) x) : ℝ) := by
    rw [zero_add, dot_flip (a+b), map_add, sign_add, Int.cast_mul, dot_flip x a, dot_flip x b]
    rfl
  simp only [step, ← Int.cast_sum]
  split
  next h =>
    subst b
    have he : a+a = 0 := funext fun _ => z2_add_self _
    simp [he, dot_apply, sign]
  next h =>
    have hn : a+b ≠ 0 := fun he => h ((eq_neg_of_add_eq_zero_left he).trans (by
      funext i; exact z2_neg_eq _))
    rw [← bias, bias_linear _ _ (dot_ne hn), Int.cast_zero]

private lemma transform_twice (g : V n → ℝ) (x : V n) :
    transform (transform g) x = 2^n * g x := by
  simp only [transform, sum_mul, mul_assoc]
  rw [sum_comm]
  have ho (y : V n) : (∑ a, character a y * character x a) =
      if y = x then (2:ℝ)^n else 0 := by
    simp_rw [fun a => char_symm a y]
    exact char_orth y x
  simp [← mul_sum, ho, mul_ite]; rw [mul_comm]

private lemma transform_adj (f g : V n → ℝ) :
    ∑ x, transform f x * g x = ∑ x, f x * transform g x := by
  simp only [transform, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [char_symm i j]; ring

private lemma transform_inner (f g : V n → ℝ) :
    ∑ x, transform f x * transform g x = 2^n * ∑ x, f x * g x := by
  rw [transform_adj]
  simp only [transform_twice, mul_sum, mul_left_comm (f _) ((2:ℝ)^n)]

private lemma parseval (f : V n → F) :
    ∑ a, (transform (phase f) a)^2 = (2:ℝ)^n * 2^n := by
  have h (x : V n) : phase f x * phase f x = 1 := by
    unfold phase sign; split <;> norm_num
  simp only [sq, transform_inner, h, sum_const, card_univ, dim_card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_one]

private lemma walsh_sq (f : V n → F) : (walshL1 f)^2 ≤ 2^n := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : V n => (1:ℝ))
    (fun a => |transform (phase f) a|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs,
    parseval, dim_card, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [walshL1, div_pow, div_le_iff₀ (by positivity), sq ((2:ℝ)^n)]
  exact h

private lemma dual_le (f : V n → F) (ν : V n → ℝ) (hν : feasible ν) :
    |correlation ν f| ≤ walshL1 f := by
  rw [walshL1, le_div_iff₀ (by positivity), mul_comm, correlation,
    ← abs_of_pos (show (0:ℝ) < 2^n by positivity), ← abs_mul, ← transform_inner]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hν i)

private lemma dual_saturated (f : V n → F) :
    ∃ ν : V n → ℝ, (∀ a, |transform ν a| = 1) ∧ |correlation ν f| = walshL1 f := by
  let g := transform (phase f)
  let s : V n → ℝ := fun a => if g a < 0 then -1 else 1
  let ν : V n → ℝ := fun x => transform s x / 2^n
  have hs (a) : s a * g a = |g a| := by
    unfold s; split
    next h => rw [abs_of_neg h, neg_one_mul]
    next h => rw [abs_of_nonneg (le_of_not_gt h), one_mul]
  refine ⟨ν, ?_, ?_⟩
  · intro a
    have h : transform ν a = s a := by
      calc
        _ = transform (transform s) a / 2^n := by
          unfold transform ν
          rw [sum_div]
          exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
        _ = _ := by rw [transform_twice]; field_simp
    rw [h]; unfold s; split <;> norm_num
  · have he : correlation ν f = walshL1 f := by
      simp only [correlation, ν, div_mul_eq_mul_div, ← sum_div, transform_adj]
      change (∑ x, s x * g x) / 2^n = _
      simp only [hs]; rfl
    rw [he, abs_of_nonneg (by unfold walshL1; positivity)]

private lemma dual_attained (f : V n → F) :
    ∃ ν : V n → ℝ, feasible ν ∧ |correlation ν f| = walshL1 f := by
  obtain ⟨ν,hν,he⟩ := dual_saturated f
  exact ⟨ν,fun a => (hν a).le,he⟩

theorem signed_measure_l1_mc_ceiling (f : V n → F) :
    IsGreatest {r : ℝ | ∃ ν, feasible ν ∧ |correlation ν f| = r} (walshL1 f) ∧
    Real.logb 2 (walshL1 f) ≤ (n:ℝ) / 2 := by
  refine ⟨⟨dual_attained f, ?_⟩, ?_⟩
  · rintro r ⟨ν, hν, rfl⟩; exact dual_le f ν hν
  by_cases hz : walshL1 f = 0
  · simp [hz]; positivity
  have hp := lt_of_le_of_ne (show 0 ≤ walshL1 f by unfold walshL1; positivity) (Ne.symm hz)
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (pow_pos hp 2) (walsh_sq f)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

/-- One product doubles the bound on correlations with the old readouts. -/
theorem signed_gate_step (ν : V n → ℝ) (t u v : V n → F) (M : ℝ)
    (h : ∀ f ∈ [t,t+u,t+v,t+u+v], |correlation ν f| ≤ M) :
    |correlation ν (t+u*v)| ≤ 2*M := by
  have step (x : V n) : 2 * (ν x * phase (t+u*v) x) =
      ν x * phase t x + ν x * phase (t+u) x + ν x * phase (t+v) x -
      ν x * phase (t+u+v) x := by
    have hs : 2 * phase (t+u*v) x =
        phase t x + phase (t+u) x + phase (t+v) x - phase (t+u+v) x := by
      unfold phase
      exact_mod_cast sign_and (t x) (u x) (v x)
    linear_combination ν x * hs
  have he : 2 * correlation ν (t+u*v) = correlation ν t + correlation ν (t+u) +
      correlation ν (t+v) - correlation ν (t+u+v) := by
    simp only [correlation, mul_sum, step, sum_add_distrib, sum_sub_distrib]
  have h0 := abs_le.mp (h t (by simp))
  have h1 := abs_le.mp (h (t+u) (by simp))
  have h2 := abs_le.mp (h (t+v) (by simp))
  have h3 := abs_le.mp (h (t+u+v) (by simp))
  apply abs_le.mpr; constructor <;> linarith

variable {d : ℕ}

/-- An affine parametrization can be tested on arbitrary affine probes. -/
def AffineInputs (X : V d → Bits n) : Prop :=
  ∀ L : MCAffine n, ∃ (a : V d) (c : F), ∀ z, boolToZ2 (L.eval (X z)) = c + dot a z

def operand (P : MCProgram n m) (L : MCAffine (n+m)) : F2Fun n :=
  fun x => boolToZ2 (L.eval (P.evalWires x))

/-- Count actual left-operand agreements on the entire parametrized set. -/
def matchesOn (X Y : V d → Bits n) (P : MCProgram n m) : ℕ :=
  MCProgram.rec (motive := fun _ _ => ℕ) 0
    (fun Q g j => j + if ∀ z, operand Q g.left (X z) = operand Q g.left (Y z) then 1 else 0) P

private lemma matches_snoc (X Y : V d → Bits n) (P : MCProgram n m) (g : MCGate (n+m)) :
    matchesOn X Y (P.snoc g) = matchesOn X Y P +
      if ∀ z, operand P g.left (X z) = operand P g.left (Y z) then 1 else 0 := rfl

private lemma matches_le (X Y : V d → Bits n) (P : MCProgram n m) : matchesOn X Y P ≤ m := by
  induction P with
  | nil => exact le_rfl
  | snoc P g ih => rw [matches_snoc]; split <;> omega

private lemma truncate_eval (L : MCAffine (k+1)) (v : Bits k) (b : Bool) :
    boolToZ2 (L.eval (Fin.snoc (α := fun _ => Bool) v b)) =
      boolToZ2 ((MCAffine.mk L.const (fun i : Fin k => L.mask i.castSucc)).eval v) +
      boolToZ2 (L.mask (Fin.last k)) * boolToZ2 b := by
  rw [mcAffine_eval_z2, mcAffine_eval_z2, Fin.sum_univ_castSucc]
  simp [add_assoc]

private lemma peel_readout (P : MCProgram n m) (g : MCGate (n+m)) (f : F2Fun n)
    (hf : Live (P.snoc g) f) :
    ∃ t v, Live P t ∧ Live P v ∧ f = t + operand P g.left * v := by
  obtain ⟨L,hL⟩ := hf
  let A : MCAffine (n+m) := ⟨L.const, fun i => L.mask i.castSucc⟩
  have hr : Live P (operand P g.right) := ⟨_,fun _ => rfl⟩
  refine ⟨operand P A, _, ⟨A,fun _ => rfl⟩, hr.scale (boolToZ2 (L.mask (Fin.last (n+m)))), ?_⟩
  funext x
  rw [← hL]
  simp only [MCProgram.evalWires, truncate_eval (k := n+m), boolToZ2_and, operand,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, A]
  ring

private def Joint (P : MCProgram n m) (X Y : V d → Bits n) (t : V d → F) : Prop :=
  ∃ u v, Live P u ∧ Live P v ∧ t = u ∘ X + v ∘ Y

private lemma Joint.add {P : MCProgram n m} {X Y : V d → Bits n} {a b : V d → F}
    (ha : Joint P X Y a) (hb : Joint P X Y b) : Joint P X Y (a+b) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := ha
  obtain ⟨r,s,hr,hs,rfl⟩ := hb
  refine ⟨_,_,hp.add hr,hq.add hs,?_⟩
  funext z; simp only [Pi.add_apply, Function.comp_apply]; ring

private lemma Joint.left (P : MCProgram n m) (X Y : V d → Bits n) {f : F2Fun n}
    (h : Live P f) : Joint P X Y (f ∘ X) :=
  ⟨f,0,h,live_zero P,by funext; simp⟩

private lemma Joint.right (P : MCProgram n m) (X Y : V d → Bits n) {f : F2Fun n}
    (h : Live P f) : Joint P X Y (f ∘ Y) :=
  ⟨0,f,live_zero P,h,by funext; simp⟩

private lemma joint_step {P : MCProgram n m} {X Y : V d → Bits n} {ν : V d → ℝ} {M : ℝ}
    (hb : ∀ t, Joint P X Y t → |correlation ν t| ≤ M)
    {t u v} (ht : Joint P X Y t) (hu : Joint P X Y u) (hv : Joint P X Y v) :
    |correlation ν (t+u*v)| ≤ 2*M := by
  apply signed_gate_step
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact hb _ ht
  · exact hb _ (ht.add hu)
  · exact hb _ (ht.add hv)
  · exact hb _ ((ht.add hu).add hv)

private lemma joint_two {P : MCProgram n m} {X Y : V d → Bits n} {ν : V d → ℝ} {M : ℝ}
    (hb : ∀ t, Joint P X Y t → |correlation ν t| ≤ M)
    {t u v w z} (ht : Joint P X Y t) (hu : Joint P X Y u) (hv : Joint P X Y v)
    (hw : Joint P X Y w) (hz : Joint P X Y z) :
    |correlation ν (t+u*v+w*z)| ≤ 2*(2*M) := by
  apply signed_gate_step
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact joint_step hb ht hu hv
  · rw [add_right_comm]; exact joint_step hb (ht.add hw) hu hv
  · rw [add_right_comm]; exact joint_step hb (ht.add hz) hu hv
  · rw [add_right_comm t, add_right_comm (t+w)]
    exact joint_step hb ((ht.add hw).add hz) hu hv

private lemma joint_base {X Y : V d → Bits n} (hx : AffineInputs X) (hy : AffineInputs Y)
    {ν : V d → ℝ} (hν : feasible ν) (t : V d → F) (ht : Joint .nil X Y t) :
    |correlation ν t| ≤ 1 := by
  obtain ⟨u,v,⟨L,hl⟩,⟨R,hr⟩,rfl⟩ := ht
  obtain ⟨a,c,ha⟩ := hx L
  obtain ⟨b,e,hb⟩ := hy R
  have he (z) : (u ∘ X + v ∘ Y) z = c+e + dot (a+b) z := by
    rw [Pi.add_apply, Function.comp_apply, Function.comp_apply, ← hl, ← hr]
    change boolToZ2 (L.eval (X z)) + boolToZ2 (R.eval (Y z)) = _
    rw [ha,hb,dot_flip (a+b), map_add, dot_flip z a, dot_flip z b]
    ring
  have hh : correlation ν (u ∘ X + v ∘ Y) = (sign (c+e) : ℝ) * transform ν (a+b) := by
    simp only [correlation, phase, he, sign_add, Int.cast_mul, transform, character, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hs : |(sign (c+e) : ℝ)| = 1 := by unfold sign; split <;> norm_num
  rw [hh, abs_mul, hs, one_mul]; exact hν _

private lemma joint_bound {X Y : V d → Bits n} (hx : AffineInputs X) (hy : AffineInputs Y)
    {ν : V d → ℝ} (hν : feasible ν) (P : MCProgram n m) :
    ∀ t, Joint P X Y t → |correlation ν t| ≤ 2^(2*m-matchesOn X Y P) := by
  induction P with
  | nil => simpa [matchesOn] using joint_base hx hy hν
  | @snoc m P g ih =>
    rintro _ ⟨u,v,hu,hv,rfl⟩
    obtain ⟨s,p,hs,hp,rfl⟩ := peel_readout P g u hu
    obtain ⟨t,q,ht,hq,rfl⟩ := peel_readout P g v hv
    let L := operand P g.left
    have hl : Live P L := ⟨g.left,fun _ => rfl⟩
    have hst : Joint P X Y (s ∘ X + t ∘ Y) := ⟨s,t,hs,ht,rfl⟩
    have eq : (s+L*p) ∘ X + (t+L*q) ∘ Y =
        s ∘ X + t ∘ Y + (L ∘ X) * (p ∘ X) + (L ∘ Y) * (q ∘ Y) := by
      funext; simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]; ring
    rw [eq, matches_snoc]
    have hm := matches_le X Y P
    split
    next he =>
      have heq : L ∘ Y = L ∘ X := funext fun z => (he z).symm
      rw [heq, add_assoc, ← mul_add,
        show 2*(m+1)-(matchesOn X Y P + 1) = 2*m-matchesOn X Y P + 1 by omega, pow_succ']
      exact joint_step ih hst (Joint.left _ _ _ hl) ⟨p,q,hp,hq,rfl⟩
    next =>
      rw [show 2*(m+1)-(matchesOn X Y P + 0) = 2*m-matchesOn X Y P + 1 + 1 by omega,
        pow_succ', pow_succ']
      exact joint_two ih hst (Joint.left _ _ _ hl) (Joint.left _ _ _ hp)
        (Joint.right _ _ _ hl) (Joint.right _ _ _ hq)

private lemma log_bound {f : V d → F} {j : ℕ} (h : walshL1 f ≤ 2^j) :
    Real.logb 2 (walshL1 f) ≤ (j:ℝ) := by
  by_cases hz : walshL1 f = 0
  · simp [hz]
  have hp := lt_of_le_of_ne (show 0 ≤ walshL1 f by unfold walshL1; positivity) (Ne.symm hz)
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
    Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp h

private lemma joint_l1 {X Y : V d → Bits n} (hx : AffineInputs X) (hy : AffineInputs Y)
    (P : MCProgram n m) {t : V d → F} (ht : Joint P X Y t) :
    walshL1 t ≤ 2^(2*m-matchesOn X Y P) := by
  obtain ⟨ν,hν,he⟩ := dual_attained t
  rw [← he]
  exact joint_bound hx hy hν P t ht

def outputPhase (C : MCCircuit n 1) (x : Bits n) : F := boolToZ2 (C.eval x 0)

theorem single_copy_l1_floor (C : MCCircuit n 1) :
    Real.logb 2 (walshL1 (outputPhase C ∘ encode n)) ≤ (C.mcSize : ℝ) := by
  have hx : AffineInputs (encode n) := by
    intro L
    exact ⟨(encode n).symm L.mask, boolToZ2 L.const, fun z => by rw [aff_eval, aff, (encode n).symm_apply_apply]; rfl⟩
  have hm {j : ℕ} (P : MCProgram n j) : matchesOn (encode n) (encode n) P = j := by
    induction P with
    | nil => rfl
    | snoc P g ih => simp [matches_snoc, ih]
  have ht : Live C.prog (outputPhase C) := ⟨C.outputs 0, fun _ => rfl⟩
  have h := joint_l1 hx hx C.prog (Joint.left _ _ _ ht)
  rw [hm, show 2*C.mcSize-C.mcSize = C.mcSize by omega] at h
  exact log_bound h

/-- The matched-gate lower certificate is bounded both by the actual cost
and by Parseval on the parametrizing cube of dimension d = 2n - k. -/
theorem two_copy_l1_mc_ceiling (C : MCCircuit n 1) (X Y : V d → Bits n)
    (hx : AffineInputs X) (hy : AffineInputs Y) (hd : d+k = 2*n)
    (hk : k ≤ matchesOn X Y C.prog) :
    let t := outputPhase C ∘ X + outputPhase C ∘ Y
    walshL1 t ≤ 2^(2*C.mcSize-k) ∧
    (Real.logb 2 (walshL1 t) + k) / 2 ≤ (C.mcSize:ℝ) ∧
    (Real.logb 2 (walshL1 t) + k) / 2 ≤ ((n:ℝ) + k/2) / 2 := by
  intro t
  have ht : Live C.prog (outputPhase C) := ⟨C.outputs 0, fun _ => rfl⟩
  have e : Joint C.prog X Y t := ⟨_,_,ht,ht,rfl⟩
  have h := (joint_l1 hx hy C.prog e).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hk _))
  have hm : k ≤ 2*C.mcSize := (hk.trans (matches_le X Y C.prog)).trans (by omega)
  refine ⟨h, ?_, ?_⟩
  · have hl := log_bound h
    rw [Nat.cast_sub hm] at hl
    push_cast at hl
    linarith
  · have hdim : (d:ℝ)+k = 2*n := by exact_mod_cast hd
    linarith [(signed_measure_l1_mc_ceiling t).2]

/-- The denominator is the largest absolute correlation against an affine
probe. Its constant bit can only negate the result. -/
def probeMax (f : V n → F) (ν : V n → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a => |transform (ν * phase f) a|

private lemma phase_cancel (f : V n → F) (ν : V n → ℝ) :
    ν * phase f * phase f = ν := by
  funext x
  simp only [Pi.mul_apply, phase, sign]; split <;> norm_num

private lemma probe_pos (f : V n → F) (ν : V n → ℝ) (hν : ν ≠ 0) :
    0 < probeMax f ν := by
  by_contra! h
  have he : transform (ν * phase f) = 0 := by
    funext a
    exact abs_nonpos_iff.mp ((le_sup' (fun b => |transform (ν * phase f) b|) (mem_univ a)).trans h)
  have hz : ν * phase f = 0 := by
    funext x
    have hh := transform_twice (ν * phase f) x
    rw [he] at hh
    simpa [transform] using hh.symm
  apply hν
  rw [← phase_cancel f ν, hz, zero_mul]

theorem signed_measure_ratio_exact (f : V n → F) :
    IsGreatest {r : ℝ | ∃ ν : V n → ℝ, ν ≠ 0 ∧ |∑ x, ν x| / probeMax f ν = r}
      (walshL1 f) := by
  constructor
  · obtain ⟨ν,hν,he⟩ := dual_saturated f
    have hm : probeMax f (ν * phase f) = 1 := by
      rw [probeMax, phase_cancel]; apply sup'_eq_of_forall; exact fun a _ => hν a
    refine ⟨ν * phase f, ?_, ?_⟩
    · intro hz
      have hs := congrArg (fun t => t * phase f) hz
      rw [phase_cancel, zero_mul] at hs
      have hh := hν 0
      simp [hs, transform] at hh
    rw [hm, div_one]; exact he
  · rintro _ ⟨ν,hν,rfl⟩
    let M := probeMax f ν
    have hp : 0 < M := probe_pos f ν hν
    let μ : V n → ℝ := fun x => (ν * phase f) x / M
    have hm : feasible μ := by
      intro a
      have eq : transform μ a = transform (ν * phase f) a / M := by
        unfold transform μ
        rw [sum_div]
        exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      rw [eq, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
      exact le_sup' (fun b => |transform (ν * phase f) b|) (mem_univ a)
    have eq : correlation μ f = (∑ x, ν x) / M := by
      unfold correlation μ
      simp only [div_mul_eq_mul_div, ← sum_div]
      exact congrArg (fun t : V n → ℝ => (∑ x, t x) / M) (phase_cancel f ν)
    have h := dual_le f μ hm
    rwa [eq, abs_div, abs_of_pos hp] at h

end

end RhoFloor.Frontier.Track49
