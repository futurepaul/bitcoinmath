module

public import RhoFloor.SyzygyAvoidFloor

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-! Sparse extension gates in the Boolean ring. A simultaneous restriction costs
one unit per direct input when the restrictions are glued back together. -/
namespace RhoFloor.Frontier.Track47
open RhoFloor.SyzygyAvoidFloor RhoFloor.BeamAvoidFloor Finset
open BoolPoly

theorem odd_card_hyperplane_split {α : Type} (S : Finset α) (h : S.card % 2 = 1)
    (P : α → Bool) : ∃ b : Bool, (S.filter fun x => P x = b).card % 2 = 1 := by
  have he := card_filter_add_card_filter_not (s := S) (fun x => P x = true)
  simp only [Bool.not_eq_true] at he
  by_cases ht : (S.filter fun x => P x = true).card % 2 = 1
  · exact ⟨true,ht⟩
  · exact ⟨false, by omega⟩

theorem odd_pin_family {α β : Type} (S : Finset α) (h : S.card % 2 = 1)
    (L : β → α → Bool) (T : Finset β) :
    ∃ U ⊆ S, U.card % 2 = 1 ∧ ∀ j ∈ T, ∀ a ∈ U, ∀ b ∈ U, L j a = L j b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,h,by simp⟩
  | insert j T _ ih =>
    obtain ⟨U,hs,ho,hl⟩ := ih
    obtain ⟨c,hc⟩ := odd_card_hyperplane_split U ho (L j)
    refine ⟨_, (filter_subset _ U).trans hs, hc, ?_⟩
    intro i hi a ha b hb
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    rcases mem_insert.mp hi with rfl | hi
    · exact ea.trans eb.symm
    · exact hl i hi a ha b hb

variable {m t N D s : ℕ}

private theorem restrictDeg (p : BoolPoly (m+t)) (z : Fin t → ZMod 2) :
    ∃ q : BoolPoly m, q.deg ≤ p.deg ∧ ∀ x, q.eval x = p.eval (Fin.append x z) := by
  let v : Fin (m+t) → BoolPoly m := Fin.append BoolPoly.var (fun j => const (z j))
  have hv (i : Fin (m+t)) : (v i).deg ≤ 1 ∧ ∀ x, (v i).eval x = Fin.append x z i := by
    cases i using Fin.addCases <;> simp [v]
  have hprod (S : Finset (Fin (m+t))) :
      (∏ i ∈ S, v i).deg ≤ S.card ∧ ∀ x, (∏ i ∈ S, v i).eval x = ∏ i ∈ S, Fin.append x z i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi]
      refine ⟨(deg_mul_le _ _).trans (by have := (hv i).1; have := ih.1; omega),?_⟩
      intro x
      rw [eval_mul,(hv i).2,ih.2,prod_insert hi]
  refine ⟨∑ S ∈ p.supp, ∏ i ∈ S, v i, deg_sum_le _ _ _ (fun S hS =>
    (hprod S).1.trans (card_le_deg hS)), fun x => ?_⟩
  rw [eval_sum]
  exact sum_congr rfl fun S _ => (hprod S).2 x

/-- The direct inputs of gate j, together with earlier gate values, determine
its value. This includes non-linear gates of unrestricted depth. -/
def Chained (inputs : Fin t → Finset (Fin m)) (z : (Fin m → ZMod 2) → Fin t → ZMod 2) : Prop :=
  ∀ x y j, (∀ i ∈ inputs j, x i = y i) → (∀ k < j, z x k = z y k) → z x j = z y j

theorem chained_constant {inputs : Fin t → Finset (Fin m)}
    {z : (Fin m → ZMod 2) → Fin t → ZMod 2} (h : Chained inputs z)
    (x y : Fin m → ZMod 2) (he : ∀ i ∈ univ.biUnion inputs, x i = y i) : z x = z y := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih => exact h x y j (fun i hi => he i (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)) ih

/-- All assignments to a set of coordinates cannot have cheap restricted identities
unless the original system has a certificate paying just the number of coordinates. -/
private theorem gluePins (G : QuadPrinter m N) (T : Finset (Fin m))
    (h : ∀ a : Fin m → ZMod 2, ∃ q : Fin N → BoolPoly m,
      (∀ j, (q j).deg + 2 ≤ D) ∧
      ∀ x, (∀ i ∈ T, x i = a i) → (∑ j, (q j * pinPoly G 0 j).eval x) = 1) :
    Nonempty (SyzygyDegDCert (T.card+D) G 0) := by
  induction T using Finset.induction_on generalizing D with
  | empty =>
    obtain ⟨q,hq,he⟩ := h 0
    rw [card_empty,zero_add]
    exact ⟨q,hq,ext_eval (fun x => by rw [eval_sum, eval_one]; exact he x (by simp))⟩
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi, show T.card+1+D = T.card+(D+1) by omega]
    apply ih
    intro a
    obtain ⟨q₀,h₀,e₀⟩ := h (Function.update a i 0)
    obtain ⟨q₁,h₁,e₁⟩ := h (Function.update a i 1)
    refine ⟨fun j => (1 + BoolPoly.var i) * q₀ j + BoolPoly.var i * q₁ j, ?_, ?_⟩
    · intro j
      have hvar := deg_add_le (1 : BoolPoly m) (BoolPoly.var i)
      have ha := deg_mul_le (1 + BoolPoly.var i) (q₀ j)
      have hb := deg_mul_le (BoolPoly.var i) (q₁ j)
      have hc := deg_add_le ((1 + BoolPoly.var i) * q₀ j) (BoolPoly.var i * q₁ j)
      simp only [deg_one,deg_var] at hvar ha hb
      have := h₀ j
      have := h₁ j
      dsimp only
      omega
    · intro x hx
      have hh : ∀ j ∈ insert i T, x j = Function.update a i (x i) j := by
        intro j hj
        by_cases he : j = i
        · simp [he]
        · rw [Function.update_of_ne he]; exact hx j ((mem_insert.mp hj).resolve_left he)
      rcases f2_eq_zero_or_one (x i) with hz | hz
      · rw [hz] at hh
        simpa [hz] using e₀ x hh
      · rw [hz] at hh
        simpa [hz, show (1:ZMod 2)+1=0 by decide] using e₁ x hh

/-- Semantic interface to an extended quadratic printer. On evaluation at its gates
the first N pins agree with the original system and the remaining pins vanish. -/
def GateLift (G : QuadPrinter m N) (F : QuadPrinter (m+t) (N+t))
    (z : (Fin m → ZMod 2) → Fin t → ZMod 2) : Prop :=
  ∀ x, (∀ i, (pinPoly F 0 (Fin.castAdd t i)).eval (Fin.append x (z x)) =
                (pinPoly G 0 i).eval x) ∧
       (∀ j, (pinPoly F 0 (Fin.natAdd N j)).eval (Fin.append x (z x)) = 0)

theorem sparseExt_transfer {G : QuadPrinter m N} {F : QuadPrinter (m+t) (N+t)}
    {inputs : Fin t → Finset (Fin m)} {z : (Fin m → ZMod 2) → Fin t → ZMod 2}
    (hc : Chained inputs z) (hf : GateLift G F z) (cert : SyzygyDegDCert D F 0) :
    Nonempty (SyzygyDegDCert ((univ.biUnion inputs).card+D) G 0) := by
  apply gluePins
  intro a
  choose q hd he using fun i : Fin N => restrictDeg (cert.q (Fin.castAdd t i)) (z a)
  refine ⟨q,fun j => (Nat.add_le_add_right (hd j) 2).trans (cert.hDeg _),?_⟩
  intro x hx
  have hz := chained_constant hc x a hx
  have hs := congrArg (BoolPoly.eval (Fin.append x (z x))) cert.hSum
  rw [eval_sum,Fin.sum_univ_add,eval_one] at hs
  simp only [eval_mul,(hf x).1,(hf x).2,mul_zero,sum_const_zero,add_zero] at hs
  simp only [eval_mul,he,← hz]
  exact hs

theorem mod3Tseitin_chained_sparseExt_syzygy_deg_lower {n E c_num c_den : ℕ}
    (H : Reg3Graph n E) (hn : 2 ≤ n) (hExp : H.IsEdgeExpander c_num c_den)
    (r : Fin n → ZMod 3) (hunbal : ∑ w : Fin n, r w ≠ 0)
    (inputs : Fin t → Finset (Fin (2*E))) (hs : ∀ i, (inputs i).card ≤ 2*s)
    (z : (Fin (2*E) → ZMod 2) → Fin t → ZMod 2) (hc : Chained inputs z)
    (F : QuadPrinter (2*E+t) (E+2*n+t)) (hf : GateLift (mod3TseitinPrinter H r) F z)
    (hD : 3 * c_den * (2*s*t + D + 1) < c_num * n) :
    IsEmpty (SyzygyDegDCert D F 0) := by
  have hcard : (univ.biUnion inputs).card ≤ 2*s*t :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ => hs i)).trans (by simp [mul_comm]))
  have hl : 3*c_den*((univ.biUnion inputs).card+D+1) < c_num*n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hD
  have h := (mod3Tseitin_expander_syzygy_deg_lower H hn hExp r hunbal hl).2.1
  exact ⟨fun cert => h.false (sparseExt_transfer hc hf cert).some⟩

/-- A second elimination argument pays one degree per quadratic gate, regardless
of sparsity. A squarefree monomial uses the last gate at most once. -/
private theorem lastGateDeg (q : BoolPoly m) (hq : q.deg ≤ 2) (p : BoolPoly (m+1)) :
    ∃ r : BoolPoly m, r.deg ≤ p.deg+1 ∧
      ∀ x, r.eval x = p.eval (Fin.append x (fun _ : Fin 1 => q.eval x)) := by
  let v : Fin (m+1) → BoolPoly m := Fin.append BoolPoly.var (fun _ : Fin 1 => q)
  let j := Fin.natAdd m (0 : Fin 1)
  have hv (i : Fin (m+1)) : (v i).deg ≤ 1 + (if i = j then 1 else 0) ∧
      ∀ x, (v i).eval x = Fin.append x (fun _ : Fin 1 => q.eval x) i := by
    cases i using Fin.addCases with
    | left i => simp [v]
    | right i =>
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [v,j] using hq
  have hprod (S : Finset (Fin (m+1))) :
      (∏ i ∈ S, v i).deg ≤ S.card + (if j ∈ S then 1 else 0) ∧
      ∀ x, (∏ i ∈ S, v i).eval x = ∏ i ∈ S, Fin.append x (fun _ : Fin 1 => q.eval x) i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi]
      refine ⟨(deg_mul_le _ _).trans ?_,?_⟩
      · have := (hv i).1
        have := ih.1
        by_cases he : i = j
        · subst i; simp only [hi,mem_insert_self,↓reduceIte] at *; omega
        · simp only [mem_insert, Ne.symm he,false_or,he,↓reduceIte] at *
          omega
      · intro x
        rw [eval_mul,(hv i).2,ih.2,prod_insert hi]
  refine ⟨∑ S ∈ p.supp, ∏ i ∈ S, v i, deg_sum_le _ _ _ (fun S hS =>
    (hprod S).1.trans (by have := card_le_deg hS; split <;> omega)), fun x => ?_⟩
  rw [eval_sum]
  exact sum_congr rfl fun S _ => (hprod S).2 x

theorem lastGate_transfer {G : QuadPrinter m N} {F : QuadPrinter (m+1) (N+1)}
    (q : BoolPoly m) (hq : q.deg ≤ 2)
    (hf : GateLift G F (fun x _ => q.eval x)) (cert : SyzygyDegDCert D F 0) :
    Nonempty (SyzygyDegDCert (D+1) G 0) := by
  choose r hd he using fun i : Fin N => lastGateDeg q hq (cert.q (Fin.castAdd 1 i))
  refine ⟨r,fun i => by have := hd i; have := cert.hDeg (Fin.castAdd 1 i); omega,?_⟩
  apply ext_eval
  intro x
  have hs := congrArg (BoolPoly.eval (Fin.append x (fun _ : Fin 1 => q.eval x))) cert.hSum
  rw [eval_sum,Fin.sum_univ_add,eval_one] at hs
  simp only [eval_mul,(hf x).1,(hf x).2,mul_zero,sum_const_zero,add_zero] at hs
  simp only [eval_sum,eval_mul,eval_one,he]
  exact hs

inductive QuadChain (G : QuadPrinter m N) : {a b : ℕ} → QuadPrinter a b → ℕ → Prop
  | base : QuadChain G G 0
  | gate {a b t} {H : QuadPrinter a b} {F : QuadPrinter (a+1) (b+1)}
      (q : BoolPoly a) : q.deg ≤ 2 → GateLift H F (fun x _ => q.eval x) →
      QuadChain G H t → QuadChain G F (t+1)

theorem quadChain_transfer {G : QuadPrinter m N} {a b} {F : QuadPrinter a b}
    (hc : QuadChain G F t) (cert : SyzygyDegDCert D F 0) :
    Nonempty (SyzygyDegDCert (D+t) G 0) := by
  induction hc generalizing D with
  | base => exact ⟨cert⟩
  | @gate _ _ u _ _ q hq hf _ ih =>
    rw [show D+(u+1) = D+1+u by omega]
    exact ih (lastGate_transfer q hq hf cert).some

theorem mod3Tseitin_quadChain_lower {n E c_num c_den a b : ℕ}
    (H : Reg3Graph n E) (hn : 2 ≤ n) (hExp : H.IsEdgeExpander c_num c_den)
    (r : Fin n → ZMod 3) (hunbal : ∑ w : Fin n, r w ≠ 0)
    (F : QuadPrinter a b) (hc : QuadChain (mod3TseitinPrinter H r) F t)
    (hD : 3*c_den*(D+t+1) < c_num*n) : IsEmpty (SyzygyDegDCert D F 0) := by
  have he := (mod3Tseitin_expander_syzygy_deg_lower H hn hExp r hunbal hD).2.1
  exact ⟨fun cert => he.false (quadChain_transfer hc cert).some⟩

end RhoFloor.Frontier.Track47
