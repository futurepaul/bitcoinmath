module

public import RhoFloor.Frontier.Track62L1VectorBrooksAndSanov

/-! Finite input lengths, compressed programs, and reachability in the proof model. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Track59 FreeGroup List

private abbrev Runs (q : ℕ) (S : Set F₄) :=
  Steps (fun x : F₄ => x = 1 ∨ ∃ i, x = of i) Inv.inv (· * ·)
    (fun d : Empty => d.elim) q [] S

private def Cost (x : F₄) (k : ℕ) := ∀ ⦃q S⦄, Runs q S →
  ∃ q' S', Runs q' S' ∧ S ⊆ S' ∧ x ∈ S' ∧ q' ≤ q+k

private theorem Cost.mono {x k l} (hx : Cost x k) (h : k ≤ l) : Cost x l := by
  intro q S run
  obtain ⟨r,T,rr,hs,ht,hr⟩ := hx run
  exact ⟨r,T,rr,hs,ht,by omega⟩

private theorem Cost.mul {x y k l} (hx : Cost x k) (hy : Cost y l) :
    Cost (x*y) (k+l+1) := by
  intro q S run
  obtain ⟨r,T,rr,hs,ht,hr⟩ := hx run
  obtain ⟨u,V,ru,hv,hy',hu⟩ := hy rr
  exact ⟨_,_,ru.plus (hv ht) hy', (hs.trans hv).trans (Set.subset_insert _ _),Set.mem_insert _ _,by omega⟩

private theorem Cost.inv {x k} (hx : Cost x k) : Cost x⁻¹ (k+1) := by
  intro q S run
  obtain ⟨r,T,rr,hs,ht,hr⟩ := hx run
  exact ⟨_,_,rr.flip ht,hs.trans (Set.subset_insert _ _),Set.mem_insert _ _,by omega⟩

private theorem cost_one : Cost 1 1 := fun _ _ run =>
  ⟨_,_,run.base (Or.inl rfl),Set.subset_insert _ _,Set.mem_insert _ _,le_rfl⟩

private theorem cost_mk (w : List (F2xF2Gen × Bool)) :
    Cost (FreeGroup.mk w) (3*w.length+1) := by
  induction w with
  | nil => exact cost_one
  | cons c w ih =>
    obtain ⟨i,b⟩ := c
    have hi : Cost (of i) 1 := fun _ _ run =>
      ⟨_,_,run.base (Or.inr ⟨i,rfl⟩),Set.subset_insert _ _,Set.mem_insert _ _,le_rfl⟩
    rw [length_cons]
    cases b
    · exact (hi.inv.mul ih).mono (by omega)
    · exact (hi.mul ih).mono (by omega)

private theorem binary_power (x : F₄) (L M : ℕ) (hm : M < 2^L) {q S}
    (run : Runs q S) (hx : x ∈ S) :
    ∃ q' S', Runs q' S' ∧ S ⊆ S' ∧ x^M ∈ S' ∧ q' ≤ q+2*L+1 := by
  induction L generalizing M with
  | zero =>
    simp only [pow_zero] at hm
    rw [show M = 0 by omega,pow_zero]
    exact cost_one run
  | succ L ih =>
    rw [pow_succ] at hm
    obtain ⟨r,T,rr,hs,ht,hr⟩ := ih (M/2) (by omega)
    have hh := rr.plus ht ht
    have hh' : x^(M/2)*x^(M/2) ∈ insert (x^(M/2)*x^(M/2)) T := Set.mem_insert _ _
    have hu := hs.trans (Set.subset_insert (x^(M/2)*x^(M/2)) T)
    rcases show M = M/2 + M/2 ∨ M = M/2 + M/2 + 1 by omega with h | h
    · exact ⟨_,_,hh,hu,by rw [congrArg (fun a : ℕ => x^a) h,pow_add]; exact hh',by omega⟩
    · exact ⟨_,_,hh.plus hh' (hu hx),hu.trans (Set.subset_insert _ _),
        by rw [congrArg (fun a : ℕ => x^a) h,pow_succ,pow_add]; exact Set.mem_insert _ _,by omega⟩

private theorem cost_prod (u : List F₄) (k : ℕ) (h : ∀ x ∈ u, Cost x k) :
    Cost u.prod (u.length*(k+1)+1) := by
  induction u with
  | nil => simpa using cost_one
  | cons x u ih =>
    rw [prod_cons,length_cons,Nat.succ_mul]
    exact ((h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))).mono (by omega)

theorem f2xF2_target_compressed (n : ℕ) (hn : 2 ≤ n) :
    ∃ w : WordDag F2xF2Gen, w.eval = f2xF2TargetWord n (2*n-3) ∧
      w.proofSize ≤ n * (22 * Nat.clog 2 n + 55) + 1 := by
  let L := Nat.clog 2 n
  let M := 2*n-3
  have hm : M < 2^(L+1) := by
    have hh : n ≤ 2^L := Nat.le_pow_clog (by decide) n
    rw [pow_succ]; omega
  have cell (j : Fin n) : Cost (targetCells n M j).loop (22*L+54) := by
    let g := (targetCells n M j).atWord
    have hg : Cost g (11*L+19) := by
      change Cost (FreeGroup.map Sum.inl ((FreeGroup.mk (bifixWord j L))^M)) _
      rw [map_pow,FreeGroup.map.mk]
      intro q S run
      obtain ⟨r,T,rr,hs,ht,hr⟩ := cost_mk ((bifixWord j L).map (Prod.map Sum.inl id)) run
      obtain ⟨t,U,rt,hu,hx,he⟩ := binary_power _ _ _ hm rr ht
      rw [length_map] at hr
      have := (bifixWord_spec j L).2
      exact ⟨_,_,rt,hs.trans hu,hx,by omega⟩
    have hc := cost_mk (square false false).toWord
    rw [mk_toWord] at hc
    have h4 : (square false false).toWord.length ≤ 4 := by decide
    exact ((hg.mul (hc.mono (show 3*(square false false).toWord.length+1 ≤ 13 by omega))).mul
      hg.inv).mono (by omega)
  have ht := cost_prod (List.ofFn (fun j => (targetCells n M j).loop)) (22*L+54)
    (by intro g hg; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg; exact cell j)
  rw [length_ofFn] at ht
  obtain ⟨q,S,run,_,out,hq⟩ := ht Steps.start
  exact ⟨⟨q,[],S,_,run,out⟩,rfl,by simpa [L] using hq⟩

theorem caterpillar_area_eq (n : ℕ) :
    vanKampenArea (caterpillar n) = n ∧ homArea (caterpillar n) = n := by
  have low (m : ℕ) (c : Fin m → Cell) (h : HomFills c (caterpillar n)) : n ≤ m := by
    have t := h totalCut 1
    simp [caterpillar,fill_fee,totalCut_cell,catCells] at t
    have u : ∑ i, (if (c i).positive then (1:ℤ) else -1) ≤ ∑ _ : Fin m, (1:ℤ) :=
      Finset.sum_le_sum fun _ _ => by split <;> norm_num
    rw [t] at u
    simpa using u
  have h : HomFills (catCells n) (caterpillar n) := fun _ _ => rfl
  constructor
  · exact le_antisymm (Nat.sInf_le (show n ∈ {m | ∃ c : Fin m → Cell,
        fill c = caterpillar n} from ⟨catCells n,rfl⟩))
      (le_csInf ⟨n,catCells n,rfl⟩ (by rintro m ⟨c,hc⟩; exact low m c (by rw [← hc]; exact fun _ _ => rfl)))
  · exact le_antisymm (Nat.sInf_le (show n ∈ {m | ∃ c : Fin m → Cell,
        HomFills c (caterpillar n)} from ⟨catCells n,h⟩))
      (le_csInf ⟨n,catCells n,h⟩ (by rintro m ⟨c,hc⟩; exact low m c hc))


private def spine (L t : ℕ) : F₄ := FreeGroup.map Sum.inl (catPrefix L t)

private def train (L t : ℕ) := (List.ofFn fun j : Fin t =>
  spine L (j.val+1) * square false false * (spine L (j.val+1))⁻¹).prod

theorem caterpillar_length (n : ℕ) : (caterpillar n).toWord.length ≤
    n * (2*(3*Nat.clog 2 n + 5) + 4) := by
  let L := Nat.clog 2 n
  let K := 3*L + 5
  have h (t : ℕ) : FreeGroup.norm (spine L t) ≤ t*K ∧
      FreeGroup.norm (train L t * spine L t) ≤ t*(K+4) := by
    induction t with
    | zero => simp [spine,catPrefix,train]; rfl
    | succ t ih =>
      let w : F₄ := FreeGroup.map Sum.inl (FreeGroup.mk (bifixWord t L))
      have hw : FreeGroup.norm w ≤ K := by
        unfold w
        rw [FreeGroup.map.mk]
        exact norm_mk_le.trans (by rw [length_map]; exact (bifixWord_spec t L).2)
      have hs : spine L (t+1) = spine L t * w := by
        unfold spine catPrefix w
        rw [range_succ,flatMap_append,flatMap_singleton,← mul_mk,_root_.map_mul]
      have ht : train L (t+1) * spine L (t+1) =
          train L t * spine L t * w * square false false := by
        unfold train
        rw [List.ofFn_succ',concat_eq_append,prod_append,prod_singleton]
        simp only [Fin.val_castSucc,Fin.val_last,hs]
        group
      rw [ht,hs,Nat.succ_mul,Nat.succ_mul]
      refine ⟨(FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add ih.1 hw),?_⟩
      have he : FreeGroup.norm (square false false) ≤ 4 := by decide
      rw [← add_assoc]
      exact (FreeGroup.norm_mul_le _ _).trans
        (Nat.add_le_add ((FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add ih.2 hw)) he)
  change FreeGroup.norm (train L n) ≤ n*(2*K+4)
  have hh := FreeGroup.norm_mul_le (train L n * spine L n) (spine L n)⁻¹
  rw [mul_inv_cancel_right,norm_inv_eq] at hh
  exact hh.trans ((Nat.add_le_add (h n).2 (h n).1).trans (by nlinarith))

/-- A positive cell product can be built in any extension, using only the
original square and arbitrary conjugations. The seed remains available. -/
theorem positive_fill_reachable {s n : ℕ} (W : Definitions F2xF2Gen s)
    (c : Fin n → Cell) (hc : ∀ i, (c i).i = false ∧ (c i).j = false ∧ (c i).positive) :
    ∃ P : ProofDag _ (f2xF2ExtRelators W), P.evalProof = FreeGroup.map Sum.inl (fill c) := by
  let f : F₄ →* FreeGroup (F2xF2Gen ⊕ Fin s) := FreeGroup.map Sum.inl
  let b := f (square false false)
  have hb : f2xF2ExtRelators W b := Or.inl ⟨false,false,rfl⟩
  have aux (l : List F₄) (hl : ∀ y ∈ l, ∃ g, y = g * square false false * g⁻¹) :
      ∃ P : ProofDag _ (f2xF2ExtRelators W), P.evalProof = f l.prod ∧ b ∈ P.pool := by
    induction l with
    | nil =>
      have run : Steps (f2xF2ExtRelators W) Inv.inv (· * ·) (fun g x => g*x*g⁻¹)
          1 [] (insert b ∅) := Steps.start.base hb
      have rr := run.flip (Set.mem_insert b ∅)
      have h : b ∈ insert b⁻¹ (insert b (∅ : Set _)) := by simp
      refine ⟨⟨_,_,_,_,rr.plus h (Set.mem_insert _ _),Set.mem_insert _ _⟩,?_,?_⟩
      · change b * b⁻¹ = f [].prod
        simp
      · exact Set.mem_insert_of_mem _ h
    | cons y l ih =>
      obtain ⟨P,hP,h⟩ := ih fun x hx => hl x (by simp [hx])
      obtain ⟨g,rfl⟩ := hl y (by simp)
      have rr := P.run.shift (f g) h
      have ho := Set.mem_insert_of_mem (f g * b * (f g)⁻¹) P.out
      refine ⟨⟨_,_,_,_,rr.plus (Set.mem_insert _ _) ho,Set.mem_insert _ _⟩,?_,?_⟩
      · change f g * b * (f g)⁻¹ * P.evalProof = _
        simp [hP,b]
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)
  obtain ⟨P,hP,_⟩ := aux (List.ofFn fun i => (c i).loop) (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨(c i).atWord,by simp [Cell.loop,(hc i).1,(hc i).2.1,(hc i).2.2]⟩)
  exact ⟨P,hP⟩

theorem positive_fill_chain_reachable {n : ℕ} (c : Fin n → Cell)
    (hc : ∀ i, (c i).i = false ∧ (c i).j = false ∧ (c i).positive) :
    ∃ P : ChainSlp Base, P.evalProof = coefficient (fill c) := by
  let b := coefficient (square false false)
  have hb : ∀ g, b g ≠ 0 → g = 1 := by
    rintro ⟨x,y⟩ h
    simp [b,coefficient,f2xF2_treeCutDeltaCochain] at h
    exact Prod.ext h.1 h.2
  have aux (t : Finset (Fin n)) :
      ∃ P : ChainSlp Base, P.evalProof = ∑ i ∈ t, translate (dest (c i).atWord) b ∧
        b ∈ P.pool := by
    induction t using Finset.induction_on with
    | empty =>
      have run : Steps (fun f : Base → ℤ => ∀ g, f g ≠ 0 → g = 1) Neg.neg (· + ·)
          translate 1 [] (insert b ∅) := Steps.start.base hb
      have rr := run.base (x := 0) (by simp)
      exact ⟨⟨_,_,_,_,rr,Set.mem_insert _ _⟩,(Finset.sum_empty).symm,
        Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    | @insert i t hi ih =>
      obtain ⟨P,hP,h⟩ := ih
      let d := dest (c i).atWord
      have rr := P.run.shift d h
      have ho := Set.mem_insert_of_mem (translate d b) P.out
      refine ⟨⟨_,_,_,_,rr.plus (Set.mem_insert _ _) ho,Set.mem_insert _ _⟩,?_,
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)⟩
      change translate d b + P.evalProof = _
      rw [Finset.sum_insert hi,hP]
  obtain ⟨P,hP,_⟩ := aux Finset.univ
  refine ⟨P,?_⟩
  rw [hP]
  funext g
  rw [Finset.sum_apply,coefficient,fill_fee,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp [translate,b,coefficient,cell_fee,(hc i).1,(hc i).2.1,(hc i).2.2]

theorem sharp_separation {s n : ℕ} (W : Definitions F2xF2Gen s) (hn : 2 ≤ n) :
    let x := f2xF2TargetWord n (2*n-3)
    vanKampenArea x = n ∧ homArea x = n ∧
    x.toWord.length ≤ n*(2*(2*n-3)*(3*Nat.clog 2 n+5)+4) ∧
    (∃ w : WordDag F2xF2Gen, w.eval = x ∧ w.proofSize ≤ n*(22*Nat.clog 2 n+55)+1) ∧
    (∃ P : ProofDag _ (f2xF2ExtRelators W), P.evalProof = FreeGroup.map Sum.inl x) ∧
    ∀ P : ProofDag _ (f2xF2ExtRelators W), P.evalProof = FreeGroup.map Sum.inl x →
      n+1 ≤ P.proofSize := by
  obtain ⟨ha,hb⟩ := f2xF2TargetWord_area_eq n (2*n-3)
  exact ⟨ha,hb,target_length n _,f2xF2_target_compressed n hn,
    positive_fill_reachable W (targetCells n (2*n-3)) (fun _ => ⟨rfl,rfl,rfl⟩),
    f2xF2_proofDag_l1Brooks_lb_2n_sub_3 W hn⟩

theorem caterpillar_reachable {s : ℕ} (W : Definitions F2xF2Gen s) (n : ℕ) :
    ∃ P : ProofDag _ (f2xF2ExtRelators W),
      P.evalProof = FreeGroup.map Sum.inl (caterpillar n) :=
  positive_fill_reachable W (catCells n) (fun _ => ⟨rfl,rfl,rfl⟩)

/-- Finite inequalities in the two input lengths themselves. The second
one applies to every encoding no larger than the constructed program. -/
theorem separation_in_input_lengths {s n : ℕ} (W : Definitions F2xF2Gen s) (hn : 2 ≤ n)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n (2*n-3))) :
    let x := f2xF2TargetWord n (2*n-3)
    let l := x.toWord.length
    l ≤ P.proofSize^2 * (12*Nat.clog 2 l+24) ∧
    ∃ w : WordDag F2xF2Gen, w.eval = x ∧
      ∀ L ≤ w.proofSize, L ≤ P.proofSize * (22*Nat.clog 2 L+56) := by
  let l := (f2xF2TargetWord n (2*n-3)).toWord.length
  have hp := f2xF2_proofDag_l1Brooks_lb_2n_sub_3 W hn P hP
  have hnq : n ≤ P.proofSize := by omega
  constructor
  · change l ≤ _
    by_cases h : n ≤ l
    · have hlog := Nat.clog_mono_right 2 h
      calc
        _ ≤ n*(2*(2*n-3)*(3*Nat.clog 2 n+5)+4) := target_length _ _
        _ ≤ n*(2*(2*n)*(3*Nat.clog 2 l+5)+4) := by gcongr; omega
        _ ≤ n^2*(12*Nat.clog 2 l+24) := by nlinarith
        _ ≤ _ := by gcongr
    · exact (show l ≤ P.proofSize^2 by nlinarith).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨w,hw,hs⟩ := f2xF2_target_compressed n hn
  refine ⟨w,hw,?_⟩
  intro L hL
  by_cases h : n ≤ L
  · have hlog := Nat.clog_mono_right 2 h
    calc
      _ ≤ n * (22 * Nat.clog 2 n + 55) + 1 := hL.trans hs
      _ ≤ n * (22 * Nat.clog 2 n + 56) := by nlinarith
      _ ≤ _ := by gcongr
  exact (show L ≤ P.proofSize by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

end RhoFloor.Track62
