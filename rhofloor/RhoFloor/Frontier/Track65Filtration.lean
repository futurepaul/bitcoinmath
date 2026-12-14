module
public import RhoFloor.Frontier.Track65Parity
public import RhoFloor.Frontier.Track51.AllSExterior

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module Submodule Equiv Equiv.Perm Frontier.Track38 Frontier.Track51
noncomputable section
variable {n m t u : ℕ}

abbrev Space (n : ℕ) := Submodule Bit (BFun n)
def hull {ι : Type} (X : ι → BFun n) : Space n :=
  span Bit (insert 1 (Set.range X))

lemma hull_le {ι : Type} (X : ι → BFun n) {A : Space n} :
    hull X ≤ A ↔ 1 ∈ A ∧ ∀ i, X i ∈ A := by
  simp [hull, span_le, Set.insert_subset_iff, Set.range_subset_iff]

def coords (E : Perm (Input n)) := hull (fun i x => E x i)

lemma coords_rank (E : Perm (Input n)) : finrank Bit (coords E) = n+1 := by
  let X : Option (Fin n) → BFun n := fun i => i.elim 1 (fun j x => E x j)
  have hi : LinearIndependent Bit X := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h (x : Input n) : c none + ∑ j, c (some j) * x j = 0 := by
      have := congrFun hc (E.symm x)
      simpa [Fintype.sum_option, X, Finset.sum_apply] using this
    have h0 : c none = 0 := by simpa using h 0
    cases i with
    | none => exact h0
    | some i => simpa [h0,Pi.single_apply] using h (Pi.single i 1)
  have eq : coords E = span Bit (Set.range X) := by
    unfold coords hull
    congr 1
    ext f
    simp [X,Option.exists,eq_comm]
  rw [eq,finrank_span_eq_card hi,Fintype.card_option,Fintype.card_fin]

lemma coords_spec {E : Perm (Input n)} {f : BFun n} (hf : f ∈ coords E) :
    ∃ (L : Dual Bit (Input n)) (c : Bit), ∀ x, f x = L (E x) + c := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with rfl | ⟨i,rfl⟩
    · exact ⟨0,1,by simp⟩
    · exact ⟨LinearMap.proj i,0,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨L,c,h⟩ := h
    obtain ⟨M,d,k⟩ := k
    exact ⟨L+M,c+d,by intro; simp [h,k]; abel⟩
  | smul r _ _ h =>
    obtain ⟨L,c,h⟩ := h
    exact ⟨r • L,r*c,by simp [h,mul_add]⟩

lemma coords_mem {E : Perm (Input n)} (L : Dual Bit (Input n)) (c : Bit) :
    (fun x => L (E x) + c) ∈ coords E := by
  have hh := (hull_le (fun i x => E x i)).mp (le_refl (coords E))
  let a := (dotProductEquiv Bit (Fin n)).symm L
  have hs := (coords E).sum_mem (t := Finset.univ) (fun i _ =>
    (coords E).smul_mem (a i) (hh.2 i))
  convert (coords E).add_mem hs ((coords E).smul_mem c hh.1) using 1
  funext x
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  exact congrArg (· + c) (DFunLike.congr_fun ((dotProductEquiv Bit (Fin n)).apply_symm_apply L) (E x)).symm

/-- The middle index is the span of every live wire along the segment. -/
inductive Trace : Space n → Space n → Space n → ℕ → Prop
  | free (A) : Trace A A A 0
  | product (R : Space n) (z f g : BFun n) (h1 : 1 ∈ R) (hf : f ∈ R) (hg : g ∈ R) :
    Trace (R ⊔ span Bit {z}) (R ⊔ span Bit {z+f*g})
      ((R ⊔ span Bit {z}) ⊔ span Bit {f*g}) 1
  | join {A B C U V : Space n} {t u} : Trace A B U t → Trace B C V u →
      Trace A C (U ⊔ V) (t+u)

variable {A B C U V : Space n}

lemma swap_span (R : Space n) (z p : BFun n) :
    (R ⊔ span Bit {z+p}) ⊔ span Bit {p} = (R ⊔ span Bit {z}) ⊔ span Bit {p} := by
  have h (x : BFun n) : (R ⊔ span Bit {x+p}) ⊔ span Bit {p} ≤
      (R ⊔ span Bit {x}) ⊔ span Bit {p} := by
    apply sup_le _ le_sup_right
    apply sup_le (le_sup_left.trans le_sup_left)
    exact (span_singleton_le_iff_mem ..).mpr (add_mem_sup
      (mem_sup_right (subset_span (Set.mem_singleton x))) (subset_span (Set.mem_singleton p)))
  exact le_antisymm (h z) (by simpa [add_assoc, double] using h (z+p))

lemma Trace.rev (h : Trace A B U t) : Trace B A U t := by
  induction h with
  | free => exact .free _
  | product R z f g h1 hf hg =>
    simpa only [swap_span, add_assoc, double, add_zero] using
      Trace.product R (z+f*g) f g h1 hf hg
  | join _ _ h k => rw [sup_comm,Nat.add_comm]; exact k.join h

lemma Trace.left (h : Trace A B U t) : A ≤ U := by
  induction h with
  | free => exact le_rfl
  | product => exact le_sup_left
  | join _ _ h _ => exact h.trans le_sup_left

lemma Trace.rank (h : Trace A B U t) : finrank Bit U ≤ finrank Bit A + t := by
  induction h with
  | free => exact le_rfl
  | product R z f g =>
    by_cases he : f*g ∈ R ⊔ span Bit {z}
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr he)]; omega
    · exact (finrank_sup_span_singleton he).le
  | @join A B C U V t u h k ih ik =>
    have := finrank_mono (le_inf h.rev.left k.left)
    have := U.finrank_sup_add_finrank_inf_eq V
    omega

theorem cleanToffoli_cutHull_finrank_le (h : Trace A B U t) (k : Trace B C V u)
    (ha : finrank Bit A ≤ n+1) (hc : finrank Bit C ≤ n+1) (L : ℕ)
    (hw : n+1+L ≤ finrank Bit (U ⊔ V : Space n)) :
    finrank Bit B ≤ n+1+(t+u-L) := by
  have := finrank_mono (le_inf h.rev.left k.left)
  have := U.finrank_sup_add_finrank_inf_eq V
  have := h.rank
  have := k.rev.rank
  omega

def signals (P : MCProgram n m) (i : Fin (n+m)) : BFun n :=
  fun x => boolToZ2 (P.evalWires (asBool x) i)

lemma affine_signal (P : MCProgram n m) {f : BFun n} (h : f ∈ hull (signals P)) :
    ∃ a : MCAffine (n+m), ∀ x, boolToZ2 (a.eval (P.evalWires (asBool x))) = f x := by
  induction h using Submodule.span_induction with
  | mem f h =>
    rcases h with rfl | ⟨i,rfl⟩
    · exact ⟨mcAffConst true, by simp [mcAffine_eval_z2,mcAffConst]⟩
    · exact ⟨mcAffVar i, by
        intro x
        rw [mcAffine_eval_z2, Finset.sum_eq_single i]
        · simp [mcAffVar,signals]
        · intro j _ h; simp [mcAffVar,show (j == i) = false by simp [h]]
        · simp⟩
  | zero => exact ⟨mcAffConst false, by simp [mcAffine_eval_z2,mcAffConst]⟩
  | add f g _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    refine ⟨mcAffAdd a b, fun x => ?_⟩
    simp only [Pi.add_apply,← ha,← hb,mcAffine_eval_z2,mcAffAdd,boolToZ2_xor,add_mul,
      Finset.sum_add_distrib]
    abel
  | smul r f _ ih =>
    rcases bit01 r with rfl | rfl
    · exact ⟨mcAffConst false, by simp [mcAffine_eval_z2,mcAffConst]⟩
    · simpa using ih

lemma Trace.scan (h : Trace A B U t) (P : MCProgram n m) {S : Space n}
    (ha : A ≤ S) (hp : S ≤ hull (signals P)) :
    ∃ (k : ℕ) (Q : MCProgram n k), S ⊔ U ≤ hull (signals Q) ∧
      k + finrank Bit S = m + finrank Bit (S ⊔ U : Space n) := by
  induction h generalizing m S with
  | free => rw [sup_eq_left.mpr ha]; exact ⟨m,P,hp,rfl⟩
  | product R z f g _ hf hg =>
    rw [← sup_assoc,sup_eq_left.mpr ha]
    by_cases he : f*g ∈ S
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr he)]; exact ⟨m,P,hp,rfl⟩
    obtain ⟨a,fa⟩ := affine_signal P (hp (ha (mem_sup_left hf)))
    obtain ⟨b,gb⟩ := affine_signal P (hp (ha (mem_sup_left hg)))
    let Q := P.snoc ⟨a,b⟩
    have hq := (hull_le (signals Q)).mp (le_refl _)
    refine ⟨m+1,Q,sup_le (hp.trans ((hull_le _).mpr ⟨hq.1,fun i => ?_⟩))
      ((span_singleton_le_iff_mem ..).mpr ?_),by rw [finrank_sup_span_singleton he]; omega⟩
    · rw [show signals P i = signals Q i.castSucc by funext x; simp [signals,Q,MCProgram.evalWires]]
      exact hq.2 _
    · have e : signals Q (Fin.last (n+m)) = f*g := by
        funext x
        simp [signals,Q,MCProgram.evalWires,boolToZ2_and,fa,gb]
      rw [← e]; exact hq.2 _
  | @join A B C U V t u h k ih ik =>
    obtain ⟨i,Q,hq,eq⟩ := ih P ha hp
    obtain ⟨j,R,hr,er⟩ := ik Q (h.rev.left.trans le_sup_right) hq
    rw [← sup_assoc]
    exact ⟨j,R,hr,by omega⟩

def onBits (F : Input n → Input n) (x : Fin n → Bool) := asBool (F (bits x))

theorem cleanToffoli_span_finrank_ge_mc {F : Perm (Input n)}
    (h : Trace (coords 1) (coords F) U t) (L : ℕ)
    (hMC : ∀ C : MCCircuit n n, C.computes (onBits F) → L ≤ C.mcSize) :
    n+1+L ≤ finrank Bit U := by
  have he : coords (1 : Perm (Input n)) ≤ hull (signals .nil) := by
    have e : signals (MCProgram.nil (n := n)) = fun i x => x i := by
      funext i x; simp [signals, MCProgram.evalWires, asBool]
    rw [e]; exact le_rfl
  obtain ⟨k,Q,hq,eq⟩ := h.scan .nil (le_refl _) he
  rw [sup_eq_right.mpr h.left,coords_rank] at eq
  have hout := (hull_le _).mp (h.rev.left.trans (le_sup_right.trans hq))
  choose o ho using fun j => affine_signal Q (hout.2 j)
  have hk : L ≤ k := hMC ⟨k,Q,o⟩ (by
    intro x
    funext j
    apply boolToZ2_injective
    simpa [MCCircuit.eval,onBits,asBool] using ho j (bits x))
  omega
end
end RhoFloor.Track65
