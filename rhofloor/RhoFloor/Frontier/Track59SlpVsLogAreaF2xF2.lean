module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track59
open FreeGroup List Finset
noncomputable section

variable {X : Type} [DecidableEq X]

/-- The cancelled part of the left factor, in its original orientation. -/
theorem red_split (x y : FreeGroup X) :
    ∃ a t b, x.toWord = a ++ t ∧ y.toWord = invRev t ++ b ∧ (x*y).toWord = a ++ b := by
  rw [toWord_mul]
  generalize hx : x.toWord = u
  have hu : reduce u = u := hx ▸ reduce_toWord x
  clear hx
  induction u with
  | nil => exact ⟨[], [], y.toWord, rfl, rfl, reduce_toWord y⟩
  | cons c u ih =>
    have hr : reduce u = u :=
      (IsReduced.of_reduce_eq hu |>.infix (show u <:+: c :: u from ⟨[c], [], by simp⟩)).reduce_eq
    obtain ⟨a,t,b,ha,hb,he⟩ := ih hr
    subst u
    rw [cons_append, reduce.cons, he]
    cases a with
    | cons d a =>
      have h := (isReduced_cons_cons.mp (IsReduced.of_reduce_eq hu)).1
      simp only [cons_append, ite_eq_right (show ¬ (c.1 = d.1 ∧ c.2 = !d.2) by
        rintro ⟨e,f⟩; simp [h e] at f)]
      exact ⟨c::d::a,t,b,rfl,hb,rfl⟩
    | nil =>
      cases b with
      | nil => exact ⟨[c],t,[],rfl,hb,rfl⟩
      | cons d b =>
        simp only [nil_append]
        split
        · next h =>
          refine ⟨[],c::t,b,rfl,?_,rfl⟩
          have e : invRev [c] = [d] := by
            rcases c with ⟨c,v⟩; rcases d with ⟨d,w⟩
            simp at h
            simp [invRev,h.1,h.2]
          rw [invRev_cons,e,append_assoc]; exact hb
        · exact ⟨[c],t,d::b,rfl,hb,rfl⟩

abbrev F₂ := FreeGroup Bool
abbrev Letters := List (Bool × Bool)
abbrev a : Bool × Bool := (false, true)
abbrev b : Bool × Bool := (true, true)

def occ (z : Letters) : Letters → ℤ
  | [] => 0
  | c :: u => (if z <+: c :: u then 1 else 0) + occ z u

def Positive (u : Letters) := ∀ c ∈ u, c.2 = true
def Separated (z u : Letters) := ∀ v, occ z (u ++ v) = occ z v
def BifixFree (z : Letters) := Separated z z.tail

private theorem occ_mono (z u v : Letters) : occ z u + occ z v ≤ occ z (u ++ v) := by
  induction u with
  | nil => simp [occ]
  | cons c u ih =>
    rw [occ, cons_append, occ]
    have h : z <+: c :: u → z <+: c :: (u ++ v) :=
      fun e => e.trans (prefix_append (c::u) v)
    split_ifs <;> first | omega | grind

private theorem occ_nn (z u : Letters) : 0 ≤ occ z u := by
  induction u with
  | nil => exact le_rfl
  | cons c u ih => rw [occ]; split <;> omega

private def front (u : Letters) := (u.head?.map Prod.snd).getD false
private def back (u : Letters) := (u.getLast?.map Prod.snd).getD false

private theorem occ_cross {z : Letters} (hp : Positive z) (hs : BifixFree z)
    (u v : Letters) :
    occ z (u ++ v) ≤ occ z u + occ z v + (if back u && front v then 1 else 0) := by
  induction u with
  | nil => simp [occ, back]
  | cons c u ih =>
    rw [cons_append, occ, occ]
    by_cases h : z <+: c :: (u ++ v) ∧ ¬ z <+: c :: u
    · obtain ⟨r,hr⟩ := h.1
      obtain ⟨q, e, f⟩ := (append_eq_append_iff.mp
        (show z ++ r = (c::u) ++ v from hr)).resolve_left (by
          rintro ⟨s,es,_⟩; exact h.2 ⟨s,es.symm⟩)
      have hq : q ≠ [] := by rintro rfl; exact h.2 (by simp [e])
      have hb : back (c::u) = true := by
        have hpos := hp _ (show (c::u).getLast (by simp) ∈ z by
          rw [e]; exact mem_append_left _ (getLast_mem _))
        simpa [back, getLast?_eq_some_getLast] using hpos
      have hf : front v = true := by
        cases q with
        | nil => contradiction
        | cons d q =>
          have hd := hp d (by simp [e])
          simp [front, f, hd]
      have ht : u ++ v = z.tail ++ r := by simp [e,f]
      have hv : occ z r ≤ occ z v := by
        rw [f]; exact (le_add_of_nonneg_left (occ_nn z q)).trans (occ_mono z q r)
      rw [ite_eq_left h.1, ite_eq_right h.2,hb,hf,ht,hs r]
      simp only [Bool.and_self, ↓reduceIte]
      linarith [occ_nn z u]
    have e : (z <+: c :: (u ++ v)) ↔ z <+: c :: u :=
      ⟨fun f => by_contra fun g => h ⟨f,g⟩, fun f => f.trans (prefix_append (c::u) v)⟩
    rw [if_congr e rfl rfl]
    have hb : back u = true → back (c::u) = true := by
      cases u <;> simp [back]
    cases he : back u <;> cases hf : front v <;>
      simp [he,hf,show back u = true → back (c::u) = true from hb] at ih ⊢ <;> grind

def brooksCount (z : Letters) (x : F₂) : ℤ := occ z x.toWord - occ z (invRev x.toWord)

private theorem sign_exclusion (u : Letters) : (back (invRev u) && front u) = false := by
  cases u with
  | nil => rfl
  | cons c u => simp [front, back, invRev_cons, show invRev [c] = [(c.1,!c.2)] by rfl]

theorem brooksCount_defect_le_one {z : Letters} (hp : Positive z) (hs : BifixFree z)
    (x y : F₂) : |brooksCount z (x*y) - brooksCount z x - brooksCount z y| ≤ 1 := by
  obtain ⟨u,t,v,hx,hy,h⟩ := red_split x y
  unfold brooksCount
  rw [hx, hy, h, invRev_append, invRev_append, invRev_append, invRev_invRev, abs_le]
  have h₁ := occ_cross hp hs u v
  have h₂ := occ_cross hp hs (invRev v) (invRev u)
  have h₃ := occ_cross hp hs u t
  have h₄ := occ_cross hp hs (invRev t) (invRev u)
  have h₅ := occ_cross hp hs (invRev t) v
  have h₆ := occ_cross hp hs (invRev v) t
  have e₁ := sign_exclusion (invRev u)
  rw [invRev_invRev] at e₁
  have e₂ := sign_exclusion t
  have e₃ := sign_exclusion v
  have m₁ := occ_mono z u v
  have m₂ := occ_mono z (invRev v) (invRev u)
  have m₃ := occ_mono z u t
  have m₄ := occ_mono z (invRev t) (invRev u)
  have m₅ := occ_mono z (invRev t) v
  have m₆ := occ_mono z (invRev v) t
  simp only [Bool.and_eq_true] at *
  grind
def code (j : ℕ) : ℕ → Letters
  | 0 => [a,a,a]
  | L+1 => if j % 2 = 0 then a :: b :: code (j/2) L else a :: a :: b :: code (j/2) L

def bifixWord (j L : ℕ) := b :: b :: code j L

theorem bifixWord_spec (j L : ℕ) :
    Positive (bifixWord j L) ∧ (bifixWord j L).length ≤ 3*L+5 := by
  suffices Positive (code j L) ∧ (code j L).length ≤ 3*L+3 by
    simp [bifixWord, Positive, b] at this ⊢
    exact ⟨this.1,by omega⟩
  induction L generalizing j with
  | zero => simp [Positive, code, a]
  | succ L ih =>
    have h := ih (j/2)
    rw [code]; split <;> simp [Positive,a,b] at h ⊢ <;> exact ⟨h.1,by omega⟩

private theorem sep_a {z u : Letters} (h : Separated (b::b::z) u) :
    Separated (b::b::z) (a::u) := by
  intro v
  simp [occ, h v, a, b]

private theorem sep_b {z u : Letters} (h : Separated (b::b::z) (a::u)) :
    Separated (b::b::z) (b::a::u) := by
  intro v
  rw [cons_append,occ, h v]
  simp [a,b]

private theorem clean_code (z : Letters) (j L : ℕ) : Separated (b::b::z) (b::code j L) := by
  induction L generalizing j with
  | zero => exact sep_b (sep_a (sep_a (sep_a (fun _ => rfl))))
  | succ L ih =>
    rw [code]
    split
    · exact sep_b (sep_a (ih _))
    · exact sep_b (sep_a (sep_a (ih _)))

theorem bifixWord_no_self_overlap (j L : ℕ) : BifixFree (bifixWord j L) :=
  clean_code _ _ _

private theorem code_prefix (i j L : ℕ) (hi : i < 2^L) (hj : j < 2^L) (v : Letters) :
    code i L <+: code j L ++ v ↔ i = j := by
  induction L generalizing i j with
  | zero =>
    have e : i = j := by simp at hi hj; omega
    subst i; simp
  | succ L ih =>
    rw [pow_succ] at hi hj
    have e := ih (i/2) (j/2) (by omega) (by omega)
    simp only [code]
    split_ifs <;> simp [a,b,e] <;> omega

private theorem pos_red {w : Letters} (h : Positive w) : reduce w = w := by
  apply IsReduced.reduce_eq
  induction w with
  | nil => exact IsReduced.nil
  | cons c w ih =>
    have t := ih (fun d hd => h d (mem_cons_of_mem c hd))
    cases w with
    | nil => exact IsReduced.singleton
    | cons d w =>
      exact isReduced_cons_cons.mpr ⟨fun _ => (h c (by simp)).trans (h d (by simp)).symm,t⟩

private theorem occ_neg (z : Letters) {w : Letters} (h : Positive w) :
    occ (b::z) (invRev w) = 0 := by
  suffices ∀ u : Letters, (∀ c ∈ u, c.2 = false) → occ (b::z) u = 0 by
    apply this
    simp only [invRev, List.mem_map, mem_reverse]
    rintro c ⟨d,hd,rfl⟩
    simp [h d hd]
  intro u hu
  induction u with
  | nil => rfl
  | cons c u ih =>
    have e : b ≠ c := by rintro rfl; exact Bool.noConfusion (hu b (by simp))
    rw [occ,ih (fun d hd => hu d (by simp [hd]))]
    simp [e]

def spike (j L M : ℕ) : F₂ := (FreeGroup.mk (bifixWord j L))^M

theorem brooksCount_orthogonal {i j L : ℕ} (hi : i < 2^L) (hj : j < 2^L) (M : ℕ) :
    brooksCount (bifixWord i L) (spike j L M) = if i = j then M else 0 := by
  have claim (m : ℕ) : Positive (spike j L m).toWord ∧
      occ (bifixWord i L) (spike j L m).toWord = if i = j then m else 0 := by
    induction m with
    | zero => simp [spike,Positive,occ]
    | succ m ih =>
      have h : Positive (bifixWord j L ++ (spike j L m).toWord) := by
        intro c hc
        exact (mem_append.mp hc).elim ((bifixWord_spec j L).1 c) (ih.1 c)
      have e : (spike j L (m+1)).toWord = bifixWord j L ++ (spike j L m).toWord := by
        unfold spike
        rw [pow_succ',toWord_mul,toWord_mk,pos_red (bifixWord_spec j L).1]
        exact pos_red h
      rw [e]
      refine ⟨h,?_⟩
      unfold bifixWord at *
      rw [cons_append,occ,clean_code _ _ _ _,ih.2]
      simp only [cons_append,prefix_cons_inj,code_prefix i j L hi hj]
      split <;> simp [add_comm]
  unfold brooksCount bifixWord
  rw [occ_neg _ (claim M).1,sub_zero]
  exact (claim M).2

/-- A reverse chronological list of shifts, with independent binary choices. -/
def orderedProd {G : Type} [Group G] : (u : List G) → (Fin u.length → Bool) → G
  | [], _ => 1
  | g::u, v => (if v 0 then g else 1) * orderedProd u (Fin.tail v)

section Programs
variable {A D G : Type} [Group G]

/-- Stores *all* available values. Operand membership permits unrestricted sharing. -/
inductive Steps (seed : A → Prop) (neg : A → A) (add : A → A → A) (act : D → A → A) :
    ℕ → List D → Set A → Prop
  | start : Steps seed neg add act 0 [] ∅
  | base {q u S x} : Steps seed neg add act q u S → seed x →
      Steps seed neg add act (q+1) u (insert x S)
  | flip {q u S x} : Steps seed neg add act q u S → x ∈ S →
      Steps seed neg add act (q+1) u (insert (neg x) S)
  | plus {q u S x y} : Steps seed neg add act q u S → x ∈ S → y ∈ S →
      Steps seed neg add act (q+1) u (insert (add x y) S)
  | shift {q u S x} (d : D) : Steps seed neg add act q u S → x ∈ S →
      Steps seed neg add act (q+1) (d::u) (insert (act d x) S)

structure Dag (seed : A → Prop) (neg : A → A) (add : A → A → A) (act : D → A → A) where
  proofSize : ℕ
  shifts : List D
  pool : Set A
  evalProof : A
  run : Steps seed neg add act proofSize shifts pool
  out : evalProof ∈ pool

variable {seed : A → Prop} {neg : A → A} {add : A → A → A} {act : D → A → A}

theorem Dag.shift_lt (P : Dag seed neg add act) : P.shifts.length < P.proofSize := by
  rcases P with ⟨q,u,S,x,h,hx⟩
  change u.length < q
  suffices u.length ≤ q ∧ (S.Nonempty → u.length < q) from this.2 ⟨x,hx⟩
  clear hx
  induction h with
  | start => simp
  | shift d _ hx ih =>
    have := ih.2 ⟨_,hx⟩
    simp only [length_cons]; omega
  | _ => omega

def covered (u : List G) (g : G) := ∃ v, orderedProd u v = g

private theorem cover_lift (u : List G) (g x : G) (h : covered u x) :
    covered (g::u) x ∧ covered (g::u) (g*x) := by
  obtain ⟨v,rfl⟩ := h
  constructor
  · exact ⟨Fin.cons false v,by simp [orderedProd]⟩
  · exact ⟨Fin.cons true v,by simp [orderedProd]⟩

theorem supportProduct (P : Dag seed neg add act) (π : D → G)
    (ok : A → Prop) (hit : A → G → Prop)
    (h₀ : ∀ x, seed x → ok x ∧ ∀ g, hit x g → g = 1)
    (h₁ : ∀ x, ok x → ok (neg x) ∧ ∀ g, hit (neg x) g → hit x g)
    (h₂ : ∀ x y, ok x → ok y → ok (add x y) ∧ ∀ g, hit (add x y) g → hit x g ∨ hit y g)
    (h₃ : ∀ d x, ok x → ok (act d x) ∧ ∀ g, hit (act d x) g → hit x ((π d)⁻¹*g)) :
    ok P.evalProof ∧ ∀ g, hit P.evalProof g → covered (P.shifts.map π) g := by
  rcases P with ⟨q,u,S,x,h,hx⟩
  suffices ∀ y ∈ S, ok y ∧ ∀ g, hit y g → covered (u.map π) g from this x hx
  clear hx
  induction h with
  | start => simp
  | base _ hx ih =>
    rintro y (rfl|hy)
    · refine ⟨(h₀ _ hx).1,fun g hg => ⟨fun _ => false,?_⟩⟩
      rw [(h₀ _ hx).2 g hg]
      generalize List.map π _ = l
      induction l with
      | nil => rfl
      | cons c l ih => rw [orderedProd,ite_eq_right (by decide),one_mul]; exact ih
    · exact ih _ hy
  | flip _ hx ih =>
    rintro y (rfl|hy)
    · obtain ⟨o,m⟩ := ih _ hx
      exact ⟨(h₁ _ o).1,fun g hg => m g ((h₁ _ o).2 g hg)⟩
    · exact ih _ hy
  | plus _ hx hy ih =>
    rintro y (rfl|hz)
    · obtain ⟨o,m⟩ := ih _ hx
      obtain ⟨p,n⟩ := ih _ hy
      exact ⟨(h₂ _ _ o p).1,fun g hg => ((h₂ _ _ o p).2 g hg).elim (m g) (n g)⟩
    · exact ih _ hz
  | shift d _ hx ih =>
    rintro y (rfl|hy)
    · obtain ⟨o,m⟩ := ih _ hx
      refine ⟨(h₃ d _ o).1,fun g hg => ?_⟩
      simpa using (cover_lift _ (π d) _ (m _ ((h₃ d _ o).2 g hg))).2
    · exact ⟨(ih _ hy).1,fun g hg => (cover_lift _ _ _ ((ih _ hy).2 g hg)).1⟩

/-- The coefficient of the chosen cell, as a function of its translate.
Other cell types project to zero. -/
def translate (d : G) (f : G → ℤ) (g : G) := f (d⁻¹*g)
abbrev ChainSlp (G : Type) [Group G] :=
  Dag (fun f : G → ℤ => ∀ g, f g ≠ 0 → g = 1) Neg.neg (· + ·) (translate (G := G))

theorem f2xF2_supportProduct_subset (P : ChainSlp G) (g : G) (hg : P.evalProof g ≠ 0) :
    covered P.shifts g := by
  have h := supportProduct P id (fun _ => True) (fun x y => x y ≠ 0)
    (fun _ hx => ⟨trivial,hx⟩) (by simp) (by
      intro x y _ _
      refine ⟨trivial,fun g h => ?_⟩
      by_contra! e; simp [e] at h) (fun _ _ _ => ⟨trivial,fun _ h => h⟩)
  simpa using h.2 g hg

end Programs

open Matrix in
theorem gershgorin_rowDiagDom_rank_full_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (M e : ℕ) (h : n*e < M)
    (ha : ∀ i j, |A i j - (if i = j then (M:ℚ) else 0)| ≤ e) : A.rank = n := by
  have inj : Function.Injective A.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun k => |x k|) ⟨j,mem_univ _⟩
    have hp : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
    have eq : ∑ k, A i k * x k = 0 := congrFun hx i
    have he : |∑ k, (A i k - (if i = k then (M:ℚ) else 0))*x k| ≤ ∑ _k : Fin n, (e:ℚ)*|x i| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun k hk => by
        rw [abs_mul]; exact mul_le_mul (ha i k) (hi k hk) (abs_nonneg _) (by positivity)
    simp [sub_mul,Finset.sum_sub_distrib,eq,ite_mul,abs_mul] at he
    have hl : (n:ℚ)*e < M := by exact_mod_cast h
    nlinarith [mul_lt_mul_of_pos_right hl hp]
  rw [rank, LinearMap.finrank_range_of_inj inj]
  simp

private theorem count_product {z : Letters} (hp : Positive z) (hs : BifixFree z)
    (u : List F₂) (v : Fin u.length → Bool) :
    |brooksCount z (orderedProd u v) -
      ∑ i, brooksCount z (u.get i) * (if v i then (1:ℤ) else 0)| ≤ (u.length-1:ℕ) := by
  induction u with
  | nil => simp [orderedProd,brooksCount,occ,invRev]
  | cons g u ih =>
    cases u with
    | nil => cases h : v 0 <;> simp [orderedProd, h,brooksCount,occ,invRev]
    | cons d u =>
      have t := ih (Fin.tail v)
      rw [orderedProd]
      simp only [length_cons] at v t ⊢
      rw [Fin.sum_univ_succ]
      have h := brooksCount_defect_le_one hp hs g (orderedProd (d::u) (Fin.tail v))
      have eg (i : Fin (u.length + 1)) : (g::d::u).get i.succ = (d::u).get i := rfl
      simp only [Nat.add_sub_cancel,Fin.tail,abs_le,eg,List.get_cons_zero] at t h ⊢
      split <;> simp_all only [mul_one,mul_zero,one_mul] <;> push_cast at * <;> constructor <;> linarith!

theorem brooks_support_lower_bound {n : ℕ} (hn : 2 ≤ n) (u : List F₂)
    (h : ∀ j : Fin n, covered u (spike j (Nat.clog 2 n) ((n-1)^2))) : n ≤ u.length := by
  choose v hv using h
  let z := fun i : Fin n => bifixWord i (Nat.clog 2 n)
  let U : Matrix (Fin n) (Fin u.length) ℚ :=
    Matrix.of fun i r => brooksCount (z i) (u.get r)
  let V : Matrix (Fin u.length) (Fin n) ℚ :=
    Matrix.of fun r j => if v j r then 1 else 0
  by_contra! he
  have hm : n*(u.length-1) < (n-1)^2 := by
    have := Nat.mul_le_mul_left n (show u.length-1 ≤ n-2 by omega)
    have e : n = n-2+2 := by omega
    have f : n-1 = n-2+1 := by omega
    nlinarith
  have eq := gershgorin_rowDiagDom_rank_full_rat (U*V) _ _ hm (by
    intro i j
    obtain ⟨hp,_⟩ := bifixWord_spec i (Nat.clog 2 n)
    have hc := count_product hp (bifixWord_no_self_overlap _ _) u (v j)
    have hi (k : Fin n) := k.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
    rw [hv,brooksCount_orthogonal (hi i) (hi j),abs_sub_comm] at hc
    simp only [Matrix.mul_apply,U,V,Matrix.of_apply,z,← Fin.ext_iff] at *
    exact_mod_cast hc)
  have := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  simp [eq] at this
  omega


section Trace
open Matrix

/-- Scalar Cauchy inequality, summed over the nonzero real eigenvalues. -/
theorem trace_rank_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.IsHermitian) (t : ℝ) :
    2*t*A.trace - (A*A).trace ≤ A.rank*t^2 := by
  have sq : (A*A).trace = ∑ i, ha.eigenvalues i ^ 2 := by
    conv_lhs =>
      rw [ha.spectral_theorem,← _root_.map_mul,Unitary.conjStarAlgAut_apply,trace_mul_cycle]
    simp [diagonal_mul_diagonal,pow_two]
  rw [sq,ha.trace_eq_sum_eigenvalues,ha.rank_eq_card_non_zero_eigs,Fintype.card_subtype,
    ← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  split
  · nlinarith [sq_nonneg (t-ha.eigenvalues i)]
  · next h => simp [not_ne_iff.mp h]

theorem trace_sharpening {n s M : ℕ} (hn : 4 ≤ n) (hm : 16*n^3 ≤ M^2)
    (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.rank ≤ s)
    (hA : ∀ i j, |A i j - (if i = j then (M:ℝ) else 0)| ≤ s) : 2*n/5 < s := by
  by_contra! h
  let B := A + Aᵀ
  have hB : B.IsHermitian := by
    unfold IsHermitian; ext i j; simp [B,add_comm]
  have hr : B.rank ≤ 2*s := by
    have l : B.rank ≤ A.rank + Aᵀ.rank := by
      unfold B Matrix.rank
      rw [mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [rank_transpose] at l; omega
  let t := 2*(M:ℝ)
  have err (i j : Fin n) : (B i j - (if i = j then t else 0))^2 ≤ (2*(s:ℝ))^2 := by
    have a := abs_le.mp (hA i j)
    have b := abs_le.mp (hA j i)
    simp only [B,t,Matrix.add_apply,Matrix.transpose_apply]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*s),abs_le]
    by_cases e : i = j
    · subst j; simp at a ⊢; constructor <;> linarith
    · simp only [ite_eq_right e,ite_eq_right (Ne.symm e)] at a b ⊢; constructor <;> linarith
  have row (i : Fin n) : (B*B) i i - 2*t*B i i + t^2 ≤ n * (2*(s:ℝ))^2 := by
    have e := Finset.sum_le_sum (s := univ) (fun j _ => err i j)
    have b (j : Fin n) : B j i = B i j := by simp [B,add_comm]
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_ite,mul_zero,ite_pow,
      zero_pow (by decide : 2 ≠ 0),sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at e
    rw [Matrix.mul_apply]
    simp_rw [b,← pow_two]
    linarith
  have er := Finset.sum_le_sum (s := univ) fun i _ => row i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at er
  have tr := trace_rank_bound B hB t
  rw [Matrix.trace,Matrix.trace] at tr
  simp only [diag_apply] at tr
  have h₁ : (5:ℝ)*B.rank ≤ 4*n := by exact_mod_cast (show 5*B.rank ≤ 4*n by omega)
  have h₂ : (16:ℝ)*n^3 ≤ (M:ℝ)^2 := by exact_mod_cast hm
  have h₃ : (s:ℝ)^2 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (show s ≤ n by omega) 2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  dsimp [t] at *
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (M:ℝ)),
    mul_le_mul_of_nonneg_left h₂ hn'.le,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (n:ℝ)),
    show (0:ℝ) < n^4 by positivity]

theorem brooks_support_trace {n M : ℕ} (hn : 4 ≤ n) (hm : 16*n^3 ≤ M^2) (u : List F₂)
    (h : ∀ j : Fin n, covered u (spike j (Nat.clog 2 n) M)) : 2*n/5 < u.length := by
  choose v hv using h
  let z := fun i : Fin n => bifixWord i (Nat.clog 2 n)
  let U : Matrix (Fin n) (Fin u.length) ℝ :=
    Matrix.of fun i r => brooksCount (z i) (u.get r)
  let V : Matrix (Fin u.length) (Fin n) ℝ :=
    Matrix.of fun r j => if v j r then 1 else 0
  apply trace_sharpening hn hm (U*V)
  · simpa using (rank_mul_le_left U V).trans (rank_le_card_width U)
  intro i j
  have hc := count_product (bifixWord_spec i (Nat.clog 2 n)).1
    (bifixWord_no_self_overlap _ _) u (v j)
  have hi (k : Fin n) := k.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
  rw [hv,brooksCount_orthogonal (hi i) (hi j),abs_sub_comm] at hc
  simp only [Matrix.mul_apply,U,V,Matrix.of_apply,z,← Fin.ext_iff] at *
  exact_mod_cast hc.trans (Int.ofNat_le.mpr (Nat.sub_le _ _))

end Trace

/-- A path records displacement and the integral from every possible base point. -/
@[ext] structure Travel (G : Type) where
  pos : G
  fee : G → ℤ

namespace Travel
variable {G : Type} [Group G]
instance instOne : One (Travel G) := ⟨⟨1,fun _ => 0⟩⟩
instance instMul : Mul (Travel G) := ⟨fun x y => ⟨x.pos*y.pos, fun t => x.fee t + y.fee (t*x.pos)⟩⟩
instance instInv : Inv (Travel G) := ⟨fun x => ⟨x.pos⁻¹,fun t => -x.fee (t*x.pos⁻¹)⟩⟩

@[simp] theorem pos_mul (x y : Travel G) : (x*y).pos = x.pos*y.pos := rfl
@[simp] theorem pos_inv (x : Travel G) : x⁻¹.pos = x.pos⁻¹ := rfl
@[simp] theorem pos_one : (1 : Travel G).pos = 1 := rfl
@[simp] theorem fee_mul (x y : Travel G) (g : G) :
    (x*y).fee g = x.fee g + y.fee (g*x.pos) := rfl
@[simp] theorem fee_inv (x : Travel G) (g : G) : x⁻¹.fee g = -x.fee (g*x.pos⁻¹) := rfl
@[simp] theorem fee_one (g : G) : (1 : Travel G).fee g = 0 := rfl

instance instGroup : Group (Travel G) where
  mul_assoc := by intros; ext <;> simp [mul_assoc,add_assoc]
  one_mul := by intro x; ext <;> simp
  mul_one := by intro x; ext <;> simp
  inv_mul_cancel := by intro x; ext <;> simp

def dest : Travel G →* G := ⟨⟨fun t => t.pos,rfl⟩,fun _ _ => rfl⟩

theorem conj_fee (x y : Travel G) (h : y.pos = 1) (g : G) :
    (x*y*x⁻¹).fee g = y.fee (g*x.pos) := by simp [h]

end Travel

abbrev F2xF2Gen := Bool ⊕ Bool
abbrev F₄ := FreeGroup F2xF2Gen
abbrev Base := F₂ × F₂
abbrev Cochain := F2xF2Gen → Base → ℤ

def edge : F2xF2Gen → Base
  | .inl i => (of i,1)
  | .inr j => (1,of j)

def path (γ : Cochain) : F₄ →* Travel Base := lift fun i => ⟨edge i, γ i⟩
def dest : F₄ →* Base := lift edge

theorem path_pos (γ : Cochain) (x : F₄) : (path γ x).pos = dest x := by
  have e : Travel.dest.comp (path γ) = dest := by
    apply FreeGroup.ext_hom; intro i
    simp [path,dest,Travel.dest]
  exact DFunLike.congr_fun e x

def square (i j : Bool) : F₄ :=
  of (.inl i) * of (.inr j) * (of (.inl i))⁻¹ * (of (.inr j))⁻¹

@[simp] theorem square_dest (i j : Bool) : dest (square i j) = 1 := by
  simp [dest,square,edge,Prod.ext_iff]

/-- Integrate the indicator of one directed edge in the second free factor. -/
def treeEdge (h₀ : F₂) : F₂ →* Travel F₂ := lift fun i =>
  ⟨of i, fun h => if h = h₀ ∧ i = false then 1 else 0⟩

def treeCut (h₀ h : F₂) := (treeEdge h₀ h).fee 1

theorem treeCut_step (h₀ h : F₂) (j : Bool) : treeCut h₀ (h * of j) =
    treeCut h₀ h + (if h = h₀ ∧ j = false then 1 else 0) := by
  have e : Travel.dest.comp (treeEdge h₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    simp [treeEdge,Travel.dest]
  have ep : (treeEdge h₀ h).pos = h := DFunLike.congr_fun e h
  unfold treeCut
  rw [_root_.map_mul,Travel.fee_mul,ep,one_mul]
  simp [treeEdge]

def gamma (g₀ h₀ : F₂) : Cochain
  | .inl false, (g,h) => if g = g₀ then treeCut h₀ h else 0
  | _, _ => 0

theorem f2xF2_treeCutDeltaCochain (g₀ h₀ g h : F₂) (i j : Bool) :
    (path (gamma g₀ h₀) (square i j)).fee (g,h) =
    -(if g = g₀ ∧ h = h₀ ∧ i = false ∧ j = false then 1 else 0) := by
  cases i <;> cases j <;> simp [path,square,edge,gamma,treeCut_step]; grind

abbrev WordDag (X : Type) := Dag (fun x : FreeGroup X => x = 1 ∨ ∃ i, x = of i)
  Inv.inv (· * ·) (fun d : Empty => d.elim)
def WordDag.eval {X : Type} (w : WordDag X) := w.evalProof

abbrev Definitions (X : Type) (s : ℕ) := ∀ i : Fin s, WordDag (X ⊕ Fin i.val)

variable {s : ℕ}

def expand (W : Definitions X s) (i : Fin s) : FreeGroup X :=
  lift (Sum.elim of fun j => expand W ⟨j.val,j.isLt.trans i.isLt⟩) (W i).eval
termination_by i.val

def retract (W : Definitions X s) : FreeGroup (X ⊕ Fin s) →* FreeGroup X :=
  lift (Sum.elim of (expand W))

def defRel (W : Definitions X s) (i : Fin s) : FreeGroup (X ⊕ Fin s) :=
  of (.inr i) * (FreeGroup.map (Sum.map id (fun j => (⟨j.val,j.isLt.trans i.isLt⟩ : Fin s)))
    (W i).eval)⁻¹

omit [DecidableEq X] in
@[simp] theorem retract_map (W : Definitions X s) (x : FreeGroup X) :
    retract W (FreeGroup.map Sum.inl x) = x := by
  have e : (retract W).comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; simp [retract]
  exact DFunLike.congr_fun e x

omit [DecidableEq X] in
@[simp] theorem retract_defRel (W : Definitions X s) (i : Fin s) : retract W (defRel W i) = 1 := by
  have e : (retract W).comp (FreeGroup.map (Sum.map id
      (fun j : Fin i.val => (⟨j.val,j.isLt.trans i.isLt⟩ : Fin s)))) =
      lift (Sum.elim of fun j => expand W ⟨j.val,j.isLt.trans i.isLt⟩) := by
    apply FreeGroup.ext_hom; rintro (k|k) <;> simp [retract]
  unfold defRel
  rw [_root_.map_mul,_root_.map_inv,← MonoidHom.comp_apply,e]
  simp only [retract,lift_apply_of,Sum.elim_inr]
  rw [expand,mul_inv_cancel]

abbrev ProofDag (Y : Type) (R : FreeGroup Y → Prop) :=
  Dag R Inv.inv (· * ·) (fun g x => g*x*g⁻¹)

def f2xF2ExtRelators (W : Definitions F2xF2Gen s) (r : FreeGroup (F2xF2Gen ⊕ Fin s)) :=
  (∃ i j, r = FreeGroup.map Sum.inl (square i j)) ∨ ∃ i, r = defRel W i

structure Cell where
  atWord : F₄
  i : Bool
  j : Bool
  positive : Bool

def Cell.loop (c : Cell) := c.atWord *
  (if c.positive then square c.i c.j else (square c.i c.j)⁻¹) * c.atWord⁻¹

def fill {m : ℕ} (c : Fin m → Cell) := (List.ofFn (fun i => (c i).loop)).prod

def HomFills {m : ℕ} (c : Fin m → Cell) (w : F₄) :=
  ∀ γ x, (path γ (fill c)).fee x = (path γ w).fee x

def vanKampenArea (w : F₄) := sInf {m | ∃ c : Fin m → Cell, fill c = w}
def homArea (w : F₄) := sInf {m | ∃ c : Fin m → Cell, HomFills c w}

def places (n M : ℕ) (j : Fin n) := spike j (Nat.clog 2 n) M

def targetCells (n M : ℕ) (j : Fin n) : Cell :=
  ⟨FreeGroup.map Sum.inl (places n M j),false,false,true⟩

def f2xF2TargetWord (n M : ℕ) := fill (targetCells n M)

@[simp] theorem dest_inl (g : F₂) : dest (FreeGroup.map Sum.inl g) = (g,1) := by
  have e : dest.comp (FreeGroup.map Sum.inl) = MonoidHom.inl F₂ F₂ := by
    apply FreeGroup.ext_hom; intro i; simp [dest,edge]
  exact DFunLike.congr_fun e g

theorem fill_fee {m : ℕ} (c : Fin m → Cell) (γ : Cochain) (x : Base) :
    (path γ (fill c)).fee x = ∑ i, (path γ (c i).loop).fee x := by
  induction m with
  | zero => simp [fill]
  | succ m ih =>
    have h : (path γ (c 0).loop).pos = 1 := by
      rw [path_pos]; unfold Cell.loop; split <;> simp
    rw [Fin.sum_univ_succ,← ih (fun i => c i.succ)]
    unfold fill
    rw [ofFn_succ,List.prod_cons,_root_.map_mul,Travel.fee_mul,h,mul_one]

theorem cell_fee (c : Cell) (γ : Cochain) (x : Base) :
    (path γ c.loop).fee x =
      (if c.positive then (1:ℤ) else -1) * (path γ (square c.i c.j)).fee (x*dest c.atWord) := by
  have h : (path γ (square c.i c.j)).pos = 1 := by simp [path_pos]
  unfold Cell.loop; split <;> simp [h,path_pos]

def height : F₂ →* Multiplicative ℤ := lift fun _ => Multiplicative.ofAdd 1
def totalCut : Cochain
  | .inl _, (_,h) => -(height h).toAdd
  | .inr _, _ => 0

theorem totalCut_cell (c : Cell) : (path totalCut c.loop).fee 1 =
    if c.positive then 1 else -1 := by
  rw [cell_fee,one_mul]
  generalize dest c.atWord = g
  cases g
  simp [path,square,edge,totalCut,height]

theorem f2xF2TargetWord_area_eq (n M : ℕ) :
    vanKampenArea (f2xF2TargetWord n M) = n ∧ homArea (f2xF2TargetWord n M) = n := by
  have low (m : ℕ) (c : Fin m → Cell) (h : HomFills c (f2xF2TargetWord n M)) : n ≤ m := by
    have t := h totalCut 1
    simp [f2xF2TargetWord,fill_fee,totalCut_cell,targetCells] at t
    have u : ∑ i, (if (c i).positive then (1:ℤ) else -1) ≤ ∑ _ : Fin m, (1:ℤ) :=
      Finset.sum_le_sum fun _ _ => by split <;> norm_num
    rw [t] at u
    simpa using u
  have h : HomFills (targetCells n M) (f2xF2TargetWord n M) := fun _ _ => rfl
  constructor
  · exact le_antisymm (Nat.sInf_le (show n ∈ {m | ∃ c : Fin m → Cell,
        fill c = f2xF2TargetWord n M} from ⟨targetCells n M,rfl⟩))
      (le_csInf ⟨n,targetCells n M,rfl⟩ (by rintro m ⟨c,hc⟩; exact low m c (by rw [← hc]; exact fun _ _ => rfl)))
  · exact le_antisymm (Nat.sInf_le (show n ∈ {m | ∃ c : Fin m → Cell,
        HomFills c (f2xF2TargetWord n M)} from ⟨targetCells n M,h⟩))
      (le_csInf ⟨n,targetCells n M,h⟩ (by rintro m ⟨c,hc⟩; exact low m c hc))

theorem target_length (n M : ℕ) : (f2xF2TargetWord n M).toWord.length ≤
    n * (2*M*(3*Nat.clog 2 n + 5) + 4) := by
  let K := 3*Nat.clog 2 n + 5
  have bound (j : Fin n) : FreeGroup.norm (targetCells n M j).atWord ≤ M*K := by
    change FreeGroup.norm (FreeGroup.map Sum.inl ((FreeGroup.mk _) ^ M) : F₄) ≤ M*K
    rw [map_pow,FreeGroup.map.mk]
    generalize eq : (bifixWord j (Nat.clog 2 n)).map _ = w
    have l : w.length ≤ K := by rw [← eq,length_map]; exact (bifixWord_spec _ _).2
    induction M with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.succ_mul]
      exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add ih (norm_mk_le.trans l))
  have cell (j : Fin n) : FreeGroup.norm (targetCells n M j).loop ≤ 2*M*K+4 := by
    let g := (targetCells n M j).atWord
    have he : FreeGroup.norm (square false false) ≤ 4 := by decide
    have ht : FreeGroup.norm g ≤ M*K := bound j
    apply (FreeGroup.norm_mul_le (g*square false false) g⁻¹).trans
    rw [norm_inv_eq]
    have := FreeGroup.norm_mul_le g (square false false)
    nlinarith
  have aux (u : List F₄) (h : ∀ g ∈ u, FreeGroup.norm g ≤ 2*M*K+4) :
      FreeGroup.norm u.prod ≤ u.length*(2*M*K+4) := by
    induction u with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,length_cons,Nat.succ_mul,add_comm]
      exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add (h x (by simp))
        (ih fun y hy => h y (by simp [hy])))
  have t := aux (List.ofFn (fun j => (targetCells n M j).loop)) (by
    intro g hg; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg; exact cell j)
  rw [length_ofFn] at t
  exact t

theorem target_hit (n M : ℕ) (j : Fin n) :
    (path (gamma 1 1) (f2xF2TargetWord n M)).fee ((places n M j,1)⁻¹ : Base) ≠ 0 := by
  simp only [f2xF2TargetWord,fill_fee,cell_fee,targetCells,dest_inl,Prod.inv_mk,Prod.mk_mul_mk,
    f2xF2_treeCutDeltaCochain,inv_one,one_mul,↓reduceIte]
  apply ne_of_lt
  apply Finset.sum_neg' (fun i _ => by split <;> norm_num)
  exact ⟨j,mem_univ _,by simp⟩

def coefficient (w : F₄) (g : Base) := -(path (gamma 1 1) w).fee g⁻¹

theorem chain_places (n M : ℕ) (P : ChainSlp Base)
    (hP : P.evalProof = coefficient (f2xF2TargetWord n M)) :
    ∃ u : List F₂, u.length < P.proofSize ∧ ∀ j, covered u (places n M j) := by
  refine ⟨P.shifts.map Prod.fst,by simpa using P.shift_lt,?_⟩
  · intro j
    have ht := f2xF2_supportProduct_subset P (places n M j,1)
      (by rw [hP]; exact neg_ne_zero.mpr (target_hit _ _ _))
    suffices ∀ u : List Base, ∀ g : Base, covered u g → covered (u.map Prod.fst) g.1 from
      this _ _ ht
    intro u g hg
    obtain ⟨v,rfl⟩ := hg
    induction u with
    | nil => exact ⟨Fin.elim0,rfl⟩
    | cons d u ih =>
      obtain ⟨w,hw⟩ := ih (Fin.tail v)
      rw [List.map_cons]
      refine ⟨Fin.cons (v 0) w,?_⟩
      cases h : v 0 <;> simp [orderedProd,h,hw]

theorem proof_places (W : Definitions F2xF2Gen s) (n M : ℕ)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n M)) :
    ∃ u : List F₂, u.length < P.proofSize ∧ ∀ j, covered u (places n M j) := by
  let f := (path (gamma 1 1)).comp (retract W)
  let π := fun x => (f x).pos.1
  have h := supportProduct P π (fun x => (f x).pos = 1)
    (fun x g => ∃ h : F₂, (f x).fee (g⁻¹,h) ≠ 0)
    (by
      rintro x (⟨i,j,rfl⟩|⟨i,rfl⟩)
      · constructor
        · simp [f,path_pos]
        · rintro g ⟨y,hy⟩
          simp [f,f2xF2_treeCutDeltaCochain] at hy
          grind
      · simp [f])
    (by
      intro x hx
      simp only [_root_.map_inv,Travel.pos_inv,Travel.fee_inv,hx,inv_one,mul_one,neg_ne_zero]
      simp)
    (by
      intro x y hx hy
      simp only [_root_.map_mul,Travel.pos_mul,Travel.fee_mul,hx,hy,mul_one]
      refine ⟨trivial,?_⟩
      rintro g ⟨t,ht⟩
      by_cases e : (f x).fee (g⁻¹,t) = 0
      · exact .inr ⟨t,by simpa [e] using ht⟩
      · exact .inl ⟨t,e⟩)
    (by
      intro d x hx
      constructor
      · simp [hx]
      · rintro g ⟨y,hy⟩
        refine ⟨y*(f d).pos.2,?_⟩
        rw [_root_.map_mul,_root_.map_mul,_root_.map_inv,Travel.conj_fee _ _ hx] at hy
        simp only [π,mul_inv_rev,inv_inv]
        exact hy)
  refine ⟨P.shifts.map π,by simpa using P.shift_lt,?_⟩
  intro j
  apply h.2
  refine ⟨1,?_⟩
  simpa [f,hP] using target_hit n M j

theorem f2xF2_homSlp_exp_sep_from_logArea (n : ℕ) (hn : 2 ≤ n)
    (P : ChainSlp Base) (hP : P.evalProof = coefficient (f2xF2TargetWord n ((n-1)^2))) :
    n+1 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := chain_places n _ P hP
  exact Nat.succ_le_of_lt ((brooks_support_lower_bound hn u h).trans_lt hu)

theorem f2xF2_proofDag_exp_sep_from_logArea (W : Definitions F2xF2Gen s)
    (n : ℕ) (hn : 2 ≤ n) (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n ((n-1)^2))) :
    n+1 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := proof_places W n _ P hP
  exact Nat.succ_le_of_lt ((brooks_support_lower_bound hn u h).trans_lt hu)

theorem f2xF2_homSlp_trace (n M : ℕ) (hn : 4 ≤ n) (hm : 16*n^3 ≤ M^2)
    (P : ChainSlp Base) (hP : P.evalProof = coefficient (f2xF2TargetWord n M)) :
    2*n/5+2 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := chain_places n _ P hP
  have := brooks_support_trace hn hm u h
  omega

theorem f2xF2_proofDag_trace (W : Definitions F2xF2Gen s)
    (n M : ℕ) (hn : 4 ≤ n) (hm : 16*n^3 ≤ M^2) (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n M)) :
    2*n/5+2 ≤ P.proofSize := by
  obtain ⟨u,hu,h⟩ := proof_places W n _ P hP
  have := brooks_support_trace hn hm u h
  omega

theorem target_coefficient (n M : ℕ) (hM : 0 < M) (j : Fin n) :
    coefficient (f2xF2TargetWord n M) (places n M j,1) = 1 := by
  have inj : Function.Injective (places n M) := by
    intro i k h
    have lo (r : Fin n) := r.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
    have e := congrArg (brooksCount (bifixWord i (Nat.clog 2 n))) h
    unfold places at e
    rw [brooksCount_orthogonal (lo i) (lo i),brooksCount_orthogonal (lo i) (lo k)] at e
    split_ifs at e <;> omega
  simp only [coefficient,f2xF2TargetWord,fill_fee,cell_fee,targetCells,dest_inl,Prod.inv_mk,
    Prod.mk_mul_mk,f2xF2_treeCutDeltaCochain,inv_one,one_mul,↓reduceIte]
  simp [inv_mul_eq_one,inj.eq_iff]

theorem signedSupport_forced {m n M : ℕ} (c : Fin m → Cell)
    (h : HomFills c (f2xF2TargetWord n M)) (j : Fin n) :
    coefficient (fill c) (places n M j,1) ≠ 0 := by
  unfold coefficient
  rw [h]
  exact neg_ne_zero.mpr (target_hit _ _ _)

section Windows
abbrev Alphabet (X : Type) := List (X × Bool)

def windows (k : ℕ) (u : Alphabet X) : Finset (Alphabet X) :=
  (Finset.range (u.length + 1 - k)).image fun i => (u.drop i).take k

def both (k : ℕ) (x : FreeGroup X) := windows k x.toWord ∪ windows k x⁻¹.toWord

private theorem prefix_windows (u v : Alphabet X) (k : ℕ) :
    windows k u ⊆ windows k (u ++ v) := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.mem_range] at hi
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by simp; omega),by
    rw [drop_append_of_le_length (by omega),take_append_of_le_length (by simp; omega)]⟩

private theorem suffix_windows (u v : Alphabet X) (k : ℕ) :
    windows k v ⊆ windows k (u ++ v) := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.mem_range] at hi
  exact Finset.mem_image.mpr ⟨u.length+i,Finset.mem_range.mpr (by simp; omega),by
    rw [drop_append,drop_eq_nil_of_le (by omega)]; simp⟩

private theorem extra (k : ℕ) (x y : FreeGroup X) :
    ∃ E : Finset (Alphabet X), E.card ≤ k-1 ∧
      windows k (x*y).toWord ⊆ windows k x.toWord ∪ windows k y.toWord ∪ E := by
  obtain ⟨u,t,v,hx,hy,he⟩ := red_split x y
  rw [hx,hy,he]
  refine ⟨(Ico (u.length+1-k) u.length).image (fun i => ((u++v).drop i).take k),
    Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega),?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  simp only [Finset.mem_range,length_append] at hi
  by_cases e : u.length ≤ i
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply suffix_windows
    exact Finset.mem_image.mpr ⟨i-u.length,Finset.mem_range.mpr (by omega),by
      rw [drop_append,drop_eq_nil_of_le e,nil_append]⟩
  by_cases f : i+k ≤ u.length
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply prefix_windows
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by
      rw [drop_append_of_le_length (by omega),take_append_of_le_length (by simp; omega)]⟩
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr (by omega),rfl⟩)

theorem freeRed_subword_card_mul_le (k : ℕ) (x y : FreeGroup X)
    (U : Finset (Alphabet X)) (hx : both k x ⊆ U) (hy : both k y ⊆ U) :
    (U ∪ both k (x*y)).card ≤ U.card + 2*(k-1) := by
  obtain ⟨E,hE,e⟩ := extra k x y
  obtain ⟨F,hF,f⟩ := extra k y⁻¹ x⁻¹
  apply le_trans (b := (U ∪ (E ∪ F)).card)
  · apply Finset.card_le_card
    unfold both at *
    rw [mul_inv_rev]
    simp only [Finset.subset_iff,Finset.mem_union] at *
    grind
  · have := Finset.card_union_le U (E ∪ F)
    have := Finset.card_union_le E F
    omega

/-- The combined word and proof pools may even be interleaved. -/
inductive SlpDehn (R : FreeGroup X → Prop) : ℕ → Set (FreeGroup X) → Prop
  | start : SlpDehn R 0 ∅
  | leaf {n S x} : SlpDehn R n S → (R x ∨ x.toWord.length ≤ 1) → SlpDehn R (n+1) (insert x S)
  | inv {n S x} : SlpDehn R n S → x ∈ S → SlpDehn R (n+1) (insert x⁻¹ S)
  | mul {n S x y} : SlpDehn R n S → x ∈ S → y ∈ S → SlpDehn R (n+1) (insert (x*y) S)
  | conj {n S x y} : SlpDehn R n S → x ∈ S → y ∈ S → SlpDehn R (n+1) (insert (x*y*x⁻¹) S)

theorem slpDehn_subword_complexity_lb {R : FreeGroup X → Prop} {k n : ℕ} (hk : 2 ≤ k)
    (hr : ∀ x, R x → x.toWord.length < k) {S} (h : SlpDehn R n S) {w} (hw : w ∈ S) :
    (windows k w.toWord).card ≤ 4*(k-1)*n := by
  suffices ∃ U : Finset (Alphabet X), U.card ≤ 4*(k-1)*n ∧ ∀ x ∈ S, both k x ⊆ U by
    obtain ⟨U,hu,hm⟩ := this
    exact (Finset.card_le_card (Finset.subset_union_left.trans (hm _ hw))).trans hu
  clear hw
  have ei (x : FreeGroup X) : both k x⁻¹ = both k x := by simp [both,union_comm]
  induction h with
  | start => exact ⟨∅,by simp⟩
  | @leaf n S x _ hx ih =>
    obtain ⟨U,hU,t⟩ := ih
    refine ⟨U,by rw [Nat.mul_succ]; omega,?_⟩
    rintro y (rfl|hy)
    · have hl : y.toWord.length < k := hx.elim (hr y) (by omega)
      have e : y.toWord.length+1-k = 0 := by omega
      simp [both,windows,toWord_inv,invRev,e]
    · exact t _ hy
  | inv _ hx ih =>
    obtain ⟨U,hU,t⟩ := ih
    refine ⟨U,by rw [Nat.mul_succ]; omega,?_⟩
    rintro y (rfl|hy)
    · rw [ei]; exact t _ hx
    · exact t _ hy
  | @mul n S x y _ hx hy ih =>
    obtain ⟨U,hU,t⟩ := ih
    refine ⟨U ∪ both k (x*y), (freeRed_subword_card_mul_le k x y U (t _ hx) (t _ hy)).trans
      (by rw [Nat.mul_succ]; omega),?_⟩
    rintro z (rfl|hz)
    · exact Finset.subset_union_right
    · exact (t _ hz).trans Finset.subset_union_left
  | @conj n S x y _ hx hy ih =>
    obtain ⟨U,hU,t⟩ := ih
    have l := freeRed_subword_card_mul_le k x y U (t _ hx) (t _ hy)
    have r := freeRed_subword_card_mul_le k (x*y) x⁻¹ (U ∪ both k (x*y))
      Finset.subset_union_right (by rw [ei]; exact (t _ hx).trans Finset.subset_union_left)
    refine ⟨_,r.trans (by rw [Nat.mul_succ]; omega),?_⟩
    rintro z (rfl|hz)
    · exact Finset.subset_union_right
    · exact ((t _ hz).trans Finset.subset_union_left).trans Finset.subset_union_left

/-- Charged definition pool. Leaf expansions are free when their symmetric
windows already occur in this pool. -/
theorem slpDehn_extended_lb {R : FreeGroup (X ⊕ Fin s) → Prop} (W : Definitions X s)
    {k n d : ℕ} (U : Finset (Alphabet X)) (budget : U.card ≤ 4*(k-1)*d)
    (leaf : ∀ x, R x ∨ x.toWord.length ≤ 1 → both k (retract W x) ⊆ U)
    {S} (h : SlpDehn R n S) {w} (hw : FreeGroup.map Sum.inl w ∈ S) :
    (windows k w.toWord).card ≤ 4*(k-1)*(d+n) := by
  suffices ∃ V : Finset (Alphabet X), U ⊆ V ∧ V.card ≤ 4*(k-1)*(d+n) ∧
      ∀ x ∈ S, both k (retract W x) ⊆ V by
    obtain ⟨V,_,hv,m⟩ := this
    have f := m _ hw
    rw [retract_map] at f
    exact (Finset.card_le_card (Finset.subset_union_left.trans f)).trans hv
  clear hw
  have ei (x : FreeGroup X) : both k x⁻¹ = both k x := by simp [both,union_comm]
  induction h with
  | start => exact ⟨U,Subset.refl _,by simpa using budget,by simp⟩
  | leaf _ hx ih =>
    obtain ⟨V,hv,t,l⟩ := ih
    refine ⟨V,hv,by rw [← Nat.add_assoc,Nat.mul_succ]; omega,?_⟩
    rintro x (rfl|hy)
    · exact (leaf x hx).trans hv
    · exact l _ hy
  | inv _ hx ih =>
    obtain ⟨V,hv,t,l⟩ := ih
    refine ⟨V,hv,by rw [← Nat.add_assoc,Nat.mul_succ]; omega,?_⟩
    rintro x (rfl|hy)
    · rw [_root_.map_inv,ei]; exact l _ hx
    · exact l _ hy
  | mul _ hx hy ih =>
    obtain ⟨V,hv,t,l⟩ := ih
    have r := freeRed_subword_card_mul_le k _ _ V (l _ hx) (l _ hy)
    refine ⟨_,hv.trans Finset.subset_union_left,r.trans (by rw [← Nat.add_assoc,Nat.mul_succ]; omega),?_⟩
    rintro x (rfl|hz)
    · rw [_root_.map_mul]; exact Finset.subset_union_right
    · exact (l _ hz).trans Finset.subset_union_left
  | @conj n S x y _ hx hy ih =>
    obtain ⟨V,hv,t,l⟩ := ih
    have r := freeRed_subword_card_mul_le k _ _ V (l _ hx) (l _ hy)
    have z := freeRed_subword_card_mul_le k _ (retract W x)⁻¹
      (V ∪ both k (retract W x * retract W y)) Finset.subset_union_right
      (by rw [ei]; exact (l _ hx).trans Finset.subset_union_left)
    refine ⟨_,(hv.trans Finset.subset_union_left).trans Finset.subset_union_left,
      z.trans (by rw [← Nat.add_assoc,Nat.mul_succ]; omega),?_⟩
    rintro x (rfl|hz)
    · rw [_root_.map_mul,_root_.map_mul,_root_.map_inv]; exact Finset.subset_union_right
    · exact ((l _ hz).trans Finset.subset_union_left).trans Finset.subset_union_left

def binaryBlock {m : ℕ} (v : Fin m → Bool) : Letters := List.ofFn (fun i => (v i,true))

theorem deBruijn_loop_lb {m n : ℕ} (hm : 5 ≤ m) (u v : Letters)
    (hu : ∀ f : Fin m → Bool, binaryBlock f ∈ windows m u) (hr : IsReduced (u++v))
    {S} (h : SlpDehn (fun x : F₂ => x = of false * of true * (of false)⁻¹ * (of true)⁻¹) n S)
    (hw : FreeGroup.mk (u++v) ∈ S) : 2^m ≤ 4*(m-1)*n := by
  apply le_trans _ (slpDehn_subword_complexity_lb (k := m) (by omega) _ h hw)
  · rw [toWord_mk,hr.reduce_eq]
    have inj : Function.Injective (@binaryBlock m) := by
      intro x y he
      have := List.ofFn_injective he
      exact funext fun i => congrArg Prod.fst (congrFun this i)
    have := Fintype.card_le_of_injective
      (fun f : Fin m → Bool => (⟨binaryBlock f,prefix_windows u v m (hu f)⟩ :
        ↥(windows m (u++v)))) (fun _ _ e => inj (congrArg Subtype.val e))
    simpa [Fintype.card_fun] using this
  · rintro _ rfl
    apply lt_of_le_of_lt (b := 4) _ hm
    decide


section PreferA
/-- Greedy binary walk, read from right to left. At every vertex the
outgoing a-edge must be used before its b-edge. -/
def seen (S : Finset Letters) (x : Letters) : ℕ := if x ∈ S then 1 else 0
def outgoing (S : Finset Letters) (x : Letters) := seen S (a::x) + seen S (b::x)
def incoming (S : Finset Letters) (x : Letters) := seen S (x++[a]) + seen S (x++[b])

structure TrailState (m : ℕ) (S : Finset Letters) (u v : Letters) : Prop where
  size : u.length = S.card+m
  headSize : v.length = m
  head : v <+: u
  ends : replicate m b <:+ u
  pos : Positive u
  found : S ⊆ windows (m+1) u
  blocks : ∀ w ∈ S, w.length = m+1 ∧ Positive w
  prefer : ∀ x, b::x ∈ S → a::x ∈ S
  flow : ∀ x, outgoing S x + (if v = x then 1 else 0) =
    incoming S x + (if replicate m b = x then 1 else 0)

private theorem seen_step (S : Finset Letters) (w : Letters) (h : w ∉ S) (z : Letters) :
    seen (insert w S) z = seen S z + (if w = z then 1 else 0) := by
  unfold seen
  by_cases e : w = z
  · subst z; simp [h]
  · simp [e,Ne.symm e]

private theorem split_end {u : Letters} (h : Positive u) (ne : u ≠ []) :
    ∃ v d, u = v ++ [(d,true)] := by
  induction u using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v c _ =>
    exact ⟨v,c.1,by rw [← h c (by simp)]⟩

private theorem trail_step {m : ℕ} {S : Finset Letters} {u v : Letters} (t : TrailState m S u v)
    (c : Bool) (h : (c,true)::v ∉ S) (e : c = true → a::v ∈ S) :
    ∃ z, TrailState m (insert ((c,true)::v) S) ((c,true)::u) z := by
  let w := (c,true)::v
  have p : Positive w := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · rfl
    · exact t.pos d (t.head.mem hd)
  obtain ⟨z,d,eq⟩ := split_end p (by simp [w])
  have l : w.length = m+1 := by simp [w,t.headSize]
  have lz : z.length = m := by rw [eq,length_append] at l; simp at l; exact l
  have pre : w <+: (c,true)::u := (prefix_cons_inj _).mpr t.head
  refine ⟨z,?_,lz,(prefix_append z [(d,true)]).trans (eq ▸ pre),
    t.ends.trans ⟨[(c,true)],rfl⟩,?_,?_,?_,?_,?_⟩
  · simp [Finset.card_insert_of_notMem h,t.size]; omega
  · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
    · rfl
    · exact t.pos _ hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · apply Finset.mem_image.mpr
      refine ⟨0,Finset.mem_range.mpr (by simp [t.size]),?_⟩
      simpa only [l,drop_zero] using (prefix_iff_eq_take.mp pre).symm
    · exact suffix_windows [(c,true)] u _ (t.found hi)
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨l,p⟩
    · exact t.blocks _ hi
  · intro x hx
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hx with he|he
    · simp [b] at he; rw [he.2]; exact e he.1
    · exact t.prefer _ he
  · intro x
    have o : outgoing (insert w S) x = outgoing S x + (if v = x then 1 else 0) := by
      simp only [outgoing,seen_step S w h]
      cases c <;> simp [w,a,b] <;> omega
    have i : incoming (insert w S) x = incoming S x + (if z = x then 1 else 0) := by
      simp only [incoming,seen_step S w h]
      rw [eq]
      cases d <;> simp [a,b] <;> omega
    change outgoing (insert w S) x + _ = incoming (insert w S) x + _
    rw [o,i,t.flow]; omega

private theorem all_blocks {m : ℕ} {S : Finset Letters} {u v : Letters}
    (t : TrailState m S u v) (stop : ∀ c, (c,true)::v ∈ S) :
    ∀ w : Letters, w.length = m+1 → Positive w → w ∈ S := by
  have base : v = replicate m b := by
    have e := t.flow v
    by_contra hn
    simp [outgoing,seen,a,b,stop,incoming,Ne.symm hn] at e
    split_ifs at e <;> omega
  subst v
  have full (x : Letters) (hx : b::x ∈ S) (d : Bool) : x++[(d,true)] ∈ S := by
    have e := t.flow x
    have f := t.prefer x hx
    simp only [outgoing,incoming,seen,ite_eq_left hx,ite_eq_left f,add_left_inj] at e
    cases d <;> unfold a b at * <;> split_ifs at e <;> omega
  have aux (q : Letters) (hq : Positive q) (r : ℕ) (l : r+q.length = m) :
      b :: (replicate r b ++ q) ∈ S := by
    induction q using List.reverseRecOn generalizing r with
    | nil => simp at l; subst r; simpa using stop true
    | append_singleton q c ih =>
      have hc := hq c (by simp)
      have he := ih (fun i hi => hq i (by simp [hi])) (r+1) (by simp at l; omega)
      simpa [replicate_succ,← hc] using full _ he c.1
  rintro (_|⟨⟨d,s⟩,w⟩) l p
  · simp at l
  have h := aux w (fun i hi => p i (by simp [hi])) 0 (by simpa using l)
  have : s = true := p (d,s) (by simp)
  subst s; cases d
  · exact t.prefer _ (by simpa using h)
  · simpa using h

private theorem binary_range {m : ℕ} (w : Letters) (l : w.length = m) (p : Positive w) :
    ∃ f : Fin m → Bool, binaryBlock f = w := by
  subst m
  refine ⟨fun i => (w.get i).1,?_⟩
  unfold binaryBlock
  conv_rhs => rw [← List.ofFn_get w]
  apply congrArg List.ofFn
  ext i
  · rfl
  · exact (p _ (w.get_mem i)).symm

theorem preferA_deBruijn (m : ℕ) :
    ∃ u : Letters, u.length = 2^(m+1)+m ∧ Positive u ∧ replicate m b <:+ u ∧
      a ∈ u ∧ ∀ f : Fin (m+1) → Bool, binaryBlock f ∈ windows (m+1) u := by
  classical
  let D := Finset.univ.image (@binaryBlock (m+1))
  let T := D.powerset.filter (fun S => ∃ u v, TrailState m S u v)
  have ne : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,replicate m b,replicate m b,?_⟩⟩
    constructor <;> simp [Positive,List.mem_replicate,b,outgoing,incoming,seen]
  obtain ⟨S,hS,hs⟩ := Finset.exists_max_image T Finset.card ne
  obtain ⟨sub,u,v,t⟩ := mem_filter.mp hS
  have stop (c : Bool) (e : c = true → a::v ∈ S) : (c,true)::v ∈ S := by
    by_contra hn
    obtain ⟨z,t'⟩ := trail_step t c hn e
    have hh : insert ((c,true)::v) S ⊆ D := by
      intro w hw
      obtain ⟨l,p⟩ := t'.blocks w hw
      obtain ⟨f,hf⟩ := binary_range w l p
      exact Finset.mem_image.mpr ⟨f,mem_univ _,hf⟩
    have := hs _ (mem_filter.mpr ⟨mem_powerset.mpr hh,_,_,t'⟩)
    rw [card_insert_of_notMem hn] at this; omega
  have ea : a::v ∈ S := stop false (by simp)
  have all := all_blocks t (fun c => stop c (fun _ => ea))
  have ins (f : Fin (m+1) → Bool) : binaryBlock f ∈ S := by
    apply all _ (by simp [binaryBlock])
    intro i hi; simp only [binaryBlock,List.mem_ofFn] at hi
    obtain ⟨j,rfl⟩ := hi; rfl
  have eq : D = S := Finset.Subset.antisymm
    (Finset.image_subset_iff.mpr fun f _ => ins f) (mem_powerset.mp sub)
  have inj : Function.Injective (@binaryBlock (m+1)) := by
    intro f g h
    exact funext fun i => congrArg Prod.fst (congrFun (List.ofFn_injective h) i)
  have ha : a ∈ u := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (t.found ea)
    exact List.mem_of_mem_drop (List.mem_of_mem_take (by rw [e]; simp))
  exact ⟨u,by rw [t.size,← eq]; simp [D,Finset.card_image_of_injective _ inj],
    t.pos,t.ends,ha,fun f => t.found (ins f)⟩


def torusRel : F₂ := of false * of true * (of false)⁻¹ * (of true)⁻¹

/-- At most k positive conjugates suffice for the sorting area certificate. -/
inductive Tiles : ℕ → F₂ → Prop
  | unit (k) : Tiles k 1
  | square : Tiles 1 torusRel
  | join {m n x y} : Tiles m x → Tiles n y → Tiles (m+n) (x*y)
  | shift {m x} (g : F₂) : Tiles m x → Tiles m (g*x*g⁻¹)
  | weaken {m n x} : Tiles m x → m ≤ n → Tiles n x

private theorem commute_cost (n : ℕ) :
    Tiles n (of false * of true ^ n * (of false)⁻¹ * (of true ^ n)⁻¹) := by
  induction n with
  | zero => simpa using Tiles.unit 0
  | succ n ih =>
    have t := Tiles.join Tiles.square (Tiles.shift (of true) ih)
    rw [Nat.add_comm] at t
    convert t using 1
    unfold torusRel; rw [pow_succ']; group

def sorted (u : Letters) := replicate (u.count b) b ++ replicate (u.count a) a

private theorem sorted_mk (u : Letters) : FreeGroup.mk (sorted u) =
    of true ^ (u.count b) * of false ^ (u.count a) := by
  unfold sorted
  rw [← FreeGroup.mul_mk]
  conv_rhs => rw [← mk_toWord (x := of true ^ u.count b),← mk_toWord (x := of false ^ u.count a)]
  rw [toWord_of_pow,toWord_of_pow]

private theorem sorting_cost {u : Letters} (p : Positive u) :
    u.count a + u.count b = u.length ∧
    Tiles (u.count a*u.count b) (FreeGroup.mk u * (FreeGroup.mk (sorted u))⁻¹) := by
  simp only [sorted_mk]
  induction u with
  | nil => exact ⟨rfl,by simpa [show FreeGroup.mk ([] : Letters) = 1 from rfl] using Tiles.unit 0⟩
  | cons c u ih =>
    obtain ⟨l,h⟩ := ih (fun i hi => p i (by simp [hi]))
    have e := p c (by simp)
    obtain ⟨d,s⟩ := c
    change s = true at e
    subst s
    have head : FreeGroup.mk ((d,true)::u) = of d * FreeGroup.mk u := rfl
    rw [head,List.length_cons]
    cases d
    · rw [show count a ((false,true)::u) = count a u + 1 by simp [a],
          show count b ((false,true)::u) = count b u by simp [b]]
      refine ⟨by omega,?_⟩
      rw [Nat.add_mul,one_mul]
      convert Tiles.join (Tiles.shift (of false) h) (commute_cost (u.count b)) using 1
      rw [pow_succ']; group
    · rw [show count a ((true,true)::u) = count a u by simp [a],
          show count b ((true,true)::u) = count b u + 1 by simp [b]]
      refine ⟨by omega,Tiles.weaken ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
      convert Tiles.shift (of true) h using 1
      rw [pow_succ']; group

def torusLoop (u : Letters) := u ++ invRev (sorted u)

theorem deBruijn_separation {m : ℕ} (hm : 5 ≤ m) :
    ∃ u : Letters, (torusLoop u).length = 2*(2^m+m-1) ∧ IsReduced (torusLoop u) ∧
      Tiles (2^(2*m)) (FreeGroup.mk (torusLoop u)) ∧
      ∀ n S, SlpDehn (· = torusRel) n S → FreeGroup.mk (torusLoop u) ∈ S →
        2^m ≤ 4*(m-1)*n := by
  obtain _|r := m
  · omega
  obtain ⟨u,l,p,he,ha,all⟩ := preferA_deBruijn r
  obtain ⟨hcount,ht⟩ := sorting_cost p
  have red : IsReduced (torusLoop u) := by
    have hu := IsReduced.of_reduce_eq (pos_red p)
    have hs : IsReduced (invRev (sorted u)) := by
      apply IsReduced.of_reduce_eq
      rw [reduce_invRev,pos_red]
      intro i hi
      simp only [sorted,mem_append,mem_replicate] at hi
      rcases hi with h|h <;> rw [h.2]
    have endu : ∃ v, u = v ++ [b] := by
      obtain ⟨z,hz⟩ := he
      refine ⟨z ++ replicate (r-1) b,?_⟩
      rw [append_assoc,← replicate_succ',Nat.sub_add_cancel (by omega)]; exact hz.symm
    have start : ∃ v, invRev (sorted u) = (false,false)::v := by
      have hp : 0 < u.count a := List.count_pos_iff.mpr ha
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [sorted,hk,replicate_succ',invRev_append,invRev_append]
      exact ⟨_,rfl⟩
    unfold torusLoop
    obtain ⟨v,hv⟩ := start
    rw [hv] at hs ⊢
    have hj : IsReduced (u ++ [(false,false)]) := by
      obtain ⟨w,hw⟩ := endu
      rw [hw] at hu ⊢
      exact hu.append_overlap (isReduced_cons_cons.mpr ⟨by simp,IsReduced.singleton⟩) (by simp)
    simpa only [append_assoc,singleton_append] using hj.append_overlap hs (by simp)
  refine ⟨u,?_,red,?_,fun _ _ h hw => deBruijn_loop_lb hm _ _ all red h hw⟩
  · simp only [torusLoop,length_append,invRev_length,sorted,length_replicate]; omega
  · rw [torusLoop,← FreeGroup.mul_mk,← inv_mk]
    apply ht.weaken
    have e : u.count a + u.count b ≤ 2*2^(r+1) := by have := Nat.lt_two_pow_self (n := r+1); omega
    rw [mul_comm 2 (r+1),pow_mul]
    have q : 4*u.count a*u.count b ≤ (u.count a + u.count b)^2 := by
      exact_mod_cast (show (4:ℤ)*u.count a*u.count b ≤ ((u.count a:ℤ)+u.count b)^2 by
        nlinarith [sq_nonneg ((u.count a:ℤ) - u.count b)])
    nlinarith [Nat.mul_self_le_mul_self e]

end PreferA

end Windows


section Cube
open Matrix

def bit (b : Bool) : ℤ := if b then 1 else 0

def binaryMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bool) : Matrix (Fin n) (Fin m) ℤ :=
  A.map bit

def hadamardMax (n : ℕ) :=
  (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).sup fun A => (binaryMatrix A).det.natAbs

theorem supportCube (P : ChainSlp (Multiplicative ℤ × Multiplicative ℤ)) (g)
    (h : P.evalProof g ≠ 0) : ∃ v : Fin P.shifts.length → Bool,
    g.1.toAdd = ∑ i, bit (v i) * (P.shifts.get i).1.toAdd := by
  obtain ⟨v,rfl⟩ := f2xF2_supportProduct_subset P g h
  refine ⟨v,?_⟩
  clear h
  generalize P.shifts = u at *
  induction u with
  | nil => simp [orderedProd]
  | cons g u ih =>
    have t := ih (Fin.tail v)
    rw [orderedProd]
    simp only [length_cons] at v t ⊢
    rw [Fin.sum_univ_succ]
    simp [bit,ite_mul] at t
    cases he : v 0 <;> simp [bit] <;> exact t

private theorem maximal_columns {m r : ℕ} (hr : r < m) (V : Matrix (Fin m) (Fin r) Bool) :
    ∃ (A : Matrix (Fin m) (Fin m) Bool) (j : Fin m), (binaryMatrix A).det ≠ 0 ∧
      ∀ k, ((binaryMatrix A).updateCol j (fun i => bit (V i k))).det = 0 := by
  classical
  let good (A : Matrix (Fin m) (Fin m) Bool) :=
    Finset.univ.filter (fun j => ∃ k, ∀ i, A i j = V i k)
  let D := Finset.univ.filter fun A : Matrix (Fin m) (Fin m) Bool => (binaryMatrix A).det ≠ 0
  have ne : D.Nonempty := by
    let I : Matrix (Fin m) (Fin m) Bool := Matrix.of fun i j => decide (i = j)
    have e : binaryMatrix I = 1 := by ext i j; simp [binaryMatrix,I,bit,Matrix.one_apply]
    exact ⟨I,by simp [D,e]⟩
  obtain ⟨A,hA,ha⟩ := Finset.exists_max_image D (fun M => (good M).card) ne
  have hn := (Finset.mem_filter.mp hA).2
  have missing : ∃ j, j ∉ good A := by
    by_contra! all
    choose f hf using fun j => (Finset.mem_filter.mp (all j)).2
    have inj : Function.Injective f := by
      intro i j he
      by_contra hij
      exact hn (Matrix.det_zero_of_column_eq hij (fun k => by
        simp [binaryMatrix,hf,he]))
    have := Fintype.card_le_of_injective _ inj
    simp at this; omega
  obtain ⟨j,hj⟩ := missing
  refine ⟨A,j,hn,fun k => ?_⟩
  let B := A.updateCol j (fun i => V i k)
  have e : (binaryMatrix A).updateCol j (fun i => bit (V i k)) = binaryMatrix B := by
    ext i l; by_cases h : l = j <;> simp [B,binaryMatrix,h]
  rw [e]
  by_contra h
  have sub : insert j (good A) ⊆ good B := by
    intro l hl
    refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases e : l = j
    · exact ⟨k,by simp [B,e]⟩
    obtain ⟨k',hk⟩ := (Finset.mem_filter.mp ((Finset.mem_insert.mp hl).resolve_left e)).2
    exact ⟨k',by simp [B,e,hk]⟩
  have hc := (Finset.card_le_card sub).trans (ha B (by simp [D,h]))
  rw [Finset.card_insert_of_notMem hj] at hc
  omega

theorem hadamard_cramer_gap {n r : ℕ} (e : Fin (n+1) → ℤ)
    (gap : ∀ k, (hadamardMax n : ℤ) * ∑ i ∈ Finset.Iio k, e i < e k)
    (pos : ∀ k, 0 < e k) (V : Matrix (Fin (n+1)) (Fin r) Bool) (d : Fin r → ℤ)
    (h : ∀ i, e i = ∑ k, bit (V i k) * d k) : n+1 ≤ r := by
  by_contra! hr
  obtain ⟨A,j,hn,hzero⟩ := maximal_columns hr V
  let c := fun i : Fin (n+1) =>
    (-1 : ℤ)^(i.val+j.val) * ((binaryMatrix A).submatrix i.succAbove j.succAbove).det
  have bound (i) : |c i| ≤ (hadamardMax n : ℤ) := by
    have hl : (binaryMatrix (A.submatrix i.succAbove j.succAbove)).det.natAbs ≤ hadamardMax n :=
      Finset.le_sup (f := fun M => (binaryMatrix M).det.natAbs) (mem_univ _)
    simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (show |(binaryMatrix (A.submatrix i.succAbove j.succAbove)).det| ≤
      (hadamardMax n : ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast hl)
  have orth (k) : ∑ i, c i * bit (V i k) = 0 := by
    rw [← hzero k,det_succ_column _ j]
    apply Finset.sum_congr rfl
    intro i _
    have eq : ((binaryMatrix A).updateCol j (fun t => bit (V t k))).submatrix
        i.succAbove j.succAbove = (binaryMatrix A).submatrix i.succAbove j.succAbove := by
      ext p q; simp [Fin.succAbove_ne]
    rw [eq,updateCol_self]
    unfold c; ring
  have zero : ∑ i, c i * e i = 0 := by
    simp_rw [h,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,orth]
  let S := Finset.univ.filter fun i => c i ≠ 0
  have ne : S.Nonempty := by
    by_contra h'
    apply hn
    rw [det_succ_column _ j]
    apply Finset.sum_eq_zero
    intro i _
    have hc : c i = 0 := by by_contra he; exact h' ⟨i,by simp [S,he]⟩
    unfold c at hc
    linear_combination (binaryMatrix A) i j * hc
  let k := S.max' ne
  have hk : c k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have eq : (∑ i ∈ Finset.Iio k, c i * e i) + c k * e k = 0 := by
    rw [add_comm,← Finset.sum_insert (f := fun i => c i * e i) (by simp : k ∉ Finset.Iio k),← zero]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : c i = 0 := by
      by_contra he
      have hi' : i ≤ k := Finset.le_max' _ _ (show i ∈ S by simp [S,he])
      simp at hi; omega
    simp [this]
  have l := Finset.abs_sum_le_sum_abs (fun i => c i * e i) (Finset.Iio k)
  rw [eq_neg_of_add_eq_zero_left eq,abs_neg,abs_mul,abs_of_pos (pos k)] at l
  have u : ∑ i ∈ Finset.Iio k, |c i * e i| ≤
      (hadamardMax n : ℤ) * ∑ i ∈ Finset.Iio k, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_pos (pos i)]; exact mul_le_mul_of_nonneg_right (bound i) (pos i).le
  exact (not_lt_of_ge (le_mul_of_one_le_left (pos k).le (show 1 ≤ |c k| by have := abs_pos.mpr hk; omega)))
    (l.trans_lt (u.trans_lt (gap k)))

theorem supportCube_gap {n : ℕ} (P : ChainSlp (Multiplicative ℤ × Multiplicative ℤ))
    (e : Fin (n+1) → ℤ) (gap : ∀ k, (hadamardMax n : ℤ) * ∑ i ∈ Finset.Iio k, e i < e k)
    (pos : ∀ k, 0 < e k) (live : ∀ i, ∃ y, P.evalProof (Multiplicative.ofAdd (e i),y) ≠ 0) :
    n+2 ≤ P.proofSize := by
  choose y hy using live
  choose v hv using fun i => supportCube P _ (hy i)
  have t := hadamard_cramer_gap e gap pos (Matrix.of v)
    (fun i => (P.shifts.get i).1.toAdd) hv
  exact Nat.succ_le_of_lt (t.trans_lt P.shift_lt)

end Cube
end
end RhoFloor.Track59
