module

public import RhoFloor.AvoidPercolationFloor
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace RhoFloor.Track57
open BeamAvoidFloor AvoidPercolationFloor Finset Module
open scoped Matrix

abbrev Bit := ZMod 2
abbrev Word (ι : Type) := ι → Bit

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

section Polar
variable {U V : Type} [AddCommGroup U] [Module Bit U] [AddCommGroup V] [Module Bit V]

def linearOfAdd (f : U → V) (h : ∀ x y, f (x+y) = f x + f y) : U →ₗ[Bit] V :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := f
      map_add' := h
      map_zero' := by simpa using (h 0 0).symm }

theorem twice_zero (x : U) : x+x = 0 := by
  rw [← two_smul Bit, show (2 : Bit) = 0 by decide, zero_smul]

def polar (F : U → V) (x y : U) := F (x+y) - F x - F y

def Quadratic (F : U → V) : Prop :=
  F 0 = 0 ∧ ∀ x y z, polar F (x+y) z = polar F x z + polar F y z

omit [Module Bit U] [Module Bit V] in
theorem polar_symm (F : U → V) (x y : U) : polar F x y = polar F y x := by
  unfold polar
  rw [add_comm x y]
  abel

private theorem vanish_on_basis [Module.Finite Bit U] (g : U → Bit)
    (ha : ∀ x y, g (x+y) = g x + g y)
    (hb : ∀ i, g (finBasis Bit U i) = 0) (x : U) : g x = 0 := by
  have he : linearOfAdd g ha = 0 := (finBasis Bit U).ext fun i => hb i
  exact LinearMap.congr_fun he x

variable [Module.Finite Bit U] [Module.Finite Bit V]

omit [Module.Finite Bit V] in
theorem quadratic_kernel_step (F : U → V) (h : Quadratic F)
    (hc : (finrank Bit U).choose 2 < finrank Bit V) :
    ∃ φ : V →ₗ[Bit] Bit, φ ≠ 0 ∧ ∀ x y, φ (F (x+y)) = φ (F x) + φ (F y) := by
  let e := finBasis Bit U
  let f := fun p : upperPairs (finrank Bit U) => polar F (e p.val.1) (e p.val.2)
  have ht : Submodule.span Bit (Set.range f) < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    apply lt_of_le_of_lt (finrank_range_le_card f)
    simpa only [Fintype.card_coe, card_upperPairs] using hc
  obtain ⟨φ,hn,hφ⟩ := Submodule.exists_le_ker_of_lt_top _ ht
  have van (i j) (hij : i < j) : φ (polar F (e i) (e j)) = 0 :=
    hφ (Submodule.subset_span (Set.mem_range_self (f := f) ⟨(i,j), (mem_upperPairs _).mpr hij⟩))
  have all (x y) : φ (polar F x y) = 0 := by
    apply vanish_on_basis (fun u => φ (polar F u y)) (by intros; rw [h.2, map_add])
    intro i
    rw [polar_symm]
    apply vanish_on_basis (fun u => φ (polar F u (e i))) (by intros; rw [h.2, map_add])
    intro j
    rcases lt_trichotomy j i with l | rfl | l
    · exact van j i l
    · rw [polar, twice_zero, h.1, sub_sub, twice_zero, sub_zero, map_zero]
    · rw [polar_symm]; exact van i j l
  refine ⟨φ, hn, fun x y => ?_⟩
  simpa only [polar, map_sub, map_add, sub_sub, sub_eq_zero] using all x y

/-- Restrict both spaces to the homogeneous equation obtained from the polar form.
The two dimension inequalities are preserved independently. -/
theorem dense_peel (m : ℕ) (F : U → V) (h : Quadratic F) (hu : finrank Bit U = m)
    (hn : m < finrank Bit V) (hc : m.choose 2 < finrank Bit V) :
    ∃ y, ∀ x, F x ≠ y := by
  induction m using Nat.strong_induction_on generalizing U V with
  | ind m ih =>
    obtain ⟨φ, hp, ha⟩ := quadratic_kernel_step F h (by rwa [hu])
    let L := linearOfAdd (fun x => φ (F x)) ha
    by_cases hL : L = 0
    · obtain ⟨y,hy⟩ : ∃ y, φ y ≠ 0 := by
        by_contra! hh
        exact hp (LinearMap.ext hh)
      refine ⟨y, fun x hx => hy ?_⟩
      rw [← hx]
      exact LinearMap.congr_fun hL x
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hp
    let g : LinearMap.ker L → LinearMap.ker φ := fun x => ⟨F x.val, x.property⟩
    have hg : Quadratic g := by
      constructor
      · exact Subtype.ext h.1
      · intro x y z
        exact Subtype.ext (h.2 x.val y.val z.val)
    have hc' : (finrank Bit (LinearMap.ker L)).choose 2 < finrank Bit (LinearMap.ker φ) := by
      rw [← hu, ← h1, Nat.choose_succ_succ, Nat.choose_one_right] at hc
      change finrank Bit (LinearMap.ker L) + (finrank Bit (LinearMap.ker L)).choose 2 < finrank Bit V at hc
      by_cases hz : finrank Bit (LinearMap.ker L) = 0
      · rw [hz]; norm_num; omega
      · omega
    obtain ⟨y,hy⟩ := ih _ (by omega : finrank Bit (LinearMap.ker L) < m) g hg rfl
      (by omega) hc'
    refine ⟨y.val, fun x hx => ?_⟩
    have hmem : x ∈ LinearMap.ker L := by
      change φ (F x) = 0
      rw [hx]; exact y.property
    exact hy ⟨x,hmem⟩ (Subtype.ext hx)
end Polar

variable {m N t : ℕ}

theorem printer_quadratic (G : QuadPrinter m N) :
    Quadratic (fun x => G.eval x - G.constBit) := by
  let F := fun x => G.eval x - G.constBit
  have he (x y : Word (Fin m)) (i : Fin N) :
      polar F x y i = ∑ p ∈ upperPairs m,
        G.quad i p.1 p.2 * (x p.1 * y p.2 + y p.1 * x p.2) := by
    simp only [polar, F, Pi.sub_apply, QuadPrinter.eval, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
    simp only [← mul_assoc]
    abel
  constructor
  · ext i
    simp [QuadPrinter.eval]
  · intro x y z
    change polar F (x+y) z = polar F x z + polar F y z
    ext i
    rw [Pi.add_apply, he, he, he, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by simp only [Pi.add_apply]; ring

theorem denseQuadPrinter_peeling_avoid_choose2_succ (G : QuadPrinter m N)
    (stretch : m < N) (hc : m.choose 2 + 1 ≤ N) : ∃ y, G.Avoids y := by
  obtain ⟨y,h⟩ := dense_peel m _ (printer_quadratic G) (by simp)
    (by simpa using stretch) (by simpa using hc)
  exact ⟨y + G.constBit, fun x hx => h x (sub_eq_iff_eq_add.mpr hx)⟩

def identityTwo : QuadPrinter 2 2 :=
  ⟨0, fun i j => if i = j then 1 else 0, 0⟩

theorem dense_two_counterexample : Nat.choose 2 2 + 1 = 2 ∧ ∀ y, ¬identityTwo.Avoids y := by
  refine ⟨by decide, fun y h => h y ?_⟩
  ext i
  simp [identityTwo, QuadPrinter.eval, ite_mul]

def sharpSix : QuadPrinter 4 6 :=
  ⟨0, 0, fun i a b =>
    if (![ (0,1), (0,2), (0,3), (1,2), (1,3), (2,3) ] : Fin 6 → Fin 4 × Fin 4) i =
      (a,b) then 1 else 0⟩

theorem sharpSix_no_kernel :
    LinearMap.ker sharpSix.quadMap = ⊥ ∧
    ∀ (v : Word (Fin 6)) (c : Bit), (∀ x, c + ∑ i, v i * sharpSix.eval x i = 0) →
      c = 0 ∧ v = 0 := by
  have v0 (v : Word (Fin 6)) (hv : sharpSix.quadMap v = 0) : v = 0 := by
    funext i
    fin_cases i
    all_goals
      first
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(0,1), by decide⟩)
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(0,2), by decide⟩)
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(0,3), by decide⟩)
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(1,2), by decide⟩)
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(1,3), by decide⟩)
      | exact (by simpa [QuadPrinter.quadMap, sharpSix, Fin.sum_univ_succ] using
          congrFun hv ⟨(2,3), by decide⟩)
  refine ⟨LinearMap.ker_eq_bot'.mpr v0, fun v c h => ?_⟩
  have hc : c = 0 := by simpa [QuadPrinter.eval, sharpSix] using h 0
  refine ⟨hc,v0 v ?_⟩
  funext p
  obtain ⟨⟨a,b⟩,hp⟩ := p
  have hab : a < b := (mem_upperPairs _).mp hp
  let x : Word (Fin 4) := fun j => if j = a ∨ j = b then 1 else 0
  have he (i : Fin 6) : sharpSix.eval x i = sharpSix.quad i a b := by
    have s : sharpSix.constBit i = 0 := rfl
    have l : ∀ j, sharpSix.lin i j = 0 := fun _ => rfl
    simp only [QuadPrinter.eval, s, l, zero_mul, sum_const_zero, zero_add]
    rw [sum_eq_single_of_mem (a,b) hp]
    · simp [x]
    intro q hq hn
    have lt := (mem_upperPairs q).mp hq
    simp only [x, mul_ite, mul_one, mul_zero]
    split_ifs <;> first | simp | exfalso; apply hn; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  change (∑ i, v i * sharpSix.quad i a b) = 0
  simpa only [hc, zero_add, he] using h x

/-! Two-local peeling. The affine case permits any number of surviving inputs. -/

variable {I J : Type}

def IsAffineBit (f : Word I → Bit) :=
  ∃ (L : Word I →ₗ[Bit] Bit) (c : Bit), ∀ x, f x = L x + c

def TwoLocal (G : Word I → Word J) :=
  ∀ i, IsAffineBit (fun x => G x i) ∨
    ∃ a b : I, a ≠ b ∧ ∃ f : Bit → Bit → Bit, ∀ x, G x i = f (x a) (x b)

private theorem binary_table (f : Bit → Bit → Bit) :
    (∃ a b c, ∀ x y, f x y = a*x + b*y + c) ∨
    ∃ z u v, ∀ x y, f x y = z → x = u ∧ y = v := by
  let tab (a b c d x y : Bit) := if x = 0 then (if y = 0 then a else b)
    else (if y = 0 then c else d)
  have ht : ∀ a b c d : Bit,
      (∃ i j k : Bit, ∀ x y, tab a b c d x y = i*x + j*y + k) ∨
      ∃ z u v, ∀ x y, tab a b c d x y = z → x = u ∧ y = v := by
    unfold tab
    decide
  have he : tab (f 0 0) (f 0 1) (f 1 0) (f 1 1) = f := by
    funext x y
    rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> simp [tab]
  simpa only [he] using ht (f 0 0) (f 0 1) (f 1 0) (f 1 1)

private theorem unary_affine (a : I) (g : Bit → Bit) :
    IsAffineBit (fun x : Word I => g (x a)) := by
  refine ⟨(g 1 - g 0) • LinearMap.proj a, g 0, fun x => ?_⟩
  change g (x a) = (g 1 - g 0) * x a + g 0
  rcases bit_cases (x a) with h|h <;> simp [h]

private theorem affine_end [Fintype I] [Fintype J] (G : Word I → Word J)
    (h : ∀ i, IsAffineBit (fun x => G x i)) (hn : Fintype.card I < Fintype.card J) :
    ∃ y, ∀ x, G x ≠ y := by
  choose L c he using h
  let A := LinearMap.pi L
  have hs : ¬ Function.Surjective A := by
    intro hs
    have hle := LinearMap.finrank_le_finrank_of_surjective hs
    simp only [Word, Module.finrank_pi] at hle
    omega
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨y,hy⟩ := hs
  refine ⟨y + c, fun x hx => hy x ?_⟩
  funext i
  exact add_right_cancel ((he i x).symm.trans (congrFun hx i))

private theorem force_pair {G : Word I → Word J} (h : TwoLocal G) (i : J)
    (hn : ¬IsAffineBit (fun x => G x i)) :
    ∃ (a b : I) (z u v : Bit), a ≠ b ∧ ∀ x, G x i = z → x a = u ∧ x b = v := by
  obtain ⟨a,b,hab,f,hf⟩ := (h i).resolve_left hn
  rcases binary_table f with ⟨l,r,c,he⟩|⟨z,u,v,he⟩
  · exact (hn ⟨l • LinearMap.proj a + r • LinearMap.proj b, c,
      fun x => (hf x).trans (he _ _)⟩).elim
  · exact ⟨a,b,z,u,v,hab,fun x hx => he _ _ ((hf x).symm.trans hx)⟩

private def fixPair [DecidableEq I] (a b : I) (u v : Bit)
    (x : Word {j : I // j ≠ a ∧ j ≠ b}) : Word I := fun j =>
  if h : j ≠ a ∧ j ≠ b then x ⟨j,h⟩ else if j = a then u else v

private theorem fix_local [DecidableEq I] (G : Word I → Word J) (h : TwoLocal G)
    (a b : I) (u v : Bit) (i : J) :
    TwoLocal (fun x (j : {k : J // k ≠ i}) => G (fixPair a b u v x) j) := by
  intro j
  let U := {k : I // k ≠ a ∧ k ≠ b}
  let F := fixPair a b u v
  rcases h j with ⟨L,c,he⟩|⟨k,l,hkl,f,he⟩
  · left
    have hadd (x y : Word U) : F (x+y) - F 0 = F x - F 0 + (F y - F 0) := by
      funext k
      by_cases hk : k ≠ a ∧ k ≠ b <;> simp [F, fixPair, hk]
    refine ⟨L.comp (linearOfAdd (fun x : Word U => F x - F 0) hadd), L (F 0) + c, fun x => ?_⟩
    change G (F x) j.val = L (F x - F 0) + (L (F 0) + c)
    dsimp only at he; rw [he, map_sub]; abel
  · simp only [he, fixPair]
    by_cases hk : k ≠ a ∧ k ≠ b <;> by_cases hl : l ≠ a ∧ l ≠ b
    · simp only [dite_eq_left hk, dite_eq_left hl]
      exact Or.inr ⟨⟨k,hk⟩,⟨l,hl⟩,fun hh => hkl (congrArg Subtype.val hh),f,fun _ => rfl⟩
    · simp only [dite_eq_left hk, dite_eq_right hl]
      exact Or.inl (unary_affine (I := U) ⟨k,hk⟩ (fun z => f z _))
    · simp only [dite_eq_right hk, dite_eq_left hl]
      exact Or.inl (unary_affine (I := U) ⟨l,hl⟩ (fun z => f _ z))
    · simp only [dite_eq_right hk, dite_eq_right hl]
      exact Or.inl ⟨0, f _ _, fun _ => (zero_add _).symm⟩

theorem nc02_peeling_avoid [Fintype I] [Fintype J] (G : Word I → Word J)
    (h : TwoLocal G) (hn : Fintype.card I < Fintype.card J) :
    ∃ y, ∀ x, G x ≠ y := by
  classical
  generalize hm : Fintype.card I = m
  induction m using Nat.strong_induction_on generalizing I J with
  | ind m ih =>
    by_cases ha : ∀ i, IsAffineBit (fun x => G x i)
    · exact affine_end G ha hn
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    obtain ⟨a,b,z,u,v,hab,hf⟩ := force_pair h i hi
    have hc : Fintype.card {j : I // j ≠ a ∧ j ≠ b} + 2 = m := by
      have hp : Fintype.card {j : I // j ≠ a ∧ j ≠ b} = #({a,b} : Finset I)ᶜ := by
        rw [Fintype.card_subtype]; congr 1; ext; simp
      have he := card_le_univ ({a,b} : Finset I)
      rw [hp,card_compl,card_pair hab]
      rw [card_pair hab] at he
      omega
    have hd : Fintype.card {j : J // j ≠ i} = Fintype.card J - 1 := by simp
    obtain ⟨y,hy⟩ := ih _ (by omega : Fintype.card {j : I // j ≠ a ∧ j ≠ b} < m)
      _ (fix_local G h a b u v i) (by omega) rfl
    refine ⟨fun j => if hji : j ≠ i then y ⟨j,hji⟩ else z, fun x hx => ?_⟩
    obtain ⟨hu,hv⟩ := hf x (by simpa using congrFun hx i)
    apply hy (fun j => x j.val)
    have he : fixPair a b u v (fun j => x j.val) = x := by
      funext k
      by_cases hka : k = a
      · subst k; simp [fixPair, hu]
      by_cases hkb : k = b
      · subst k; simp [fixPair, hv, hab.symm]
      simp [fixPair,hka,hkb]
    funext j
    simp only [he, hx, dite_eq_left j.property]

/-! Deterministic maximum degree on the uncovered multigraph. -/
section Greedy

variable (a b : Fin N → Fin m)

def missed (S : Finset (Fin m)) := univ.filter fun i => a i ∉ S ∧ b i ∉ S

def gain (S : Finset (Fin m)) (v : Fin m) :=
  #((missed a b S).filter fun i => a i = v ∨ b i = v)

def greedy (a b : Fin N → Fin m) : ℕ → Finset (Fin m)
  | 0 => ∅
  | j+1 =>
    let S := greedy a b j
    let V := Sᶜ.filter fun v => ∀ w ∈ Sᶜ, gain a b S w ≤ gain a b S v
    if h : V.Nonempty then insert (V.min' h) S else S

theorem handshake (hd : ∀ i, a i ≠ b i) (S : Finset (Fin m)) :
    ∑ v ∈ Sᶜ, gain a b S v = 2 * #(missed a b S) := by
  unfold gain
  have he (v : Fin m) : #((missed a b S).filter fun i => a i = v ∨ b i = v) =
      ∑ i ∈ missed a b S, if a i = v ∨ b i = v then 1 else 0 := by rw [sum_boole, Nat.cast_id]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ missed a b S, 2 := by
      refine sum_congr rfl fun i hi => ?_
      have h := (mem_filter.mp hi).2
      have he : Sᶜ.filter (fun v => a i = v ∨ b i = v) = {a i,b i} := by
        ext v
        simp only [mem_filter, mem_compl, mem_insert, mem_singleton]
        grind
      rw [sum_boole, he, card_pair (hd i), Nat.cast_id]
    _ = _ := by simp [mul_comm]

private theorem greedy_step (hd : ∀ i, a i ≠ b i) (j : ℕ) (hj : j+1 < m)
    (hs : #(greedy a b j) = j) :
    #(greedy a b (j+1)) = j+1 ∧
    (m-j) * #(missed a b (greedy a b (j+1))) ≤ (m-j-2) * #(missed a b (greedy a b j)) := by
  let S := greedy a b j
  let V := Sᶜ.filter fun v => ∀ w ∈ Sᶜ, gain a b S w ≤ gain a b S v
  have hc : #Sᶜ = m-j := by rw [card_compl, Fintype.card_fin, hs]
  have ne : V.Nonempty := by
    obtain ⟨v,hv,hm⟩ := exists_max_image Sᶜ (gain a b S) (card_pos.mp (by omega))
    exact ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩
  let v := V.min' ne
  have hmax := mem_filter.mp (show v ∈ V from min'_mem V ne)
  have hv := mem_compl.mp hmax.1
  have he : greedy a b (j+1) = insert v S := by
    rw [greedy]
    exact dite_eq_left ne
  rw [he,card_insert_of_notMem hv,hs]
  refine ⟨rfl,?_⟩
  have h1 : 2 * #(missed a b S) ≤ (m-j) * gain a b S v := by
    rw [← handshake a b hd S, ← hc, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hmax.2
  have h2 : gain a b S v + #(missed a b (insert v S)) = #(missed a b S) := by
    have hx : missed a b (insert v S) =
        (missed a b S).filter (fun i => ¬(a i = v ∨ b i = v)) := by
      ext; simp only [missed, mem_filter, mem_univ, mem_insert]; tauto
    rw [hx]; exact card_filter_add_card_filter_not _
  change _ ≤ _ * #(missed a b S)
  nlinarith [congrArg (fun n => (m-j)*n) h2,
    congrArg (fun n => n * #(missed a b S)) (Nat.sub_add_cancel (by omega : 2 ≤ m-j))]

theorem greedy_uncovered (hd : ∀ i, a i ≠ b i) (ht : t < m) :
    #(greedy a b t) = t ∧
    m*(m-1) * #(missed a b (greedy a b t)) ≤ (m-t)*(m-t-1)*N := by
  induction t with
  | zero => simp [greedy,missed]
  | succ j ih =>
    obtain ⟨hs,hu⟩ := ih (by omega)
    obtain ⟨hc,hs'⟩ := greedy_step a b hd j ht hs
    refine ⟨hc, Nat.le_of_mul_le_mul_left ?_ (show 0 < m-j by omega)⟩
    have h := Nat.mul_le_mul_left (m*(m-1)) hs'
    have h' := Nat.mul_le_mul_left (m-j-2) hu
    rw [show m-(j+1) = m-j-1 by omega, show m-j-1-1 = m-j-2 by omega]
    linarith

theorem greedy_vertex_cover_telescoping_nat (hd : ∀ i, a i ≠ b i) (ht : t < m) :
    N * (t * (2*m-t-1)) ≤ #((missed a b (greedy a b t))ᶜ) * (m*(m-1)) := by
  have hu := (greedy_uncovered a b hd ht).2
  let u := #(missed a b (greedy a b t))
  have h : u ≤ N := by simpa using card_le_univ (missed a b (greedy a b t))
  have he : t*(2*m-t-1) + (m-t)*(m-t-1) = m*(m-1) := by
    have h1 := Nat.sub_add_cancel (show t ≤ m by omega)
    have h2 : 2*m-t-1 = m+(m-t-1) := by omega
    rw [h2, mul_add, add_assoc, ← add_mul, Nat.add_sub_of_le (show t ≤ m by omega), mul_comm t, ← mul_add]
    congr 1; omega
  rw [card_compl, Fintype.card_fin]
  change _ ≤ (N-u)*_
  linarith [congrArg (fun z => N*z) he,
    congrArg (fun z => z*(m*(m-1))) (Nat.sub_add_cancel h)]

end Greedy

/-! Slice counts on an arbitrary set of fixed output coordinates. -/
section Slices
variable [Fintype I] [DecidableEq I] [Fintype J]

def affineImage (L : Word I →ₗ[Bit] Word J) (b : Word J) : Finset (Word J) := by
  exact univ.image fun x => L x + b

theorem mem_affineImage {L : Word I →ₗ[Bit] Word J} {b y : Word J} :
    y ∈ affineImage L b ↔ ∃ x, L x + b = y := by
  classical
  simp [affineImage]

def cut (S : Finset J) : Word J →ₗ[Bit] Word S :=
  LinearMap.pi fun i => LinearMap.proj i.val

def slice (A : Finset (Word J)) (S : Finset J) (y : Word J) : Finset (Word J) := by
  classical
  exact A.filter fun z => cut S z = cut S y

omit [Fintype J] in
theorem mem_slice {A : Finset (Word J)} {S : Finset J} {y z : Word J} :
    z ∈ slice A S y ↔ z ∈ A ∧ ∀ i ∈ S, z i = y i := by
  classical
  rw [slice,mem_filter]
  exact and_congr_right fun _ => ⟨fun h i hi => congrFun h ⟨i,hi⟩,
    fun h => funext fun i => h i i.property⟩

theorem affine_slice_card_eq_two_pow_rank_diff (L : Word I →ₗ[Bit] Word J)
    (b : Word J) (S : Finset J) (y : Word J)
    (ok : (slice (affineImage L b) S y).Nonempty) :
    #(slice (affineImage L b) S y) =
      2 ^ (finrank Bit (LinearMap.range L) - finrank Bit (LinearMap.range ((cut S).comp L))) := by
  classical
  let A := slice (affineImage L b) S y
  obtain ⟨z,hz⟩ := ok
  obtain ⟨hza,hzc⟩ := mem_filter.mp hz
  obtain ⟨x,hx⟩ := mem_affineImage.mp hza
  let P := (cut S).comp (LinearMap.range L).subtype
  have he : LinearMap.range P = LinearMap.range ((cut S).comp L) := by
    ext w
    constructor
    · rintro ⟨⟨v,⟨t,rfl⟩⟩,rfl⟩
      exact ⟨t,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨L.rangeRestrict v,rfl⟩
  let g (u : A) : LinearMap.ker P := by
    have h := mem_filter.mp u.property
    refine ⟨⟨u.val - z, ?_⟩,?_⟩
    · obtain ⟨v,hv⟩ := mem_affineImage.mp h.1
      exact ⟨v - x, by rw [map_sub, ← hv, ← hx, add_sub_add_right_eq_sub]⟩
    change cut S (u.val - z) = 0
    rw [map_sub,h.2,hzc,sub_self]
  have hg : Function.Bijective g := by
    constructor
    · intro u v h
      exact Subtype.ext (sub_left_inj.mp (show u.val - z = v.val - z from
        congrArg (fun w : LinearMap.ker P => w.val.val) h))
    · intro w
      have hw : w.val.val + z ∈ A := by
        refine mem_filter.mpr ⟨mem_affineImage.mpr ?_,?_⟩
        · obtain ⟨v,hv⟩ := w.val.property
          exact ⟨v+x, by rw [map_add,hv,← hx,add_assoc]⟩
        · have he' : cut S w.val.val = 0 := w.property
          rw [map_add,he',zero_add,hzc]
      exact ⟨⟨_,hw⟩,Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))⟩
  have hdim := P.finrank_range_add_finrank_ker
  rw [he] at hdim
  change #A = _
  rw [← Fintype.card_coe A, Fintype.card_congr (Equiv.ofBijective g hg),
    Module.card_eq_pow_finrank (K := Bit), show Fintype.card Bit = 2 from ZMod.card 2]
  congr 1; omega

theorem affine_image_card (L : Word I →ₗ[Bit] Word J) (b : Word J) :
    #(affineImage L b) = 2 ^ finrank Bit (LinearMap.range L) := by
  classical
  have he : slice (affineImage L b) ∅ 0 = affineImage L b := by ext; simp [mem_slice]
  have hp : ((cut (∅ : Finset J)).comp L) = 0 := by ext x i; exact (notMem_empty _ i.property).elim
  have h := affine_slice_card_eq_two_pow_rank_diff L b ∅ 0
    (by rw [he]; exact ⟨_,mem_affineImage.mpr ⟨0,rfl⟩⟩)
  have h0 : finrank Bit (LinearMap.range ((cut (∅ : Finset J)).comp L)) = 0 := by
    rw [hp, LinearMap.range_zero, finrank_bot]
  rw [he, h0, Nat.sub_zero] at h; exact h

variable {T : Type} [Fintype T]

def potential (A : T → Finset (Word J)) (S : Finset J) (y : Word J) :=
  ∑ i, #(slice (A i) S y)

variable [LinearOrder J]

omit [Fintype J] in
theorem potential_split (A : T → Finset (Word J)) (S : Finset J) (y : Word J)
    (v : J) (hv : v ∉ S) :
    potential A (insert v S) (Function.update y v 0) +
    potential A (insert v S) (Function.update y v 1) = potential A S y := by
  unfold potential
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (b : Bit) : slice (A i) (insert v S) (Function.update y v b) =
      (slice (A i) S y).filter fun z => z v = b := by
    ext z
    rw [mem_filter,mem_slice,mem_slice]
    simp only [forall_mem_insert, Function.update_self]
    have hh (j) (hj : j ∈ S) : Function.update y v b j = y j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    exact ⟨fun h => ⟨⟨h.1,fun j hj => (h.2.2 j hj).trans (hh j hj)⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,fun j hj => (h.1.2 j hj).trans (hh j hj).symm⟩⟩
  have hb (z : Word J) : z v = 1 ↔ ¬ z v = 0 := by rcases bit_cases (z v) with h|h <;> simp [h]
  rw [he, he]
  simp_rw [hb]
  exact card_filter_add_card_filter_not _

/-- Zero is tried first. Only a comparison of natural numbers determines the bit. -/
def chooseBits (A : T → Finset (Word J)) : ℕ → Finset J → Word J → Word J
  | 0, _, y => y
  | l+1, S, y =>
    if h : Sᶜ.Nonempty then
      let v := Sᶜ.min' h
      let U := insert v S
      let z := Function.update y v 0
      chooseBits A l U (if potential A U z < 2^l then z else Function.update y v 1)
    else y

theorem chooseBits_sound (A : T → Finset (Word J)) (l : ℕ) (S : Finset J)
    (y : Word J) (hc : #Sᶜ = l) (h : potential A S y < 2^l) :
    ∀ i, chooseBits A l S y ∉ A i := by
  induction l generalizing S y with
  | zero =>
    intro i hi
    have hh : y ∈ slice (A i) S y := mem_slice.mpr ⟨hi,fun _ _ => rfl⟩
    have hl := single_le_sum (f := fun j => #(slice (A j) S y)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold potential at h
    have := card_pos.mpr ⟨y,hh⟩
    omega
  | succ l ih =>
    have hn : Sᶜ.Nonempty := card_pos.mp (by omega)
    let v := Sᶜ.min' hn
    have hv : v ∉ S := mem_compl.mp (min'_mem _ _)
    have he : #(insert v S)ᶜ = l := by
      rw [card_compl,card_insert_of_notMem hv]
      rw [card_compl] at hc
      omega
    rw [chooseBits,dite_eq_left hn]
    apply ih _ _ he
    have ht := potential_split A S y v hv
    rw [pow_succ] at h
    unfold v at *
    split <;> omega

def unionTarget (A : T → Finset (Word J)) : Word J := chooseBits A (Fintype.card J) ∅ 0

theorem pure_nat_cond_exp_affine_union_avoid (L : T → Word I →ₗ[Bit] Word J)
    (b : T → Word J) (h : ∑ i, 2 ^ finrank Bit (LinearMap.range (L i)) < 2 ^ Fintype.card J) :
    ∀ i x, L i x + b i ≠ unionTarget (fun j => affineImage (L j) (b j)) := by
  let A (j) := affineImage (L j) (b j)
  have he (i) : slice (A i) ∅ 0 = A i := by ext; simp [mem_slice]
  have hp : potential A ∅ 0 < 2 ^ Fintype.card J := by
    unfold potential
    simp_rw [he,A,affine_image_card]; exact h
  intro i x hx
  exact chooseBits_sound A _ ∅ 0 (by simp) hp i (mem_affineImage.mpr ⟨x,hx⟩)
end Slices

/-! A distinguished edge per output, with an arbitrary affine summand. -/

def SingleAndQuadPrinter (G : QuadPrinter m N) (a b : Fin N → Fin m) : Prop :=
  (∀ i, a i ≠ b i) ∧ ∀ i, IsAffineBit (fun x => G.eval x i - x (a i)*x (b i))

def assemble {S : Finset (Fin m)} (u : Word S) (v : Word ↥(Sᶜ)) : Word (Fin m) :=
  fun i => if h : i ∈ S then u ⟨i,h⟩ else v ⟨i,mem_compl.mpr h⟩

def branch (G : QuadPrinter m N) (a b : Fin N → Fin m) (S : Finset (Fin m)) (u : Word S)
    (v : Word ↥(Sᶜ)) : Word ↥((missed a b S)ᶜ) := fun i => G.eval (assemble u v) i.val

variable {G : QuadPrinter m N} {a b : Fin N → Fin m}

theorem branch_linear (h : SingleAndQuadPrinter G a b) (S : Finset (Fin m)) (u : Word S) :
    ∀ x y, branch G a b S u (x+y) - branch G a b S u 0 =
    (branch G a b S u x - branch G a b S u 0) + (branch G a b S u y - branch G a b S u 0) := by
  intro x y
  funext i
  have hit : a i ∈ S ∨ b i ∈ S := by
    have hh := mem_compl.mp i.property
    simp only [missed, mem_filter, mem_univ, true_and] at hh
    tauto
  have hu : assemble u (x+y) - assemble u 0 = (assemble u x - assemble u 0) +
      (assemble u y - assemble u 0) := by
    funext j
    by_cases hj : j ∈ S <;> simp [assemble,hj]
  obtain ⟨L,c,he⟩ := h.2 i
  have he' (z : Word ↥(Sᶜ)) : branch G a b S u z i =
      L (assemble u z) + c + assemble u z (a i) * assemble u z (b i) :=
    sub_eq_iff_eq_add.mp (he _)
  have hl := congrArg L hu
  simp only [map_add,map_sub] at hl
  simp only [Pi.sub_apply,Pi.add_apply,he']
  have hp (j : Fin m) := congrFun hu j
  simp only [Pi.sub_apply,Pi.add_apply] at hp
  rcases hit with ha|hb
  · have f (z : Word ↥(Sᶜ)) : assemble u z (a i) = u ⟨_,ha⟩ := dite_eq_left ha
    simp only [f]
    linear_combination hl + u ⟨_,ha⟩ * hp (b i)
  · have f (z : Word ↥(Sᶜ)) : assemble u z (b i) = u ⟨_,hb⟩ := dite_eq_left hb
    simp only [f]
    linear_combination hl + u ⟨_,hb⟩ * hp (a i)

def branchMap (h : SingleAndQuadPrinter G a b) (S : Finset (Fin m)) (u : Word S) :=
  linearOfAdd (fun z => branch G a b S u z - branch G a b S u 0) (branch_linear h S u)

def avoidSingleAndLinearizationUnion (h : SingleAndQuadPrinter G a b) (t : ℕ) : Word (Fin N) :=
  let S := greedy a b t
  let y := unionTarget (fun u => affineImage (branchMap h S u) (branch G a b S u 0))
  fun i => if hi : i ∈ (missed a b S)ᶜ then y ⟨i,hi⟩ else 0

theorem singleAndQuadPrinter_subquad_whitebox_avoid (h : SingleAndQuadPrinter G a b)
    (ht : t < m) (threshold : m*m*(m-1) < N * (t*(2*m-t-1))) :
    G.Avoids (avoidSingleAndLinearizationUnion h t) := by
  let S := greedy a b t
  let E := (missed a b S)ᶜ
  have hs : #S = t := (greedy_uncovered a b h.1 ht).1
  have he : m < #E := by
    have h1 := threshold.trans_le (greedy_vertex_cover_telescoping_nat a b h.1 ht)
    rw [mul_assoc] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hc : ∑ u, 2 ^ finrank Bit (LinearMap.range (branchMap h S u)) < 2 ^ Fintype.card E := by
    calc
      _ ≤ ∑ _ : Word S, 2^(m-t) := by
        apply sum_le_sum
        intro u _
        apply Nat.pow_le_pow_right (by decide)
        have hh := (branchMap h S u).finrank_range_le
        simpa only [Word, finrank_pi, Fintype.card_coe, card_compl, Fintype.card_fin, hs] using hh
      _ = 2^m := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_coe, hs,
          show Fintype.card Bit = 2 from ZMod.card _, ← pow_add, Nat.add_sub_of_le ht.le]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by rwa [Fintype.card_coe])
  intro x hx
  let u : Word S := fun i => x i
  let v : Word ↥(Sᶜ) := fun i => x i
  have hv : assemble u v = x := by funext i; unfold assemble; split <;> rfl
  apply pure_nat_cond_exp_affine_union_avoid (branchMap h S) (fun j => branch G a b S j 0) hc u v
  change branch G a b S u v - _ + _ = _
  rw [sub_add_cancel]
  funext i
  change G.eval (assemble u v) i.val = _
  rw [hv,hx]
  exact dite_eq_left i.property

theorem goldreich_singleAnd {Δ : ℕ} (s : Goldreich4Spec m N Δ) :
    SingleAndQuadPrinter s.toPrinter s.b s.c := by
  refine ⟨fun i => (s.hDistinct i).2.2.2.2.2, fun i =>
    ⟨(LinearMap.proj (s.a₁ i) : Word (Fin m) →ₗ[Bit] Bit) + LinearMap.proj (s.a₂ i), s.constBit i, fun x => ?_⟩⟩
  change s.toPrinter.eval x i - _ = x (s.a₁ i) + x (s.a₂ i) + s.constBit i
  rw [s.eval_eq]
  abel

theorem goldreich4_subquad_whitebox_avoid {Δ : ℕ} (s : Goldreich4Spec m N Δ)
    (ht : t < m) (threshold : m*m*(m-1) < N * (t*(2*m-t-1))) :
    s.toPrinter.Avoids (avoidSingleAndLinearizationUnion (goldreich_singleAnd s) t) :=
  singleAndQuadPrinter_subquad_whitebox_avoid (goldreich_singleAnd s) ht threshold

def maj3 (x : Word (Fin 3)) : Bit := x 0*x 1 + x 0*x 2 + x 1*x 2

theorem maj3_no_one_variable_linearizer (i : Fin 3) (b : Bit) :
    ¬ IsAffineBit (fun x => maj3 (Function.update x i b)) := by
  rintro ⟨L,c,h⟩
  let x : Word (Fin 3) := fun j => if j = i+1 then 1 else 0
  let y : Word (Fin 3) := fun j => if j = i+2 then 1 else 0
  have hh : maj3 (Function.update (x+y) i b) + maj3 (Function.update 0 i b) =
      maj3 (Function.update x i b) + maj3 (Function.update y i b) := by
    dsimp only at h
    rw [h,h,h,h,map_add,map_zero]; abel
  rcases bit_cases b with rfl|rfl <;> fin_cases i <;> revert hh <;> decide


open scoped Classical in
theorem affine_slice_by_rank [Fintype I] [DecidableEq I] [Fintype J]
    (L : Word I →ₗ[Bit] Word J) (b : Word J) (S : Finset J) (y : Word J) :
    let P := (cut S).comp L
    #(slice (affineImage L b) S y) =
      if cut S (y-b) ∈ LinearMap.range P then
        2^(finrank Bit (LinearMap.range L) - finrank Bit (LinearMap.range P)) else 0 := by
  classical
  intro P
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    apply affine_slice_card_eq_two_pow_rank_diff
    refine ⟨L x + b, mem_filter.mpr ⟨mem_affineImage.mpr ⟨x,rfl⟩,?_⟩⟩
    change cut S (L x) = cut S (y-b) at hx
    rw [map_add,hx,map_sub,sub_add_cancel]
  · rename_i h
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨z,hz⟩
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨x,rfl⟩ := mem_affineImage.mp hz1
    apply h
    refine ⟨x,?_⟩
    change cut S (L x) = cut S (y-b)
    rw [map_sub,← hz2,map_add,add_sub_cancel_right]

theorem dense_exact_threshold (hm : 3 ≤ m) (G : QuadPrinter m (m.choose 2 + 1)) :
    ∃ y, G.Avoids y := by
  apply denseQuadPrinter_peeling_avoid_choose2_succ G _ le_rfl
  rw [Nat.choose_two_right]
  have h : 2*m ≤ m*(m-1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  omega

theorem nc02_exact_threshold (G : Word (Fin m) → Word (Fin (m+1))) (h : TwoLocal G) :
    ∃ y, ∀ x, G x ≠ y := nc02_peeling_avoid G h (by simp)

end RhoFloor.Track57
