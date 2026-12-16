module
public import RhoFloor.Frontier.Track102Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Module

variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

def Star (r : ℕ) (f : V → Bit) : Prop :=
  ∀ v : V, v ≠ 0 → ∀ (x : V) (W : Submodule Bit V), r ≤ finrank Bit W →
    ∀ (L : Dual Bit V) (c : Bit), ∃ u ∈ W, derivBit f v (x+u) ≠ L u + c

theorem cut_bound (U W : Submodule Bit V) :
    finrank Bit U + finrank Bit W ≤ finrank Bit V + finrank Bit ↥(U ⊓ W) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem kernel_cut {E : Type} [AddCommGroup E] [Module Bit E] [FiniteDimensional Bit E]
    (W : Submodule Bit V) (A : V →ₗ[Bit] E) :
    finrank Bit W ≤ finrank Bit ↥(W ⊓ A.ker) + finrank Bit E := by
  have h := cut_bound W A.ker
  have g := A.finrank_range_add_finrank_ker
  have b := A.range.finrank_le
  omega

omit [FiniteDimensional Bit V] in
theorem quad_change {E : Type} [AddCommGroup E] [Module Bit E]
    (Q : V → E) (hq : Quad Q) (x v : V) :
    ∃ A : V →ₗ[Bit] E, ∀ u, Q (x+u+v) - Q (x+u) = A u + (Q (x+v) - Q x) := by
  obtain ⟨B,hB⟩ := hq
  refine ⟨B.flip v,fun u => ?_⟩
  have h := hB (x+u) v
  rw [map_add,LinearMap.add_apply,← hB x v] at h
  change _ = B u v + _
  rw [← sub_eq_zero]
  convert sub_eq_zero.mpr h using 1
  abel

theorem collision_cut {E : Type} [AddCommGroup E] [Module Bit E] [FiniteDimensional Bit E]
    (Q : V → E) (hq : Quad Q) (x v : V) (eq : Q (x+v) = Q x)
    (W : Submodule Bit V) (hv : v ∈ W) :
    ∃ U : Submodule Bit V, U ≤ W ∧ v ∈ U ∧ finrank Bit W ≤ finrank Bit U + finrank Bit E ∧
      ∀ u ∈ W, (u ∈ U ↔ Q (x+u+v) = Q (x+u)) := by
  obtain ⟨A,hA⟩ := quad_change Q hq x v
  have test (u : V) : u ∈ A.ker ↔ Q (x+u+v) = Q (x+u) := by
    rw [LinearMap.mem_ker,← sub_eq_zero (a := Q _),hA,eq,sub_self,add_zero]
  refine ⟨W ⊓ A.ker,inf_le_left,⟨hv,(test v).mpr ?_⟩,kernel_cut W A,?_⟩
  · rw [add_assoc,ZModModule.add_self,add_zero,eq]
  exact fun u hu => ⟨fun h => (test u).mp h.2,fun h => ⟨hu,(test u).mpr h⟩⟩

theorem quadratic_lookup [Fintype V] {k : ℕ} (Q : V → Cube k) (q f : V → Bit)
    (T : Cube k → Bit) (listQ : Quad Q) (localQ : Quad q)
    (lookup : ∀ x, f x = q x + T (Q x)) (few : k < finrank Bit V) :
    ∃ (x v : V) (W : Submodule Bit V) (L : Dual Bit V) (c : Bit), v ≠ 0 ∧ v ∈ W ∧
      finrank Bit V ≤ finrank Bit W + k ∧
      (∀ u, u ∈ W ↔ Q (x+u+v) = Q (x+u)) ∧
      ∀ u ∈ W, derivBit f v (x+u) = derivBit q v (x+u) ∧ derivBit q v (x+u) = L u + c := by
  have small : Fintype.card (Cube k) < Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := Bit) (V := V)]
    simp only [Cube,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) few
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Q small
  let v := y-x
  obtain ⟨W,_,hv,dim,hw⟩ := collision_cut Q listQ x v
    (by simpa [v] using eq.symm) ⊤ Submodule.mem_top
  obtain ⟨L,hL⟩ := quad_change q localQ x v
  refine ⟨x,v,W,L,q (x+v)-q x,sub_ne_zero.mpr ne.symm,hv,by simpa [Cube] using dim,
    fun u => hw u Submodule.mem_top,fun u hu => ⟨?_,hL u⟩⟩
  simp only [derivBit,lookup,(hw u Submodule.mem_top).mp hu,add_sub_add_right_eq_sub]

theorem star_price [Fintype V] {k r : ℕ} (Q : V → Cube k) (q f : V → Bit)
    (T : Cube k → Bit) (listQ : Quad Q) (localQ : Quad q)
    (lookup : ∀ x, f x = q x + T (Q x)) (hr : 0 < r) (star : Star r f) :
    finrank Bit V < k+r := by
  by_contra! h
  obtain ⟨x,v,W,L,c,ne,_,dim,_,aff⟩ := quadratic_lookup Q q f T listQ localQ lookup (by omega)
  obtain ⟨u,hu,no⟩ := star v ne x W (by omega) L c
  exact no ((aff u hu).1.trans (aff u hu).2)

omit [FiniteDimensional Bit V] in
theorem line_cases {W : Submodule Bit V} {v z : V}
    (hz : z ∈ W ⊔ Submodule.span Bit {v}) : z ∈ W ∨ ∃ u ∈ W, z = u+v := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a with rfl | rfl
  · left; simpa using hu
  · right; exact ⟨u,hu,by simp⟩

/-- Impose all j·q polar constraints at once by restricting the second argument. -/
theorem polar_growth {q : ℕ} (Q : V → Cube q) (hq : Quad Q) (x : V)
    (H : Submodule Bit V) (j : ℕ)
    (space : (q+1)*j + q ≤ finrank Bit H) :
    ∃ U : Submodule Bit V, U ≤ H ∧ finrank Bit U = j ∧ ∀ u ∈ U, Q (x+u) = Q x := by
  induction j with
  | zero => exact ⟨⊥,bot_le,by simp,by simp⟩
  | succ j ih =>
    rw [Nat.mul_succ] at space
    obtain ⟨U,sub,dim,ok⟩ := ih (by omega)
    obtain ⟨B,hB⟩ := hq
    let A : V →ₗ[Bit] (U →ₗ[Bit] Cube q) :=
      { toFun := fun v => (B v).domRestrict U
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    obtain ⟨C,hC⟩ := U.exists_isCompl
    let W := (H ⊓ C) ⊓ A.ker
    have big : 2*q < finrank Bit W := by
      have h := kernel_cut (H ⊓ C) A
      rw [Module.finrank_linearMap Bit Bit,dim,show finrank Bit (Cube q) = q by simp [Cube]] at h
      have d := Submodule.finrank_add_eq_of_isCompl hC
      have l := cut_bound H C
      unfold W
      rw [add_mul,one_mul,mul_comm q j] at space
      omega
    obtain ⟨v,hv,ne,sol⟩ := second_solution Q ⟨B,hB⟩ x W big
    have outside : v ∉ U := fun h => ne (Submodule.disjoint_def.mp hC.disjoint _ h hv.1.2)
    refine ⟨U ⊔ Submodule.span Bit {v},sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1.1)),
      (Submodule.finrank_sup_span_singleton outside).trans (by rw [dim]),?_⟩
    intro z hz
    rcases line_cases hz with h | ⟨u,hu,rfl⟩
    · exact ok z h
    have zero : B v u = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hv.2) (⟨u,hu⟩ : U)
    rw [add_comm u v,← add_assoc]
    have e := hB (x+v) u
    rw [map_add,LinearMap.add_apply,zero,add_zero,← hB x u,sol,ok u hu] at e
    exact sub_left_inj.mp (sub_left_inj.mp (add_right_cancel e))

theorem invariant_flat {q r : ℕ} (Q : V → Cube q) (hq : Quad Q) (x v : V)
    (W : Submodule Bit V) (hv : v ∈ W) (ne : v ≠ 0)
    (inv : ∀ u ∈ W, Q (x+u+v) = Q (x+u)) (hr : 0 < r)
    (space : (q+1)*r ≤ finrank Bit W) :
    ∃ U : Submodule Bit V, U ≤ W ∧ v ∈ U ∧ finrank Bit U = r ∧ ∀ u ∈ U, Q (x+u) = Q x := by
  obtain ⟨C,hC⟩ := (Submodule.span Bit {v}).exists_isCompl
  have d := Submodule.finrank_add_eq_of_isCompl hC
  rw [finrank_span_singleton ne] at d
  have small := cut_bound W C
  obtain ⟨U,sub,dim,ok⟩ := polar_growth Q hq x (W ⊓ C) (r-1) (by
    have e : (q+1)*(r-1) + (q+1) = (q+1)*r := by
      rw [← Nat.mul_succ,show (r-1).succ = r by omega]
    omega)
  have line : v ∈ Submodule.span Bit {v} := Submodule.subset_span (Set.mem_singleton v)
  have outside : v ∉ U := fun h => ne (Submodule.disjoint_def.mp hC.disjoint _ line (sub h).2)
  refine ⟨U ⊔ Submodule.span Bit {v},sup_le (sub.trans inf_le_left)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)),Submodule.mem_sup_right line,
    (Submodule.finrank_sup_span_singleton outside).trans (by omega),?_⟩
  intro z hz
  rcases line_cases hz with h | ⟨u,hu,rfl⟩
  · exact ok z h
  rw [← add_assoc,inv u (sub hu).1,ok u hu]

theorem adaptive_collision {q k r : ℕ} (f : V → Bit) (star : Star r f) (hr : 0 < r)
    (P : V → Cube q) (Q : V → Cube k) (g : V → Bit) (T : Cube k → Bit)
    (hp : Quad P) (hq : Quad Q) (hg : Quad g) (B : Submodule Bit V)
    (x v : V) (ne : v ≠ 0) (hv : v ∈ B) (p : P (x+v) = P x) (h : Q (x+v) = Q x)
    (leaf : ∀ u ∈ B, P (x+u) = P x → f (x+u) = g (x+u) + T (Q (x+u))) :
    finrank Bit B < k + q + (q+1)*r := by
  obtain ⟨A,sa,va,da,ea⟩ := collision_cut P hp x v p B hv
  obtain ⟨W,sw,vw,dw,ew⟩ := collision_cut Q hq x v h A va
  simp only [Cube,finrank_pi,Fintype.card_fin] at da dw
  by_contra! big
  have pin (u : V) (hu : u ∈ W) := (ea u (sa (sw hu))).mp (sw hu)
  obtain ⟨U,su,_,du,ok⟩ := invariant_flat P hp x v W vw ne pin hr (by omega)
  obtain ⟨L,hL⟩ := quad_change g hg x v
  obtain ⟨u,hu,bad⟩ := star v ne x U du.ge L (g (x+v)-g x)
  have huB := sa (sw (su hu))
  have step := leaf (u+v) (B.add_mem huB hv) (by rw [← add_assoc,pin u (su hu),ok u hu])
  rw [← add_assoc] at step
  apply bad
  rw [derivBit,step,leaf u huB (ok u hu),(ew u (sw (su hu))).mp (su hu),
    add_sub_add_right_eq_sub,hL]

theorem terminal_price {q q' k r : ℕ} (f : V → Bit) (star : Star r f) (hr : 0 < r)
    (P : V → Cube q') (Q : V → Cube k) (g : V → Bit) (T : Cube k → Bit)
    (hp : Quad P) (hq : Quad Q) (hg : Quad g) (B : Submodule Bit V)
    (a : V) (b : Cube q') (S : Finset V)
    (cell : ∀ x, x ∈ S ↔ x-a ∈ B ∧ P x = b)
    (leaf : ∀ x ∈ S, f x = g x + T (Q x)) (budget : q' ≤ q) :
    S.card ≤ 2^k * 2^(q+(q+1)*r) := by
  classical
  by_cases inj : Function.Injective (fun x : S => Q x)
  · have c := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_coe,Cube,Fintype.card_fun,Bit,ZMod.card,Fintype.card_fin] at c
    exact c.trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨x,y,eq,ne⟩ := inj
  obtain ⟨hx,px⟩ := (cell x).mp x.property
  obtain ⟨hy,py⟩ := (cell y).mp y.property
  have e := adaptive_collision f star hr P Q g T hp hq hg B x (y.val-x.val)
    (sub_ne_zero.mpr (fun e => ne (Subtype.ext e.symm)))
    (by simpa using B.sub_mem hy hx) (by simp [px,py]) (by simpa using eq.symm)
    (fun u hu hu' => leaf _ ((cell _).mpr ⟨by
      rw [add_sub_right_comm]
      exact B.add_mem hx hu,hu'.trans px⟩))
  let embed := fun z : S => (⟨z.val-a,((cell _).mp z.property).1⟩ : B)
  have inj' : Function.Injective embed := fun _ _ h' => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h'))
  let := Module.finite_of_finite Bit (M := V)
  have c := Nat.card_le_card_of_injective embed inj'
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Module.natCard_eq_pow_finrank (K := Bit),
    Nat.card_eq_fintype_card,show Fintype.card Bit = 2 from ZMod.card 2] at c
  rw [← pow_add]
  exact c.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem terminal_charge {I : Type} (leaves : Finset I) (mass k : I → ℕ) (n q r : ℕ)
    (cover : 2^n ≤ ∑ i ∈ leaves, mass i)
    (each : ∀ i ∈ leaves, mass i ≤ 2^(k i)*2^(q+(q+1)*r)) :
    (2:ℝ)^n / 2^(q+(q+1)*r) ≤ ∑ i ∈ leaves, (2:ℝ)^(k i) := by
  rw [div_le_iff₀ (by positivity),sum_mul]
  exact_mod_cast cover.trans (sum_le_sum each)

theorem extension_model :
    ∃ U : Submodule Bit (Cube 4), (fun _ => 1) ∈ U ∧ finrank Bit U = 2 ∧
      ∀ u ∈ U, (fun x : Cube 4 => fun _ : Fin 1 => x 0 + x 1) u = 0 := by
  let P := fun x : Cube 4 => fun _ : Fin 1 => x 0 + x 1
  have h : Quad P := by
    refine ⟨0,fun x y => ?_⟩
    ext i
    simp [P]
    ring
  obtain ⟨U,_,hv,d,ok⟩ := invariant_flat (r := 2) P h 0 (fun _ => 1) ⊤ Submodule.mem_top
    (fun e => one_ne_zero (congrFun e 0)) (by
      intro u _
      ext i
      simp [P,add_add_add_comm (u 0) (1 : Bit) (u 1),CharTwo.add_self_eq_zero])
    (by decide) (by simp [Cube])
  exact ⟨U,hv,d,fun u hu => by change P u = 0; rw [← zero_add u,ok u hu]; ext; simp [P]⟩

end RhoFloor.Track102
