module

public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {V : Type} [AddCommGroup V] {d r A : ℕ}

variable [Module Bit V]

theorem restricted_products (S : Submodule Bit V) (W : Wires V) (hW : W ≤ onSpace S)
    (k : ℕ) : ∀ f ∈ W^k, (fun x : S => f x) ∈ RM S k := by
  let R : BoolFn V →ₗ[Bit] BoolFn S := {
    toFun := fun f x => f x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  suffices W^k ≤ (RM S k).comap R from fun _ hf => this hf
  induction k with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,span_singleton_le_iff_mem]
    intro y x; rfl
  | succ k ih =>
    rw [pow_succ,Submodule.mul_le]
    intro x hx y hy
    have h : R y ∈ RM S 1 := by
      intro a z
      simpa [cube,diff_apply,R] using hW hy z z.property (a 0) (a 0).property
    exact RM_mul (show R x ∈ RM S k from ih hx) h

variable [Fintype V]

theorem conditioned_middle (l : List (Gate V)) (hl : Legal l) (hd : 2 ≤ d)
    (p : ℕ) (hp : p+2 ≤ d) {f : BoolFn V} (hf : f ∈ RM V d) (ho : f ∈ wires l) :
    (1/2 : ℚ)^((l.length-p)*d) ≤ bias d f := by
  classical
  obtain ⟨S,hs,hw⟩ := freeze _ (drop_legal l hl p)
  have hi := peel_products l hl p 0
  rw [pow_one,zero_add] at hi
  have h : (fun x : S => f x) ∈ RM S (d-1) :=
    RM_mono (by omega : p+1 ≤ d-1) (restricted_products _ _ hw _ _ (hi ho))
  have hv (y : Fin d → S) : Phi_d d f (fun i => y i) = 0 := by
    unfold Phi_d
    change cube d _ f ((0 : S) : V) = 0
    rw [cube_restrict S d y f]
    cases d with
    | zero => omega
    | succ d => rw [cube_vanish (d := d) h]; rfl
  refine le_trans ?_ (bias_ge_subspace S hd hf hv)
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [Module.card_eq_pow_finrank (K := Bit),Module.card_eq_pow_finrank (K := Bit) (V := V)]
  simp only [Bit,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  rw [List.length_drop] at hs
  exact pow_le_pow_right₀ (by norm_num) hs

/-- Cancel the latest r-1 gates, reserve p gates, then freeze the bottom.
The degree estimate allows every p up to and including d-2. -/
theorem three_segment_bound (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O)
    (p : ℕ) (hp : p+2 ≤ d) :
    r + p - 1 + (A+d-1)/d ≤ C.mcSize := by
  obtain ⟨D,hD,hW⟩ := top_cost C.gates (r-1)
  have hn : O ⊓ wires (C.gates.drop (r-1)) ≠ ⊥ := by
    intro h
    have hle := (disjoint_cost (ho.trans hW) h).trans hD
    omega
  obtain ⟨f,hf,hne⟩ := exists_mem_ne_zero_of_ne_bot hn
  have hb := (conditioned_middle _ (drop_legal _ C.legal (r-1)) hd p hp
    (hg.1 hf.1) hf.2).trans (hg.2 f hf.1 hne)
  have hc := budget (by omega) hb
  have hpos : 0 < (A+d-1)/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [List.length_drop] at hc
  unfold Circuit.mcSize
  omega

theorem unrestricted_multiOutput_mc_ge_arank_div_d (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O) :
    r + Nat.log 2 (d-1) - 1 + (A+d-1)/d ≤ C.mcSize := by
  have h := Nat.log_lt_self 2 (by omega : d-1 ≠ 0)
  exact three_segment_bound C O hd hr hA hrank ho hg _ (by omega)

theorem unrestricted_multiOutput_linear_middle (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O) :
    r + d - 3 + (A+d-1)/d ≤ C.mcSize := by
  simpa only [show r+(d-2)-1 = r+d-3 by omega] using
    three_segment_bound C O hd hr hA hrank ho hg (d-2) (by omega)


section Multiplication
variable {K : Type} [Field K] [Fintype K] [Algebra Bit K]

def component (l : Dual Bit K) : BoolFn (K × K) := fun x => l (x.1*x.2)

omit [Fintype K] in
theorem component_diff (l : Dual Bit K) (a b x : K × K) :
    diff b (diff a (component l)) x = l (b.1 * a.2 + a.1 * b.2) := by
  simp only [diff_apply,component,Prod.fst_add,Prod.snd_add,← map_sub]
  congr 1
  ring

omit [Fintype K] in
theorem component_low (l : Dual Bit K) : component l ∈ RM (K × K) 2 := by
  rw [rm_succ]
  intro a
  rw [rm_succ]
  intro b y x
  simp only [cube,LinearMap.id_apply,component_diff]

theorem component_bias (l : Dual Bit K) (hl : l ≠ 0) :
    bias 2 (component l) = (1/2 : ℚ)^(2*finrank Bit K) := by
  classical
  have he (a : K × K) : bias 1 (diff a (component l)) = if a = 0 then 1 else 0 := by
    rw [bias_succ]
    have hb (b : K × K) : bias 0 (diff b (diff a (component l))) =
        phase (diff b (diff a (component l)) 0) := by simp [bias,Phi_d,cube,avg_const]
    simp_rw [hb]
    have h := last_add (rm_succ.mp (component_low l) a) Fin.elim0
    change ∀ x y, diff (x+y) (diff a (component l)) 0 =
      diff x (diff a (component l)) 0 + diff y (diff a (component l)) 0 at h
    rw [char_avg h]
    congr 1
    apply propext
    simp only [component_diff]
    constructor
    · intro hv
      apply Prod.ext
      · change a.1 = 0
        by_contra hn
        exact hl (LinearMap.ext fun x => by
          simpa [mul_div_cancel₀ _ hn] using hv (0,x/a.1))
      · change a.2 = 0
        by_contra hn
        exact hl (LinearMap.ext fun x => by
          simpa [div_mul_cancel₀ _ hn] using hv (x/a.2,0))
    · rintro rfl b; simp
  rw [bias_succ]
  simp_rw [he]
  simp [avg,Module.card_eq_pow_finrank (K := Bit) (V := K),Bit,ZMod.card,two_mul,pow_add]

/-- An output basis for the field product gives all scalar linear
functionals for free in the XOR span. -/
theorem finite_field_multiplication_lb (C : Circuit (K × K))
    (hc : ∀ l : Dual Bit K, component l ∈ wires C.gates) :
    2*finrank Bit K - 1 ≤ C.mcSize := by
  let L : Dual Bit K →ₗ[Bit] BoolFn (K × K) := {
    toFun := component
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    intro x y h
    apply LinearMap.ext
    intro z
    have he : x (z*1) = y (z*1) := congrFun h (z,1)
    simpa using he
  have hr : finrank Bit L.range = finrank Bit K := by
    rw [LinearMap.finrank_range_of_inj hi,Subspace.dual_finrank_eq]
  have hp : 1 ≤ finrank Bit K := Module.finrank_pos
  have hg : Gap 2 (2*finrank Bit K) L.range := by
    constructor
    · rintro _ ⟨l,rfl⟩; exact component_low l
    · rintro _ ⟨l,rfl⟩ hn
      exact (component_bias l (fun h => hn (by rw [h,map_zero]))).le
  have h := unrestricted_multiOutput_mc_ge_arank_div_d C L.range (by decide) hp
    (by omega) hr (by rintro _ ⟨l,rfl⟩; exact hc l) hg
  omega

end Multiplication

end
end RhoFloor.Track61
