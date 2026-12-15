module

public import RhoFloor.Frontier.Track70Witness

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable {a b c d e A B f : BoolFn V}

structure OneGate (A : BoolFn V) : Prop where
  repr : ∃ a b e, a ∈ RM V 1 ∧ b ∈ RM V 1 ∧ e ∈ RM V 1 ∧ A = a*b+e

theorem OneGate.low (h : OneGate A) : A ∈ RM V 2 := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := h.repr
  exact add_mem (mul_low ha hb) (affine_low le_rfl he)

theorem OneGate.controls (h : OneGate A) :
    ∃ l m n : D V, (∀ x, l x = 0 → m x = 0 → ConstantStep A x) ∧
      (∀ x, l x = 0 → m x = 0 → n x = 0 → Fixed A x) ∧
      (∀ x y, polarMap A h.low x y = l x * m y + m x * l y) := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := h.repr
  refine ⟨slope a ha,slope b hb,slope e he,?_,?_,?_⟩
  · intro x hx hy z
    simp only [diff_val,Pi.add_apply,Pi.mul_apply,affine_fixed ha hx z,affine_fixed hb hy z,
      affine_fixed ha hx 0,affine_fixed hb hy 0,slope_step he z x,slope_step he 0 x]
    abel_nf
    simp [two_smul]
  · intro x hx hy hz z
    simp only [Pi.add_apply,Pi.mul_apply,affine_fixed ha hx z,affine_fixed hb hy z,
      affine_fixed he hz z]
  · intro x y
    change diff x (a*b+e) y + diff x (a*b+e) 0 = _
    simp only [diff_val,Pi.add_apply,Pi.mul_apply,slope_step ha y x,slope_step hb y x,
      slope_step he y x,zero_add,slope,LinearMap.coe_mk,AddHom.coe_mk]
    ring_nf
    simp [show (2 : Bit) = 0 by decide]

variable [Fintype V]

theorem controlled_wall (hA : A ∈ RM V 2) (ha : a ∈ RM V 1) :
    cGrMW (A*a) ≤ 1/2 := by
  by_cases hh : ∀ x, slope a ha x = 0
  · have he : A*a = a 0 • A := by
      funext x
      have hx : a x = a 0 := by simpa using affine_fixed ha (hh x) 0
      simp [hx,mul_comm]
    rw [he,quad_zero (Submodule.smul_mem _ _ hA)]
    norm_num
  push Not at hh
  obtain ⟨z,hz⟩ := hh
  have hz' := (bit_cases _).resolve_left hz
  have ht : Toggle a z := fun u => by rw [slope_step ha,hz']
  by_contra! h
  apply (not_le.mpr h)
  rw [mul_comm]
  apply compress_steps _ _ (slope a ha) (polarMap A hA z) 0
  intro x hx hx' _
  refine ⟨affine_fixed ha hx,(const_polar hA x).mpr ?_⟩
  intro y
  have he (w : V) := Bad.blind h hA (toggle_corr ht) x w (affine_fixed ha hx)
  rcases bit_cases (slope a ha y) with hy|hy
  · exact he y (affine_fixed ha hy)
  · have hv := he (y+z) (affine_fixed ha (by rw [map_add,hy,hz',twice]))
    rwa [map_add,polar_sym hA x z,hx',add_zero] at hv

theorem translated_heavy {x : V} {u : D V} (hB : B ∈ RM V 2) (hx : diff x f = B)
    (y : V) (hu : 1/4 ≤ mass f (x,u)) : 1/4 ≤ mass f (x,u+polarMap B hB y) := by
  let g := test f (x,u)
  let k := diff y B 0 + u y
  have he (z : V) : test f (x,u+polarMap B hB y) z = g (z+y) + k := by
    simp only [test,LinearMap.add_apply,g,k,hx,map_add]
    simp only [polarMap,slope,LinearMap.coe_mk,
      AddHom.coe_mk,diff_val]
    abel_nf
    simp [two_smul]
  simp only [mass,Xi,corr,he,phase_add,avg_mul,mul_pow,sign_sq,mul_one]
  rw [shift_mean y (fun z => phase (g z))]
  exact hu

/-- Toggling A while fixing B exposes the whole spectrum of B.
Commutation with its polar translates forces constant B steps on the A kernel. -/
theorem exclusive_wall (hA : OneGate A) (hB : OneGate B) (x : V)
    (ht : Toggle A x) (hf : Fixed B x) : cGrMW (A*B) ≤ 1/2 := by
  have hx : diff x (A*B) = B := by
    rw [fixed_mul hf]
    funext z
    simp only [diff_val,Pi.mul_apply,ht z,swap₂,one_mul]
  have hu : ∃ u : D V, 1/4 ≤ mass (A*B) (x,u) := by
    obtain ⟨c,d,e,hc,hd,he,hh⟩ := hB.repr
    exact gate_heavy _ x hc hd he (hx.trans hh)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨l,m,n,_,hfix,_⟩ := hA.controls
  by_contra! h
  apply (not_le.mpr h)
  apply compress_steps _ _ l m n
  intro y hy hy' hy''
  have hfy := hfix y hy hy' hy''
  refine ⟨hfy,?_⟩
  by_contra hn
  have he : diff y (A*B) = diff y B * A := by rw [mul_comm A, fixed_mul hfy]
  obtain ⟨v,hv⟩ := branch_heavy _ y (rm_succ.mp hB.low y) hn rfl A he
  apply hn
  rw [const_polar hB.low]
  intro z
  have h1 := Bad.commute h _ _ hu hv
  have h2 := Bad.commute h _ _ (translated_heavy hB.low hx z hu) hv
  simp only [area,LinearMap.add_apply] at h1 h2
  rwa [add_right_comm,h1,zero_add,polar_sym hB.low z y] at h2

/-- On shifts fixing B the two controls of A have zero determinant.
One additional coordinate therefore suffices unless A can toggle alone. -/
theorem balanced_wall (hA : OneGate A) (hB : OneGate B) (hb : corr B = 0) :
    cGrMW (A*B) ≤ 1/2 := by
  by_contra! h
  obtain ⟨l,m,n,_,hf,_⟩ := hB.controls
  obtain ⟨a,b,_,hc,_,hp⟩ := hA.controls
  have hfix (x : V) (hx : Fixed B x) (ha : a x = 0) (hb' : b x = 0) : Fixed A x := by
    rcases const_cases (hc x ha hb') with h'|h'
    · exact h'
    · exact ((not_le.mpr h) (exclusive_wall hA hB x h' hx)).elim
  apply (not_le.mpr h)
  by_cases hh : ∀ y, Fixed B y → a y = 0
  · apply compress _ l m n b
    intro x h1 h2 h3 h4 z
    have hx := hf x h1 h2 h3
    simp only [Pi.mul_apply,hx z,hfix x hx (hh x hx) h4 z]
  push Not at hh
  obtain ⟨y,hy,hy'⟩ := hh
  apply compress _ l m n a
  intro x h1 h2 h3 h4 z
  have hx := hf x h1 h2 h3
  have hs := Bad.blind h hA.low hb x y hx hy
  rw [hp,h4,zero_mul,zero_add,(bit_cases _).resolve_left hy',mul_one] at hs
  simp only [Pi.mul_apply,hx z,hfix x hx h4 hs z]

theorem product_wall (hA : OneGate A) (hB : OneGate B) : cGrMW (A*B) ≤ 1/2 := by
  by_cases ha : corr A = 0
  · rw [mul_comm]; exact balanced_wall hB hA ha
  by_cases hb : corr B = 0
  · exact balanced_wall hA hB hb
  obtain ⟨l,m,_,h1,_,_⟩ := hA.controls
  obtain ⟨n,t,_,h2,_,_⟩ := hB.controls
  apply compress _ l m n t
  intro x hl hm hn ht z
  have hx := (const_cases (h1 x hl hm)).resolve_right fun h => ha (toggle_corr h)
  have hy := (const_cases (h2 x hn ht)).resolve_right fun h => hb (toggle_corr h)
  simp only [Pi.mul_apply,hx z,hy z]

end
end RhoFloor.Track70
