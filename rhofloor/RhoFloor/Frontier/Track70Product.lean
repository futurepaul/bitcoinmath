module

public import RhoFloor.Frontier.Track70Capacity

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable {W : Type} [AddCommGroup W] [Module Bit W]

def join (p : P V) (q : P W) : P (V × W) := ((p.1,q.1),p.2.coprod q.2)

theorem split_point (u : P (V × W)) : ∃ p q, u = join p q := by
  obtain ⟨⟨x,y⟩,b⟩ := u
  obtain ⟨⟨c,d⟩,rfl⟩ := (dualProdDualEquivDual Bit V W).surjective b
  exact ⟨(x,c),(y,d),rfl⟩

theorem area_join (p r : P V) (q s : P W) :
    area (join p q) (join r s) = area p r + area q s := by
  simp only [join,area,LinearMap.coprod_apply]
  ac_rfl

def tensor (f : BoolFn V) (g : BoolFn W) : BoolFn (V × W) := fun z => f z.1 + g z.2

variable [Fintype V] [Fintype W]

theorem tensor_mass (f : BoolFn V) (g : BoolFn W) (p : P V) (q : P W) :
    mass (tensor f g) (join p q) = mass f p * mass g q := by
  have he (x : V) (y : W) : test (tensor f g) (join p q) (x,y) = test f p x + test g q y := by
    simp only [test,diff_val,tensor,join,Prod.fst_add,Prod.snd_add,LinearMap.coprod_apply]
    ac_rfl
  unfold mass Xi corr
  rw [mean_prod, ← mul_pow,avg_prod]
  simp only [he,phase_add]

theorem tensor_peak (f : BoolFn V) (g : BoolFn W) :
    peak (tensor f g) = max (peak f) (peak g) := by
  apply le_antisymm
  · apply peak_upper ((peak_nonneg f).trans (le_max_left _ _))
    intro u v h
    obtain ⟨p,q,rfl⟩ := split_point u
    obtain ⟨r,s,rfl⟩ := split_point v
    simp only [Pair,area_join,tensor_mass,mul_ne_zero_iff] at h
    rw [tensor_mass,tensor_mass]
    rcases bit_cases (area p r) with ha|ha
    · rw [ha,zero_add] at h
      exact le_max_of_le_right (le_trans
        (add_le_add (mul_le_of_le_one_left (mass_range _ _).1 (mass_range _ _).2)
          (mul_le_of_le_one_left (mass_range _ _).1 (mass_range _ _).2))
        (pair_le ⟨h.1,h.2.1.2,h.2.2.2⟩))
    · exact le_max_of_le_left (le_trans
        (add_le_add (mul_le_of_le_one_right (mass_range _ _).1 (mass_range _ _).2)
          (mul_le_of_le_one_right (mass_range _ _).1 (mass_range _ _).2))
        (pair_le ⟨ha,h.2.1.1,h.2.2.1⟩))
  · exact max_le (peak_transport (fun p => join p 0) (by simp [area_join]) (by simp [tensor_mass]))
      (peak_transport (join 0) (by simp [area_join]) (by simp [tensor_mass]))

theorem product_law {f : BoolFn V} {g : BoolFn W} (hf : f ∉ RM V 2) (hg : g ∉ RM W 2) :
    cGrMW (tensor f g) = min (cGrMW f) (cGrMW g) := by
  have hp := mt (peak_zero.trans (lagrangian_iff f)).mp hf
  have hq := mt (peak_zero.trans (lagrangian_iff g)).mp hg
  have ht : max (peak f) (peak g) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (peak_nonneg f) (Ne.symm hp)) (le_max_left _ _))
  simp [cGrMW,tensor_peak,hp,hq,ht]
  grind

theorem tensor_quad (f : BoolFn V) {g : BoolFn W} (h : g ∈ RM W 2) :
    cGrMW (tensor f g) = cGrMW f := by
  have hz := (peak_zero.trans (lagrangian_iff g)).mpr h
  simp only [cGrMW,tensor_peak,hz,max_eq_left (peak_nonneg f)]

theorem dummy (f : BoolFn V) (W : Type) [AddCommGroup W] [Module Bit W] [Fintype W] :
    cGrMW (fun z : V × W => f z.1) = cGrMW f := by
  rw [show (fun z : V × W => f z.1) = tensor f 0 by funext z; simp [tensor]]
  exact tensor_quad f (show (0 : BoolFn W) ∈ RM W 2 from zero_mem _)

end
end RhoFloor.Track70
