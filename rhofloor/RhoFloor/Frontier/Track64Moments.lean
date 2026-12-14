module

public import RhoFloor.Frontier.Track58RowScaling
public import RhoFloor.Frontier.Track64Clean

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n k r : ℕ}

def Can (f : BoolFn (Cube n)) (k : ℕ) :=
  ∃ C : Circuit (Cube n), C.mcSize ≤ k ∧ f ∈ wires C.gates

def mon (S : Finset (Fin n)) : BoolFn (Cube n) := fun x => ∏ i ∈ S, x i

def MomentTest (F : Perm (Cube n)) (r k : ℕ) :=
  ∀ f, Can f k → (∃ x y, f x ≠ f y) →
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ r ∧ ∑ x, mon S x * f (F x) ≠ 0

theorem mon_low (S : Finset (Fin n)) : mon S ∈ RM _ S.card := by
  induction S using Finset.induction_on with
  | empty => intro y x; simp [cube,mon]
  | @insert a S ha ih =>
    have h : (fun x : Cube n => x a) ∈ RM _ 1 := by intro y x; simp [cube]
    rw [card_insert_of_notMem ha,show mon (insert a S) = mon S * (fun x => x a) by
      funext x; simp [mon,ha,mul_comm]]
    exact RM_mul ih h

theorem flags_moment_test_implies_mc_inv_ge (F : Perm (Cube n)) (hr : 1 ≤ r)
    (hn : r+2 ≤ n) (ht : MomentTest F r k) :
    ((n+k : ℕ) : ℕ∞) ≤ mc F⁻¹ := by
  refine le_iInf fun C => le_iInf fun hc => ?_
  let L : Dual Bit (Cube n) →ₗ[Bit] BoolFn (Cube n) := {
    toFun l y := l (F.symm y)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective L := by
    intro l m h
    apply LinearMap.ext; intro x
    simpa [L] using congrFun h (F x)
  have dim : finrank Bit L.range = n := by
    rw [LinearMap.finrank_range_of_inj hi,Subspace.dual_finrank_eq]
    simp [Cube]
  have hlin (l : Dual Bit (Cube n)) : (⇑l) ∈ RM (Cube n) 1 := by intro y x; simp [cube]
  have ho : L.range ≤ wires C.gates := by
    rintro _ ⟨l,rfl⟩
    exact hc ⟨_,hlin l,rfl⟩
  let i := C.gates.length - k
  obtain ⟨D,hd,hw⟩ := top_cost C.gates i
  have he : L.range ⊓ wires (C.gates.drop i) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    obtain ⟨l,hl⟩ := hf.1
    by_contra h
    have hv : ∃ x y, f x ≠ f y := by
      by_contra! hh
      apply h
      show f = 0
      funext x
      rw [hh x (F 0),← hl]; simp [L]
    obtain ⟨S,_,hs,hne⟩ := ht f ⟨⟨_,drop_legal _ C.legal i⟩,by
      simp only [Circuit.mcSize,List.length_drop,i]; omega,hf.2⟩ hv
    apply hne
    simp only [← hl,L,LinearMap.coe_mk,AddHom.coe_mk,F.symm_apply_apply]
    exact parity_barrier (by omega) (mon S * ⇑l) (RM_mono (by omega) (RM_mul (mon_low S) (hlin l)))
  have hh := (disjoint_cost (ho.trans hw) he).trans hd
  rw [dim] at hh
  rw [Nat.cast_le]
  unfold Circuit.mcSize
  unfold i at hh
  omega

theorem affine_wires (l : List (Gate (Cube n))) : RM (Cube n) 1 ≤ wires l := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans le_sup_left

private theorem times_affine {f g : BoolFn (Cube n)} (hf : Can f k) (hg : g ∈ RM _ 1) :
    Can (f*g) (k+1) := by
  obtain ⟨C,hc,hm⟩ := hf
  exact ⟨⟨(f,g)::C.gates,C.legal,hm,affine_wires _ hg⟩,Nat.succ_le_succ hc,
    mem_sup_right (mem_span_singleton_self _)⟩

private theorem times_tests {ι : Type} {f : BoolFn (Cube n)} (hf : Can f k)
    (S : Finset ι) (g : ι → BoolFn (Cube n)) (hg : ∀ i, g i ∈ RM _ 1) :
    Can (f * ∏ i ∈ S, g i) (k+S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,← add_assoc,mul_comm (g i),← mul_assoc]
    exact times_affine ih (hg i)

def plane (D : Submodule Bit (Cube n)) (a : Cube n) : BoolFn (Cube n) :=
  fun x => by classical exact if x-a ∈ D then 1 else 0

private theorem plane_tests (D : Submodule Bit (Cube n)) (a : Cube n) :
    ∃ g : Fin (n-finrank Bit D) → BoolFn (Cube n), (∀ i, g i ∈ RM _ 1) ∧
      plane D a = ∏ i, g i := by
  classical
  let E : (Cube n ⧸ D) ≃ₗ[Bit] Cube (n-finrank Bit D) := LinearEquiv.ofFinrankEq _ _ (by
    have he := D.finrank_quotient_add_finrank
    simp only [Cube,Module.finrank_pi,Fintype.card_fin] at he ⊢
    omega)
  let L := E.toLinearMap.comp D.mkQ
  let g := fun i (x : Cube n) => 1 - L (x-a) i
  refine ⟨g,fun i y x => ?_,?_⟩
  · simp only [cube,LinearMap.comp_apply,LinearMap.id_apply,diff_apply,g,map_sub,map_add,
      Pi.sub_apply,Pi.add_apply,map_zero,Pi.zero_apply]; abel
  funext x
  simp only [Finset.prod_apply]
  have he : L (x-a) = 0 ↔ x-a ∈ D := by change E (Submodule.Quotient.mk (x-a)) = 0 ↔ _; rw [map_eq_zero_iff _ E.injective, Submodule.Quotient.mk_eq_zero]
  by_cases h : x-a ∈ D
  · simp only [plane,ite_eq_left h,g,he.mpr h,Pi.zero_apply,sub_zero,prod_const_one]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt he.mp h)
  have ho := (bit_cases (L (x-a) i)).resolve_left hi
  rw [prod_eq_zero (mem_univ i) (show g i x = 0 by simp only [g,ho,sub_self])]
  simp [plane,h]

theorem plane_cost (D : Submodule Bit (Cube n)) (a : Cube n) (hd : finrank Bit D < n) :
    Can (plane D a) (n-finrank Bit D-1) := by
  obtain ⟨g,hg,he⟩ := plane_tests D a
  let i : Fin (n-finrank Bit D) := ⟨0,by omega⟩
  have h := times_tests (f := g i) (k := 0) ⟨⟨[],trivial⟩,le_rfl,hg i⟩ (univ.erase i) g hg
  rw [mul_prod_erase _ _ (mem_univ _),← he,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,zero_add] at h
  exact h

def indicator (S : Finset (Cube n)) : BoolFn (Cube n) := fun x => if x ∈ S then 1 else 0

private theorem simplex (x y z : Bit) :
    1 + x + (x+y)*(x+z) = if (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 1) then 1 else 0 := by revert x y z; decide

open Classical in
private theorem plane_size (D : Submodule Bit (Cube n)) (a : Cube n) :
    (univ.filter fun x => x-a ∈ D).card = 2^finrank Bit D := by
  classical
  let e : D ≃ {x : Cube n // x-a ∈ D} := {
    toFun x := ⟨x.val+a,by simp⟩
    invFun x := ⟨x.val-a,x.property⟩
    left_inv _ := by ext; simp
    right_inv _ := by ext; simp }
  rw [← Fintype.card_subtype,← Fintype.card_congr e,Module.card_eq_pow_finrank (K := Bit)]
  simp [Bit]


theorem fourPointIndicator_mc_le_N_sub_2 (hn : 3 ≤ n)
    (S : Finset (Cube n)) (hs : S.card = 4) : Can (indicator S) (n-2) := by
  classical
  obtain ⟨a,b,c,d,_,_,_,_,_,_,he⟩ := Finset.card_eq_four.mp hs
  let L : Cube 3 →ₗ[Bit] Cube n := {
    toFun y := y 0 • (b-a) + y 1 • (c-a) + y 2 • (d-a)
    map_add' _ _ := by simp only [Pi.add_apply,add_smul]; abel
    map_smul' r _ := by rcases bit_cases r with rfl|rfl <;> simp }
  let D := L.range
  let T := univ.filter fun x => x-a ∈ D
  have hl : S ⊆ T := by
    intro x hx
    rw [he] at hx
    simp only [mem_insert,mem_singleton] at hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hx with rfl|rfl|rfl|rfl
    · simp
    · exact ⟨![1,0,0],by simp [L]⟩
    · exact ⟨![0,1,0],by simp [L]⟩
    · exact ⟨![0,0,1],by simp [L]⟩
  by_cases hi : Function.Injective L
  · have hd : finrank Bit D = 3 := by
      unfold D
      rw [LinearMap.finrank_range_of_inj hi]
      simp [Cube]
    obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    let y := fun (i : Fin 3) (x : Cube n) => P (x-a) i
    have hy (i) : y i ∈ RM _ 1 := by
      intro z x
      simp only [cube,LinearMap.comp_apply,LinearMap.id_apply,diff_apply,y,map_sub,map_add,
        Pi.sub_apply,Pi.add_apply,map_zero,Pi.zero_apply]; abel
    let f : BoolFn (Cube n) := 1 + y 0 + (y 0 + y 1)*(y 0 + y 2)
    have hf : Can f 1 := by
      refine ⟨⟨[(y 0 + y 1,y 0 + y 2)],trivial,add_mem (hy _) (hy _),add_mem (hy _) (hy _)⟩,
        le_rfl,add_mem (mem_sup_left (add_mem (wire_one []) (hy _))) (mem_sup_right
          (mem_span_singleton_self _))⟩
    have hfg : indicator S = f * plane D a := by
      funext x
      by_cases hx : x-a ∈ D
      · obtain ⟨z,hz⟩ := hx
        have hp : P (x-a) = z := by rw [← hz]; exact DFunLike.congr_fun hP z
        have hz' : x = L z + a := by rw [hz,sub_add_cancel]
        simp only [Pi.mul_apply,f,Pi.add_apply,Pi.one_apply,y,hp,plane,
          ite_eq_left (show x-a ∈ D from ⟨z,hz⟩),mul_one,simplex,indicator,he,mem_insert,mem_singleton]
        have eq (w : Cube 3) : x = L w + a ↔ z = w := by
          rw [hz',add_left_inj,hi.eq_iff]
        have ew (w : Cube 3) : z = w ↔ z 0 = w 0 ∧ z 1 = w 1 ∧ z 2 = w 2 := by
          constructor
          · rintro rfl; simp
          · rintro ⟨h0,h1,h2⟩; funext i; fin_cases i <;> assumption
        have h0 := eq ![0,0,0]
        have h1 := eq ![1,0,0]
        have h2 := eq ![0,1,0]
        have h3 := eq ![0,0,1]
        simp [ew,L] at h0 h1 h2 h3
        simp only [h0,h1,h2,h3]
      · have hn' : x ∉ S := fun h => hx (mem_filter.mp (hl h)).2
        simp [indicator,plane,hx,hn']
    obtain ⟨g,hg,eg⟩ := plane_tests D a
    rw [hfg,eg,show n-2 = 1+(univ : Finset (Fin (n-finrank Bit D))).card by simp [hd]; omega]
    exact times_tests hf _ g hg
  have hdim := L.finrank_range_add_finrank_ker
  have hk := finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp hi))
  rw [finrank_bot] at hk
  rw [show finrank Bit (Cube 3) = 3 by simp [Cube]] at hdim
  have ht : T.card = 2^finrank Bit D := plane_size D a
  have hle := card_le_card hl
  rw [hs,ht] at hle
  have hd : finrank Bit D = 2 := by
    have : finrank Bit D ≤ 2 := by unfold D; omega
    interval_cases finrank Bit D <;> norm_num at *
  have hst : S = T := eq_of_subset_of_card_le hl (by rw [hs,ht,hd]; decide)
  have hf : indicator S = plane D a := by funext x; simp [indicator,hst,T,plane]
  obtain ⟨C,hc,hf'⟩ := plane_cost D a (by omega)
  exact ⟨C,by omega,hf ▸ hf'⟩

theorem twoEnd_commonSignal_universal_cap (F : Perm (Cube n)) (hn : 3 ≤ n) :
    ∃ f : BoolFn (Cube n), (∃ x y, f x ≠ f y) ∧ Can f (n-3) ∧ Can (f ∘ F) (n-2) := by
  classical
  obtain ⟨D,_,_,hd⟩ := pointed_subspace (show (0 : Cube n) ∈ (⊤ : Submodule Bit (Cube n)) from
    zero_mem _) (by decide : 0 < 2) (by simpa [Cube] using (show 2 ≤ n by omega))
  let Q := univ.filter fun x => x-(0 : Cube n) ∈ D
  have hQ : Q.card = 4 := (plane_size D 0).trans (by rw [hd]; decide)
  have he : plane D 0 = indicator Q := by funext x; simp [plane,indicator,Q]
  have ht : D ≠ ⊤ := by intro h; rw [h,finrank_top] at hd; simp [Cube] at hd; omega
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  refine ⟨plane D 0,⟨0,x,by simp [plane,hx]⟩,?_,?_⟩
  · have hc := plane_cost D 0 (by omega)
    rwa [hd,show n-2-1 = n-3 by omega] at hc
  · rw [he,show indicator Q ∘ F = indicator (Q.map F.symm.toEmbedding) by
      funext x; simp [indicator]]
    exact fourPointIndicator_mc_le_N_sub_2 hn _ ((card_map _).trans hQ)

theorem flags_one_universal_cap (F : Perm (Cube n)) (hn : 3 ≤ n) (ht : MomentTest F 1 k) :
    k ≤ n-3 := by
  by_contra hk
  obtain ⟨f,⟨x,y,hxy⟩,⟨C,hc,ho⟩,⟨D,hd,hw⟩⟩ := twoEnd_commonSignal_universal_cap F⁻¹ hn
  obtain ⟨S,_,hs,hne⟩ := ht (f ∘ F.symm) ⟨D,by omega,hw⟩ ⟨F x,F y,by simpa using hxy⟩
  apply hne
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  unfold Circuit.mcSize at hc
  exact parity_barrier (by omega) (mon S * f)
    (RM_mono (by omega) (RM_mul (mon_low S) (wire_degree _ C.legal ho)))

end
end RhoFloor.Track64
