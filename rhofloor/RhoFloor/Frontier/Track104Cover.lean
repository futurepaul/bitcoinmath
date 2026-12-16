module
public import RhoFloor.Frontier.Track104Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

abbrev Byte := Bits 8
abbrev Row (I : Type) := I × Byte

def dot {n : ℕ} (x y : Bits n) := ∑ i, x i*y i

theorem parity_fair {n : ℕ} (x : Bits n) (h : x ≠ 0) :
    2 * #{y | dot x y = 0} = 2^n := by
  have onto : Function.Surjective (dot x) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change x i ≠ 0 at hi
    exact fun a => ⟨Pi.single i ((x i)⁻¹*a),by simp [dot,Pi.single_apply,← mul_assoc,hi]⟩
  have u := uniform_fiber _ (by intros; simp [dot,mul_add,sum_add_distrib]) onto 0
  rw [show Fintype.card Bit = 2 from ZMod.card _,bits_card] at u
  convert u using 1
  congr! 3

variable {I U W : Type} [Fintype I] [AddCommGroup U] [Module Bit U]
    [AddCommGroup W] [Module Bit W]

def active (c : I → Byte) := univ.filter (fun x : Row I => dot (c x.1) x.2 = 0)

theorem mask_count (c : I → Byte) :
    #(active c) = 128*(Fintype.card I + #{i | c i = 0}) := by
  unfold active
  rw [card_filter,Fintype.sum_prod_type]
  trans ∑ i, (128 + (if c i = 0 then 128 else 0))
  · apply sum_congr rfl
    intro i _
    simp only [sum_boole,Nat.cast_id]
    by_cases e : c i = 0
    · simp [e,dot,Byte]
    · rw [ite_eq_right e]; have u := parity_fair _ e; norm_num at u; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) u
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]
  ring

def Fill {S : Type} (C : U →ₗ[Bit] (S → Byte)) (t : ℕ) :=
  ∀ A : Finset S, #A ≤ t → ∀ b : S → Byte, ∃ u, ∀ i ∈ A, C u i = b i

theorem rr_fill [FiniteDimensional Bit U] (C : U →ₗ[Bit] (I → Byte))
    (a g t : ℕ) (room : t+2*g ≤ a+1)
    (dim : finrank Bit U = 8*(a+1-g))
    (kernel : ∀ A : Finset I, #A + 2*g ≤ a+1 →
      finrank Bit (LinearMap.ker (LinearMap.pi fun i : ↥A =>
        (LinearMap.proj i.val).comp C)) = 8*(a+1-#A-g)) :
    Fill C t := by
  intro A h b
  let M : U →ₗ[Bit] (↥A → Byte) := LinearMap.pi fun i => (LinearMap.proj i.val).comp C
  have eq := M.finrank_range_add_finrank_ker
  have k : finrank Bit M.ker = _ := kernel A (by omega)
  have onto : Function.Surjective M := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi_fintype]
    rw [k,dim] at eq
    simp [Byte,Bits]
    have e : a+1-g = #A+(a+1-#A-g) := by omega
    rw [e,mul_add] at eq
    rw [mul_comm]
    exact Nat.add_right_cancel eq
  obtain ⟨u,hu⟩ := onto (fun i => b i.val)
  exact ⟨u,fun i hi => congrFun hu ⟨i,hi⟩⟩

theorem tower_ledger (j : ℕ) :
    let R := 128*16^j
    let T := 256*R
    R ≤ 240*16^j ∧ T ≤ 240*16^(j+2) ∧ T = 2^(4*j+15) ∧
    8*T = 2^(4*j+18) := by
  dsimp
  rw [pow_add, pow_add 2, pow_add 2,pow_mul]
  norm_num
  omega

theorem repair_budget (ρ g G b p : ℕ) (pos : 0 < ρ)
    (gs : g ≤ 4*ρ) (gp : G ≤ 1024*ρ) (rate : b ≤ 2048*ρ) :
    let R := 32*ρ
    let T := 256*R
    let D := 5*R/16
    let H := 21*T/32
    let J := 29*T/32-1
    let u := b + 8*(D+J+1)
    D-1-2*ρ = R/4-1 ∧ 2*g-1 ≤ D-1-2*ρ ∧ 2*ρ + 2*g ≤ D ∧
    H+2*G ≤ J+1 ∧ 512*(2*ρ)+257*(R-2*ρ) < 2*H ∧
    4096*u ≤ 3845*(8*T) ∧ p+u < p+8*T ∧
    p+u+(8*T-u-1)+1 = p+8*T := by
  dsimp; omega

variable [Fintype U] (C : U →ₗ[Bit] (I → Byte)) (shift : I → Byte)

def fiber (A : Finset I) := univ.filter fun u => ∀ i ∈ A, (C u + shift) i = 0

theorem marginal {t : ℕ} (fill : Fill C t) (A : Finset I) (h : #A < t) (i : I) (hi : i ∉ A) :
    256 * #{u ∈ fiber C shift A | (C u + shift) i = 0} = #(fiber C shift A) := by
  let f (u) := (C u + shift) i
  let S := fiber C shift A
  have same (a : Byte) : #{u ∈ S | f u = a} = #{u ∈ S | f u = 0} := by
    obtain ⟨v,hv⟩ := fill (insert i A) (by rw [card_insert_of_notMem hi]; omega) (Pi.single i a)
    have vi : C v i = a := by simpa using hv i (mem_insert_self ..)
    have vz (j) (hj : j ∈ A) : C v j = 0 := by
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [ne] using hv j (mem_insert_of_mem hj)
    apply card_bij' (fun u _ => u-v) (fun u _ => u+v)
    · simp only [S,f,fiber,mem_filter,mem_univ,true_and,map_sub,Pi.add_apply,Pi.sub_apply]
      rintro u ⟨e,z⟩
      exact ⟨fun j hj => by rw [vz j hj,sub_zero,e j hj],by rw [vi,sub_add_eq_add_sub,z,sub_self]⟩
    · simp only [S,f,fiber,mem_filter,mem_univ,true_and,map_add,Pi.add_apply]
      rintro u ⟨e,z⟩
      exact ⟨fun j hj => by rw [vz j hj,add_zero,e j hj],by rw [vi,add_right_comm,z,zero_add]⟩
    · intros; simp
    · intros; simp
  have e := sum_fiberwise S f (fun _ => (1 : ℕ))
  simp [same,show Fintype.card Byte = 256 from bits_card 8] at e
  convert e using 1

theorem thin_mask {ρ : ℕ} (size : Fintype.card I = 32*ρ)
    (fill : Fill C (2*ρ)) (A : Finset I) (h : #A < 2*ρ) :
    ∃ u, (∀ i ∈ A, (C u + shift) i = 0) ∧ #(active (C u + shift)) ≤ 5376*ρ := by
  let S := fiber C shift A
  obtain ⟨w,hw⟩ := fill A h.le (-shift)
  have ne : S.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,fun i hi => by
    simp [hw i hi]⟩⟩
  have mean : 256 * ∑ u ∈ S, #{i | (C u + shift) i = 0} ≤
      ∑ i : I, (if i ∈ A then 256*#S else #S) := by
    conv_lhs => arg 2; arg 2; ext u; rw [card_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [sum_boole,Nat.cast_id]
    split
    · exact Nat.mul_le_mul_left _ (card_filter_le ..)
    · exact (marginal C shift fill A h i ‹_›).le
  rw [sum_ite,filter_mem_eq_inter,univ_inter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at mean
  have le := card_filter_le (s := univ) (fun i => i ∉ A)
  rw [card_univ,size] at le
  by_contra! no
  have bad := sum_lt_sum_of_nonempty ne (f := fun _ => 10*ρ)
    (g := fun u => #{i | (C u + shift) i = 0}) (by
      intro u hu
      have z := no u (mem_filter.mp hu).2
      rw [mask_count,size] at z
      omega)
  rw [sum_const,smul_eq_mul] at bad
  have l := Nat.mul_le_mul_right (256*#S) h.le
  have r := Nat.mul_le_mul_right (#S) le
  nlinarith only [mean,bad,l,r, Nat.zero_le (ρ*#S)]

omit [Fintype U] in
theorem shifted_payload {H : ℕ} (V : W →ₗ[Bit] (Row I → Byte)) (fill : Fill V H)
    (c : I → Byte) (off E : Row I → Byte) (h : #(active c) ≤ H)
    (forced : ∀ x, E x ≠ 0 → c x.1 = 0) :
    ∃ w, ∀ x : Row I, (if dot (c x.1) x.2 = 0 then (V w + off) x else 0) = E x := by
  obtain ⟨w,hw⟩ := fill _ h (E-off)
  refine ⟨w,fun x => ?_⟩
  split
  · rw [Pi.add_apply,hw x (mem_filter.mpr ⟨mem_univ _,‹_›⟩),Pi.sub_apply,sub_add_cancel]
  · by_contra ne
    have e := forced x (Ne.symm ne)
    simp [e,dot] at *

abbrev Table (I : Type) := Row I → Byte

def raw (P : Table I) (c : I → Byte) (v : Table I) : Table I :=
  fun x => P x + if dot (c x.1) x.2 = 0 then v x else 0

def distance {X Y : Type} [Fintype X] (f g : X → Y) := #{i | f i ≠ g i}

theorem all_syndromes {ρ : ℕ} (size : Fintype.card I = 32*ρ)
    (sel : Fill C (2*ρ)) (V : W →ₗ[Bit] Table I) (pay : Fill V (5376*ρ))
    (off τ P y : Table I) (near : distance (y+τ) P < 2*ρ) :
    ∃ u w, raw P (C u + shift) (V w + off) - τ = y := by
  let E := y+τ-P
  let A := (univ.filter fun i => (y+τ) i ≠ P i).image Prod.fst
  have small : #A < 2*ρ := card_image_le.trans_lt (by unfold distance at near; convert near using 1; congr! 3)
  obtain ⟨u,hu,hc⟩ := thin_mask C shift size sel A small
  have forced (x : Row I) (e : E x ≠ 0) : (C u + shift) x.1 = 0 :=
    hu _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mp e⟩,rfl⟩)
  obtain ⟨w,hw⟩ := shifted_payload V pay _ off E hc forced
  refine ⟨u,w,?_⟩
  funext x
  rw [Pi.sub_apply,raw,hw]
  simp only [E,Pi.sub_apply,Pi.add_apply]
  abel

omit [Fintype U] in
theorem hole {H : ℕ} (P target : Table I) (c : I → Byte) (v : Table I)
    (far : H < distance target P) (bound : 128*(Fintype.card I + #{i | c i = 0}) ≤ H) :
    raw P c v ≠ target := by
  rintro rfl
  rw [← mask_count] at bound
  apply far.not_ge
  apply le_trans _ bound
  apply card_le_card
  intro x
  by_cases e : dot (c x.1) x.2 = 0 <;> simp [raw,e,active]

theorem decode {E T : Type} [AddCommGroup E] [Module Bit E] [AddCommGroup T] [Module Bit T]
    (τ : E →ₗ[Bit] T) :
    ∃ π : E × T →ₗ[Bit] T, Function.Surjective π ∧ ∀ e y, π (e,y) = y + τ e :=
  ⟨LinearMap.snd .. + τ.comp (LinearMap.fst ..), fun y => ⟨(0,y),by simp⟩,fun _ _ => rfl⟩

theorem shared_product (mask c : Byte) (v p dp eps : Bit) :
    p + dp + (v*v + ∑ i, mask i*(c i*v)) + eps - (dp+eps) =
      p + if dot c mask = 0 then v else 0 := by
  have a : (∑ i, mask i*(c i*v)) = dot c mask * v := by
    unfold dot
    rw [sum_mul]; apply sum_congr rfl; intros; ring
  rw [a]
  exact (show ∀ v p dp eps t : Bit, p+dp+(v*v+t*v)+eps-(dp+eps) =
    p + if t = 0 then v else 0 by decide) _ _ _ _ _

def checkGate (mul : Bool) (a b z : Bit) := z - (if mul then a*b else a+b)

theorem three_local (mul : Bool) (a b e : Bit) :
    ∃! z, checkGate mul a b z = e := by
  exact ⟨e+(if mul then a*b else a+b),by simp [checkGate],
    fun _ h => sub_eq_iff_eq_add.mp h⟩

theorem affine_chain (n : ℕ) (f e : Fin n → Bit) (bias : Bit) :
    ∃! z : Fin (n+1) → Bit, z 0 = bias ∧
      (∀ i, checkGate false (z i.castSucc) (f i) (z i.succ) = e i) ∧
      z (Fin.last n) = bias + ∑ i, f i + ∑ i, e i := by
  let z : Fin (n+1) → Bit := Fin.induction bias (fun i s => s + f i + e i)
  have step (i : Fin n) : z i.succ = z i.castSucc + f i + e i := by simp [z]
  refine ⟨z,⟨rfl,fun i => by simp [checkGate,step],?_⟩,?_⟩
  · have tel := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
    simp only [step,sum_add_distrib] at tel
    have eq : z 0 = bias := rfl
    rw [eq] at tel
    apply add_left_cancel (a := ∑ i : Fin n, z i.castSucc)
    rw [← tel]; abel
  · rintro w ⟨h0,h,_⟩
    funext i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have a := h i
      simp [checkGate,ih] at a
      rw [step,sub_eq_iff_eq_add.mp a,add_comm]

end RhoFloor.Track104
