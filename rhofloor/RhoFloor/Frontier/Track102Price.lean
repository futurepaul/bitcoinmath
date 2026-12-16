module
public import RhoFloor.Frontier.Track102Adaptive

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Filter
variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

def OnFlat (x : V) (U : Submodule Bit V) (h : V → Bit) :=
  ∃ (L : Dual Bit V) (c : Bit), ∀ u ∈ U, h (x+u) = L u + c

/-- Compatible prefix and suffix cut. The suffix sees at most two prefix forms
per gate and one free additive form. Arbitrary decoding only strengthens the bound. -/
def Cut (m b : ℕ) (f : V → Bit) :=
  ∃ (wire : ℕ → V → Bit) (T : V → Cube (2*b)) (c : V → Bit) (read : Cube (2*b) → Bit),
    (∀ i < m, ∀ x U, (∀ j < i, OnFlat x U (wire j)) →
      ∃ A B, OnFlat x U A ∧ OnFlat x U B ∧ ∀ z, wire i z = A z * B z) ∧
    (∀ x U, (∀ j < m, OnFlat x U (wire j)) →
      OnFlat x U c ∧ ∀ i, OnFlat x U (fun z => T z i)) ∧
    ∀ z, f z = c z + read (T z)

theorem preserve_pair (A B : V → Bit) (x v : V) (U : Submodule Bit V)
    (hv : v ∈ U) (ha : OnFlat x U A) (hb : OnFlat x U B) :
    ∃ W : Submodule Bit V, W ≤ U ∧ v ∈ W ∧ finrank Bit U ≤ finrank Bit W + 1 ∧
      OnFlat x W (fun z => A z * B z) := by
  obtain ⟨L,a,hL⟩ := ha
  obtain ⟨M,b,hM⟩ := hb
  suffices ∃ P R : Dual Bit V, P v = 0 ∧
      ∀ u, P u = 0 → (L u + a)*(M u + b) = R u + a*b by
    obtain ⟨P,R,hp,hr⟩ := this
    refine ⟨U ⊓ P.ker,inf_le_left,⟨hv,hp⟩,by simpa using kernel_cut U P,R,a*b,?_⟩
    intro u hu
    dsimp only
    rw [hL u hu.1,hM u hu.1,hr u hu.2]
  by_cases l : L v = 0
  · refine ⟨L,a • M,l,fun u hu => ?_⟩
    simp [hu,mul_add]
  by_cases m : M v = 0
  · refine ⟨M,b • L,m,fun u hu => ?_⟩
    simp [hu,mul_add,mul_comm]
  refine ⟨L-M,(1+a+b) • L,sub_eq_zero.mpr ((by decide :
    ∀ i j : Bit, i ≠ 0 → j ≠ 0 → i = j) _ _ l m),fun u hu => ?_⟩
  rw [← sub_eq_zero.mp (show L u - M u = 0 from hu),LinearMap.smul_apply,smul_eq_mul]
  exact (by decide : ∀ i a b : Bit, (i+a)*(i+b) = (1+a+b)*i + a*b) _ _ _

theorem pin_prefix (m : ℕ) (wire : ℕ → V → Bit)
    (legal : ∀ i < m, ∀ x U, (∀ j < i, OnFlat x U (wire j)) →
      ∃ A B, OnFlat x U A ∧ OnFlat x U B ∧ ∀ z, wire i z = A z * B z)
    (x v : V) :
    ∃ U : Submodule Bit V, v ∈ U ∧ finrank Bit V ≤ finrank Bit U + m ∧
      ∀ j < m, OnFlat x U (wire j) := by
  induction m with
  | zero => exact ⟨⊤,Submodule.mem_top,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨U,hv,dim,ok⟩ := ih (fun i hi => legal i (by omega))
    obtain ⟨A,B,ha,hb,e⟩ := legal m (by omega) x U ok
    obtain ⟨W,sub,mem,cut,h⟩ := preserve_pair A B x v U hv ha hb
    refine ⟨W,mem,by omega,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · rw [funext e]; exact h
    obtain ⟨L,c,hL⟩ := ok i lt
    exact ⟨L,c,fun u hu => hL u (sub hu)⟩

theorem directional_lower [Fintype V] {m b r : ℕ} (f : V → Bit) (build : Cut m b f)
    (room : r+m ≤ finrank Bit V) (star : Star r f) :
    finrank Bit V ≤ 2*b := by
  obtain ⟨w,T,c,read,legal,finish,out⟩ := build
  by_contra! few
  have small : Fintype.card (Cube (2*b)) < Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := Bit) (V := V)]
    simp only [Cube,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) few
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt T small
  let v := y-x
  obtain ⟨U,hv,dim,ok⟩ := pin_prefix m w legal x v
  obtain ⟨⟨L,d,hL⟩,forms⟩ := finish x U ok
  obtain ⟨u,hu,bad⟩ := star v (sub_ne_zero.mpr ne.symm) x U (by omega) 0 (L v)
  have same : T (x+(u+v)) = T (x+u) := by
    ext i
    obtain ⟨M,e,hM⟩ := forms i
    have z := congrFun eq i
    dsimp only at hM
    rw [show y = x+v by simp [v]] at z
    have z₀ := hM 0 U.zero_mem
    simp only [add_zero,map_zero,zero_add] at z₀
    rw [hM v hv,z₀] at z
    rw [hM _ (U.add_mem hu hv),hM _ hu,map_add,add_assoc,← z]
  apply bad
  rw [derivBit,add_assoc,out,out,same,add_sub_add_right_eq_sub,
    hL _ (U.add_mem hu hv),hL _ hu,map_add,LinearMap.zero_apply]
  ring

def Costed (s : ℕ) (f : V → Bit) := ∀ m ≤ s, Cut m (s-m) f

theorem sharp_lower (n r s : ℕ) (hr : r ≤ n) (hn : 0 < n)
    (f : Cube n → Bit) (cost : Costed s f) (star : Star r f) :
    n-r+(n+1)/2 ≤ s := by
  have h := directional_lower f (cost (min (n-r) s) (min_le_right ..))
    (r := r) (by simp [Cube]; omega) star
  simp only [Cube,finrank_pi,Fintype.card_fin] at h
  omega

end RhoFloor.Track102
