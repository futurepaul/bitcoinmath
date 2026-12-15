module

public import RhoFloor.Frontier.Track87Kernel
public import RhoFloor.Frontier.Track61TwoEnd

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Track61 Finset Submodule Module
open Track58 (diff diff_apply RM rm_succ avg avg_mono avg_const avg_subspace
  bias bias_succ bias_nonneg bias_zero affine_bias Gap)

variable {n d s A r : ℕ} {f : Word (Cube n)} {K : Submodule B (Cube n)}

private theorem bias_flat (h : Flat K f) (v : Cube n) (hv : v ∈ K) (d : ℕ) :
    bias (d+1) (diff v f) = 1 := by
  have he (u) : diff u (diff v f) = 0 := by
    funext x
    simp only [diff_apply,h v hv,add_sub_cancel_left,sub_self]; rfl
  rw [bias_succ]
  simp only [he,bias_zero,avg_const]

private theorem next_flat (h : Flat K f) (v : Cube n) :
    Flat (plus K v) (diff v f) := by
  have hv (x) : diff v f (x+v) = diff v f x := by
    simp only [diff_apply,add_assoc,double,add_zero]
    exact (show ∀ a b : B, a-b = b-a by decide) _ _
  have hu (u) (hu : u ∈ K) (x) : diff v f (x+u) = diff v f x := by
    rw [diff_apply,add_right_comm,h u hu,h u hu,diff_apply]
    abel
  intro w hw x
  have eq (z) : diff v f (z+w) = diff v f z := by
    rcases cases_plus hw with hw|⟨u,hu',rfl⟩
    · exact hu w hw z
    rw [← add_assoc,hv,hu _ hu']
  have hz := eq 0
  rw [zero_add] at hz
  rw [eq,hz,sub_self,add_zero]

theorem alternating_floor (hd : 2 ≤ d) (hf : f ∈ RM _ d) (h : Flat K f) :
    (1/2 : ℚ)^(n+2-finrank B K-d) ≤ bias d f := by
  classical
  induction d,hd using Nat.le_induction generalizing K f with
  | base =>
    rw [bias_succ]
    have ha := avg_subspace K (fun v => bias 1 (diff v f))
      (fun v => bias_nonneg (rm_succ.mp hf v))
    simp only [fun v : K => bias_flat h v v.property 0,avg_const,one_mul] at ha
    refine le_trans ?_ ha
    have ht : finrank B K ≤ n := by simpa [Cube,Word] using K.finrank_le
    rw [Module.card_eq_pow_finrank (K := B), Track67.cube_card,show Fintype.card B = 2 from ZMod.card _,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,div_le_div_iff₀ (by positivity)
        (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ d hd ih =>
    rw [bias_succ,← avg_const (X := Cube n) ((1/2 : ℚ)^_)]
    apply avg_mono
    intro v
    by_cases hv : v ∈ K
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      rw [bias_flat h v hv]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hh := ih (rm_succ.mp hf v) (next_flat h v)
    have he : finrank B (plus K v) = finrank B K + 1 := dim_new hv
    rwa [he,show n+2-(finrank B K+1)-d = n+2-finrank B K-(d+1) by omega] at hh

theorem inputs_rm (n : ℕ) : inputs n ≤ RM (Cube n) 1 := by
  intro f hf y x
  change diff (y 0) f x = diff (y 0) f 0
  rw [diff_apply,diff_apply,zero_add]
  exact (show ∀ a b c d : B, a+b+c+d = 0 → d-b = c-a by decide)
    _ _ _ _ (Track82.affine_parity hf x (y 0))

theorem boyar_find (F : Equiv.Perm (Cube n)) (hs : 1 ≤ s) (hc : MC F ≤ s)
    (hd : 2 ≤ d) (hu : d ≤ s+1) :
    let W := lin (coords F.symm)
    capacity W d ≤ s ∧ capacity W d + d - 2 ≤ 2*s-1 := by
  let W := lin (coords F.symm)
  have h := inverse_joint_rank F hc
  have hi : dim (inputs n ⊔ W) ≤ n+1+s :=
    (finrank_mono (sup_le_sup_left (show W ≤ aff (coords F.symm) from le_sup_right) _)).trans h
  have hl : dim (inputs n ⊓ W) ≤ dim (W ⊓ RM _ (d-1)) :=
    finrank_mono (le_inf inf_le_right (inf_le_left.trans
      ((inputs_rm n).trans (RM_mono (by omega)))))
  have he : dim (inputs n ⊔ W) + dim (inputs n ⊓ W) = dim (inputs n) + dim W :=
    finrank_sup_add_finrank_inf_eq _ _
  have hz : capacity W d + dim (W ⊓ RM _ (d-1)) = dim W := capacity_eq W
  rw [input_dim] at he
  change capacity W d ≤ s ∧ capacity W d + d - 2 ≤ 2*s-1
  omega

theorem middle_arithmetic (hs : 1 ≤ s) (hd : 2 ≤ d) (hu : d ≤ s+1) (hr : r ≤ s) :
    (A+d ≤ 2*s+2 → r+d-3+(A+d-1)/d ≤ 2*s-1) ∧
    (A+d ≤ 3*s+1 → (d = 2 → A ≤ 2*s) → r+d-3+(A+d-1)/d ≤ 2*s) := by
  have hh : 2*s+2 ≤ d*(s+3-d) := by
    have e : s+3-d+d = s+3 := by omega
    nlinarith [congrArg (d * ·) e, Nat.mul_le_mul (show 2 ≤ d from hd) (show 2 ≤ s+3-d by omega)]
  have bound (k : ℕ) (hk : A+d ≤ d*(k+1)) : (A+d-1)/d ≤ k :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, Nat.succ_eq_add_one]; omega))
  constructor
  · intro h
    have := bound (s+2-d) (by rw [show s+2-d+1 = s+3-d by omega]; omega)
    omega
  intro h h2
  by_cases h' : d = 2
  · subst d; have := h2 rfl; omega
  have hw : 3*s+1 ≤ d*(s+4-d) := by
    have e : s+4-d+d = s+4 := by omega
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 3 ≤ s+4-d by omega)
    rw [hy,hx] at e ⊢
    nlinarith [Nat.zero_le (x*y)]
  have := bound (s+3-d) (by rw [show s+3-d+1 = s+4-d by omega]; omega)
  omega

private theorem rank_gap (F : Equiv.Perm (Cube n)) (hc : MC F ≤ s)
    (O : Space (Cube n)) (ho : O ≤ aff (coords F.symm)) (hg : Gap d A O)
    (ha : 1 ≤ A) (hd : 2 ≤ d) : dim O ≤ s := by
  have anti : StrictAnti (fun a : ℕ => (1/2 : ℚ)^a) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hi : inputs n ⊓ O = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    by_contra hn
    have h := hg.2 f hf.2 hn
    rw [affine_bias hd (inputs_rm n hf.1)] at h
    exact (anti (show 0 < A from ha)).not_ge ((pow_zero _).le.trans h)
  have he : dim (inputs n ⊔ O) + dim (inputs n ⊓ O) = dim (inputs n) + dim O :=
    finrank_sup_add_finrank_inf_eq _ _
  rw [hi,show dim (⊥ : Space (Cube n)) = 0 from finrank_bot ..,input_dim] at he
  have hle : dim (inputs n ⊔ O) ≤ n+1+s :=
    (finrank_mono (sup_le_sup_left ho (inputs n))).trans (inverse_joint_rank F hc)
  have hr' : dim O ≤ s := by omega
  exact hr'

theorem inverse_middle (F : Equiv.Perm (Cube n)) (hc : MC F ≤ s)
    (O : Space (Cube n)) (ho : O ≤ aff (coords F.symm)) (hg : Gap d A O)
    (hs : 1 ≤ s) (hr : 1 ≤ dim O) (ha : 1 ≤ A) (hd : 2 ≤ d) (hu : d ≤ s+1) :
    dim O ≤ s ∧ A+d ≤ 2*s+2 ∧ dim O+d-3+(A+d-1)/d ≤ 2*s-1 ∧
    ∀ C : Track58.Circuit (Cube n), O ≤ Track58.wires C.gates →
      dim O+d-3+(A+d-1)/d ≤ C.mcSize := by
  have anti : StrictAnti (fun a : ℕ => (1/2 : ℚ)^a) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hr' := rank_gap F hc O ho hg ha hd
  obtain ⟨K,hk,hw⟩ := inverse_kernel F hc
  obtain ⟨f,hf,hn⟩ := exists_mem_ne_zero_of_ne_bot (show O ≠ ⊥ by
    intro hz; rw [hz] at hr; simp [dim] at hr)
  have hb := (alternating_floor hd (hg.1 hf) (hw f (ho hf))).trans (hg.2 f hf hn)
  have ha' : A ≤ n+2-finrank B K-d := le_of_not_gt fun h => (anti h).not_ge hb
  have ht : A+d ≤ 2*s+2 := by omega
  exact ⟨hr',ht,(middle_arithmetic hs hd hu hr').1 ht,
    fun C hC => unrestricted_multiOutput_linear_middle C O hd hr ha rfl hC hg⟩

end RhoFloor.Track87
