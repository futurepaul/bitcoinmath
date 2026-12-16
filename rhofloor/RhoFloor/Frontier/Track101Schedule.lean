module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

-- All lengths below are X-values. g is Kγ. s = 0 or 1 toggles the sample tests.
def H (W E : ℝ) := max 1 (max W (1/2+E))
def Z (s D h : ℝ) := max D (4*s*h)
def A (s c D z h : ℝ) := max (D+c*z) (max (4*s*c*z) (8*s*h))
def Loss (c G a z : ℝ) := a+2*c*z+G

def Ledger (s c W E D G T K g σ ρ δ b z a : ℝ) : Prop :=
  1 < σ ∧ σ < ρ ∧ 1/2 < δ ∧ ρ < b ∧ W*ρ < b ∧ δ+E*ρ < b ∧ 2*s*δ < b ∧
  2*b+D*ρ < z ∧ 4*s*b < z ∧ 2*b+D*ρ+c*z < a ∧ 4*s*c*z < a ∧ 8*s*b < a ∧
  20*b < K ∧ b+D*ρ < K ∧ a+2*c*z+G*ρ < g ∧ 4*(a+2*c*z+G*ρ) < K ∧
  2*a+5*c*z+T*ρ < 2*K ∧ 0 < g ∧ 2*g ≤ K

def Limits (c D G T K g h z a : ℝ) : Prop :=
  max (20*h) (max (h+D) (max (4*Loss c G a z) ((2*a+5*c*z+T)/2))) < K ∧
  Loss c G a z < g ∧ 0 < g ∧ 2*g ≤ K

private theorem perturb {f : ℝ → ℝ} {b : ℝ} (hc : Continuous f) (h : f 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < b :=
  (hc.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds

theorem elimination {s c W E D G T K g : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : 1 ≤ c) (hw : 0 ≤ W) (he : 0 ≤ E) (hd : 0 ≤ D) (hg : 0 ≤ G) (ht : 0 ≤ T) :
    (∃ σ ρ δ b z a, Ledger s c W E D G T K g σ ρ δ b z a) ↔
    let h := H W E
    let d := 2*h+D
    let z := Z s d h
    Limits c D G T K g h z (A s c d z h) := by
  let h := H W E
  let d := 2*h+D
  let z₀ := Z s d h
  let a₀ := A s c d z₀ h
  have hc0 : 0 ≤ c := by linarith
  change _ ↔ Limits c D G T K g h z₀ a₀
  simp only [Limits, max_lt_iff, Loss]
  constructor
  · rintro ⟨σ,ρ,δ,b,z,a,hσ,hρ,hδ,hb,hw',he',_,hz,hsz,ha,hsa,hsa',hk,hk',hj,hj',hi,hg',hk''⟩
    have hr : 1 ≤ ρ := (hσ.trans hρ).le
    have h1 : h < b := by
      simp only [h,H,max_lt_iff]
      exact ⟨(hσ.trans hρ).trans hb, by linarith only [hw',mul_le_mul_of_nonneg_left hr hw], by linarith only [he',hδ,mul_le_mul_of_nonneg_left hr he]⟩
    have dρ := mul_le_mul_of_nonneg_left hr hd
    have h2 : d < 2*b+D*ρ := by unfold d; linarith only [dρ,h1]
    have h3 : z₀ < z := max_lt (h2.trans hz) (by linarith only [hsz,mul_le_mul_of_nonneg_left h1.le hs])
    have cz := mul_le_mul_of_nonneg_left h3.le hc0
    have h4 : a₀ < a := by
      simp only [a₀,A,max_lt_iff]
      exact ⟨by linarith only [ha,h2,cz], by linarith only [hsa,mul_le_mul_of_nonneg_left cz hs], by linarith only [hsa',mul_le_mul_of_nonneg_left h1.le hs]⟩
    have h5 : a₀+2*c*z₀+G < a+2*c*z+G*ρ := by linarith only [h4,cz,mul_le_mul_of_nonneg_left hr hg]
    exact ⟨⟨by linarith only [h1,hk],by linarith only [h1,dρ,hk'],by linarith only [h5,hj'],by linarith only [h4,cz,mul_le_mul_of_nonneg_left hr ht,hi]⟩,h5.trans hj,hg',hk''⟩
  · rintro ⟨⟨hk,hk',hj',hi⟩,hj,hg',hk''⟩
    let r (t : ℝ) := 1+2*t
    let u (t : ℝ) := 1/2+t
    let b (t : ℝ) := max (max (r t) (max (W*r t) (u t+E*r t))) (2*s*u t)+t
    let y (t : ℝ) := 2*b t+D*r t
    let z (t : ℝ) := Z s (y t) (b t)+t
    let a (t : ℝ) := A s c (y t) (z t) (b t)+t
    let j (t : ℝ) := a t+2*c*z t+G*r t
    have cr : Continuous r := by unfold r; fun_prop
    have cb : Continuous b := by unfold b u; fun_prop
    have cy : Continuous y := by unfold y; fun_prop
    have cz : Continuous z := by unfold z Z; fun_prop
    have ca : Continuous a := by unfold a A; fun_prop
    have cj : Continuous j := by unfold j; fun_prop
    have r0 : r 0 = 1 := by simp [r]
    have b0 : b 0 = h := by
      simp only [b,r0,u,add_zero,mul_one]
      apply max_eq_left
      exact le_trans (by linarith : 2*s*(1/2) ≤ 1) (le_max_left _ _)
    have y0 : y 0 = d := by simp [y,b0,r0,d]
    have z0 : z 0 = z₀ := by simp [z,y0,b0,z₀]
    have a0 : a 0 = a₀ := by simp [a,y0,z0,b0,a₀]
    have j0 : j 0 = a₀+2*c*z₀+G := by simp [j,a0,z0,r0]
    suffices ev : ∀ᶠ _t in 𝓝[>] (0:ℝ), ∃ σ ρ δ b z a, Ledger s c W E D G T K g σ ρ δ b z a from
      ev.exists.choose_spec
    filter_upwards [self_mem_nhdsWithin,
      perturb (f := fun t => 20*b t) (by fun_prop) (b := K) (by simpa only [b0] using hk),
      perturb (f := fun t => b t+D*r t) (by fun_prop) (b := K) (by simpa only [b0,r0,mul_one] using hk'),
      perturb cj (b := g) (by rwa [j0]),
      perturb (f := fun t => 4*j t) (by fun_prop) (b := K) (by simpa only [j0] using hj'),
      perturb (f := fun t => (2*a t+5*c*z t+T*r t)/2) (by fun_prop) (b := K)
        (by simpa only [a0,z0,r0,mul_one] using hi)] with t hpos h20 hD hj1 hj4 hi'
    change 0 < t at hpos
    have hb : max (max (r t) (max (W*r t) (u t+E*r t))) (2*s*u t) < b t :=
      lt_add_of_pos_right _ hpos
    have hz : Z s (y t) (b t) < z t := lt_add_of_pos_right _ hpos
    have ha : A s c (y t) (z t) (b t) < a t := lt_add_of_pos_right _ hpos
    simp only [Z,A,max_lt_iff] at hb hz ha
    refine ⟨1+t,r t,u t,b t,z t,a t,by linarith only [hpos],?_,?_,hb.1.1,hb.1.2.1,hb.1.2.2,hb.2,
      hz.1,hz.2,ha.1,ha.2.1,ha.2.2,h20,hD,hj1,hj4,?_,hg',hk''⟩
    · unfold r; linarith only [hpos]
    · unfold u; linarith only [hpos]
    · linarith only [hi']

theorem symmetric {c W E D G T K g : ℝ}
    (hc : 1 ≤ c) (hw : 0 ≤ W) (he : 0 ≤ E) (hd : 0 ≤ D) (hg : 0 ≤ G) (ht : 0 ≤ T) :
    (∃ σ ρ δ b z a, Ledger 0 c W E D G T K g σ ρ δ b z a) ↔
    let h := H W E
    let d := 2*h+D
    let J := (1+3*c)*d+G
    let I := (2+7*c)*d+T
    max (20*h) (max (h+D) (max (4*J) (I/2))) < K ∧ J < g ∧ 0 < g ∧ 2*g ≤ K := by
  have h : 1 ≤ H W E := le_max_left _ _
  have hp : 0 ≤ 2*H W E+D := by linarith
  have ha := add_nonneg hp (mul_nonneg (by linarith : 0 ≤ c) hp)
  rw [elimination le_rfl zero_le_one hc hw he hd hg ht]
  simp only [Limits,Loss,Z,A,zero_mul,mul_zero,max_self,max_eq_left hp,max_eq_left ha]
  ring_nf

theorem normalized_lower {c W E D G T K g σ ρ δ b z a : ℝ}
    (hc : 1 ≤ c) (hw : 0 ≤ W) (he : 0 ≤ E) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (ok : Ledger 0 c W E D G T K g σ ρ δ b z a) :
    (1+3*c)*(2*H W E+D)+G < g/min σ (min ρ (2*δ)) := by
  obtain ⟨hσ,hρ,hδ,hb,hw',he',_,hz,_,ha,_,_,_,_,hj,_⟩ := ok
  let m := min σ (min ρ (2*δ))
  have m1 : 1 < m := by simp only [m,lt_min_iff]; exact ⟨hσ,hσ.trans hρ,by linarith only [hδ]⟩
  have hm : 0 < m := by linarith only [m1]
  have mr : m ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have md : m ≤ 2*δ := (min_le_right _ _).trans (min_le_right _ _)
  have hb' : H W E*m < b := by
    rw [H,max_mul_of_nonneg _ _ hm.le,max_mul_of_nonneg _ _ hm.le,one_mul]
    exact max_lt (mr.trans_lt hb) (max_lt ((mul_le_mul_of_nonneg_left mr hw).trans_lt hw')
      (by linarith only [md,he',mul_le_mul_of_nonneg_left mr he]))
  have hd' : (2*H W E+D)*m < 2*b+D*ρ := by
    linarith only [hb',mul_le_mul_of_nonneg_left mr hd]
  rw [lt_div_iff₀ hm]
  linarith only [ha,hj,hd',mul_le_mul_of_nonneg_left (hd'.trans hz).le (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_left mr hg]

theorem open_infimum {c W E D G T ε : ℝ}
    (hc : 1 ≤ c) (hw : 0 ≤ W) (he : 0 ≤ E) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (ht : 0 ≤ T) (hε : 0 < ε) :
    let J := (1+3*c)*(2*H W E+D)+G
    ∃ (K : ℕ) (g σ ρ δ b z a : ℝ), Ledger 0 c W E D G T K g σ ρ δ b z a ∧
      J < g/min σ (min ρ (2*δ)) ∧ g/min σ (min ρ (2*δ)) ≤ g ∧ J < g ∧ g < J+ε := by
  intro J
  let g := J+ε/2
  have hh : 1 ≤ H W E := le_max_left _ _
  have hp : 0 < g := by
    unfold g J
    have : 0 < H W E := by linarith
    have : 0 < c := by linarith
    positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (max (max (20*H W E) (max (H W E+D)
    (max (4*J) (((2+7*c)*(2*H W E+D)+T)/2)))) (2*g))
  rw [max_lt_iff] at hK
  have hj : J < g := by unfold g; linarith
  obtain ⟨σ,ρ,δ,b,z,a,ok⟩ := (symmetric hc hw he hd hg ht (K := K) (g := g)).mpr
    ⟨hK.1,hj,hp,hK.2.le⟩
  refine ⟨K,g,σ,ρ,δ,b,z,a,ok,normalized_lower hc hw he hd hg ok,?_,hj,by unfold g; linarith⟩
  apply div_le_self hp.le
  obtain ⟨h1,h2,h3,_⟩ := ok
  exact le_min h1.le (le_min (h1.trans h2).le (by linarith))

theorem sample_160 :
    H 0 1 = 3/2 ∧ Ledger 1 1 0 1 0 0 0 160 80 (101/100) (102/100) (51/100)
      (8/5) (13/2) (53/2) ∧ ¬(4*(4*8+2*8) < (160:ℝ)) := by
  norm_num [H,Ledger,max_def]

-- The single-copy system still fails at a polynomial budget, even without σ.
theorem single_copy_barrier {b δ z a c g K : ℝ}
    (hc : 1 ≤ c) (hδ : 1/2 < δ) (hb : δ < b) (hz : 2*b < z)
    (ha : 2*b+c*z < a) (hj : a+2*c*z < g) (hk : 2*g ≤ K) :
    1+3*c < g ∧ 2 < K := by
  have : c < c*z := by nlinarith
  constructor <;> linarith

theorem descriptor_count (P : ℕ → ℝ) (h : ∀ i, 2*P (i+1) ≤ P i)
    (hp : ∀ i, 0 ≤ P i) (l : ℕ) (c D : ℝ) (hc : 0 < c) (hd : 0 < D) :
    (∑ i ∈ range l, P i) ≤ 2*P 0 ∧
    D+c*D = (1+c)*D ∧ (1+c)*D < (1+3*c)*D := by
  have aux : (∑ i ∈ range l, P i) + 2*P l ≤ 2*P 0 := by
    induction l with
    | zero => simp
    | succ i ih => rw [sum_range_succ]; linarith [h i]
  exact ⟨by linarith [hp l],by ring,by nlinarith⟩

end RhoFloor.Track101
