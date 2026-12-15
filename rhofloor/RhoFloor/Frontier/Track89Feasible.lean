module

public import RhoFloor.Frontier.Track89Path

@[expose] public section
namespace RhoFloor.Track89

open Finset
noncomputable section
variable {n r : ℕ} (Y : Fin n → Fin n → Bit)

def corrected (a b c : Wire n r) :=
  average (tensor seedWeight) (fun x => spinAt a x * spinAt b x * spinAt c x) +
    (extended (hyperLaw r Y) {a,b,c} - initialThree {a,b,c})

theorem prescribed (a b c : Wire n r) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    corrected Y a b c = extended (hyperLaw r Y) {a,b,c} := by
  classical
  simp [corrected,initialThree,hab,hac,hbc,mul_assoc]

theorem same_block (a b c : Wire n r) (h : a.1 = b.1) :
    corrected Y a b c = average (tensor seedWeight) (fun x => spinAt a x * spinAt b x * spinAt c x) := by
  suffices e : extended (hyperLaw r Y) {a,b,c} = initialThree {a,b,c} by
    rw [corrected,e,sub_self,add_zero]
  by_cases hab : a = b
  · by_contra he
    obtain ⟨u,v,w,t,s,hg,hs,hc,_⟩ := changed_support (hyperLaw r Y) _ he
    obtain ⟨_,_,_,_,_,uv,uw,vw,_⟩ := (hyperLaw r Y).layout hg
    have hm (z) := (Set.ext_iff.mp hs z).mpr
    have hu := hm u (by simp)
    have hv := hm v (by simp)
    have ht := hm t (by simp)
    simp at hu hv ht
    grind
  exact product_unchanged (hyperLaw r Y) _ _ _ hab h

theorem lifted_parity (a b c w : Wire n r) (s : ℝ) (hg : pathGate Y a b c s) :
    corrected Y a b w = s*(hyperLaw r Y).corr c w := by
  obtain ⟨ma,mb,mc,_,_,ab,ac,bc,_⟩ := (hyperLaw r Y).layout hg
  have hab : a ≠ b := fun e => ab (congrArg _ e)
  by_cases ha : w = a
  · subst w
    rw [show corrected Y a b a = corrected Y a a b by
      rw [corrected,corrected,show ({a,b,a} : Set (Wire n r)) = {a,a,b} by ext; simp; grind]
      congr 2; funext; ring,
      same_block Y a a b rfl,(hyperLaw r Y).independent c a mc ac.symm,mul_zero]
    simp only [← pow_two,spinAt,spin_unit,one_mul]
    exact (hyperLaw r Y).fair b mb
  by_cases hb : w = b
  · subst w
    rw [show corrected Y a b b = corrected Y b b a by
      rw [corrected,corrected,show ({a,b,b} : Set (Wire n r)) = {b,b,a} by ext; simp; grind]
      congr 2; funext; ring,
      same_block Y b b a rfl,(hyperLaw r Y).independent c b mc bc.symm,mul_zero]
    simp only [← pow_two,spinAt,spin_unit,one_mul]
    exact (hyperLaw r Y).fair a ma
  rw [prescribed Y _ _ _ hab (Ne.symm ha) (Ne.symm hb)]
  exact lifted_tree (hyperLaw r Y) _ _ _ _ _ hg ha hb

def probThree (a b c : Wire n r) (x y z : ℝ) :=
  let P := hyperLaw r Y
  (1+x*P.mean a+y*P.mean b+z*P.mean c+x*y*P.corr a b+
    x*z*P.corr a c+y*z*P.corr b c+x*y*z*corrected Y a b c)/8

theorem base_probability (a b c : Wire n r) (x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1)
    (hz : z^2 = 1) (he : extended (hyperLaw r Y) {a,b,c} = initialThree {a,b,c}) :
    0 ≤ probThree Y a b c x y z := by
  have pos (w : Wire n r) (t : ℝ) (ht : t^2 = 1) (u : Draw n r) : 0 ≤ 1+t*spinAt w u := by
    rcases sq_eq_one_iff.mp (show (t*spinAt w u)^2 = 1 by rw [mul_pow,ht,spinAt,spin_unit,one_mul])
      with h|h <;> linarith
  let p : Draw n r → ℝ := tensor seedWeight
  have hs := average_nonneg p (fun u =>
    (1+x*spinAt a u)*(1+y*spinAt b u)*(1+z*spinAt c u))
    (fun _ => prod_nonneg fun _ _ => seed_pos _)
    (fun u => mul_nonneg (mul_nonneg (pos a x hx u) (pos b y hy u)) (pos c z hz u))
  have h1 : ∑ u, p u = 1 := tensor_one _ seed_normal
  apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 8)
  rw [corrected,he,sub_self,add_zero]
  simp only [hyperLaw,average,Finset.mul_sum]
  rw [← h1]
  simp only [← sum_add_distrib]
  apply le_of_le_of_eq hs
  apply sum_congr rfl
  intro u _
  unfold p
  ring


theorem order_triple {W : Type} (P : W → W → W → Prop)
    (h : ∀ x y z, P x y z → P y x z) (g : ∀ x y z, P x y z → P x z y)
    {a b c u v w : W} (e : ({a,b,c} : Set W) = {u,v,w}) (hu : u ≠ v)
    (hv : u ≠ w) (hw : v ≠ w) (hp : P u v w) : P a b c := by
  have hm (x) := (Set.ext_iff.mp e x).mpr
  have h₁ := hm u (by simp)
  have h₂ := hm v (by simp)
  have h₃ := hm w (by simp)
  simp at h₁ h₂ h₃
  have p₁ := h _ _ _ hp
  have p₂ := g _ _ _ hp
  have p₃ := h _ _ _ p₂
  have p₄ := g _ _ _ p₁
  have p₅ := h _ _ _ p₄
  grind

theorem hyper_sa (a b c : Wire n r) (x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    0 ≤ probThree Y a b c x y z := by
  by_cases e : extended (hyperLaw r Y) {a,b,c} = initialThree {a,b,c}
  · exact base_probability Y _ _ _ _ _ _ hx hy hz e
  let P := hyperLaw r Y
  obtain ⟨u,v,d,w,s,hg,he,hw,ht⟩ := changed_support P _ e
  obtain ⟨mu,mv,md,_,_,uv,ud,vd,hs⟩ := P.layout hg
  have hu : u ≠ v := fun h => uv (congrArg _ h)
  have uw : u ≠ w := fun h => ud ((congrArg P.color h).trans hw.symm)
  have vw : v ≠ w := fun h => vd ((congrArg P.color h).trans hw.symm)
  let R (i j k : Wire n r) := ∀ l m o : ℝ, l^2 = 1 → m^2 = 1 → o^2 = 1 →
    0 ≤ probThree Y i j k l m o
  have sym (i j : Wire n r) : P.corr i j = P.corr j i := by
    simp only [P,hyperLaw,mul_comm (spinAt i _) (spinAt j _)]
  suffices R a b c from this x y z hx hy hz
  apply order_triple R _ _ he hu uw vw
  · intro l m o hl hm ho
    unfold probThree
    rw [prescribed _ _ _ _ hu uw vw]
    rw [he] at ht
    change 0 ≤ (1+l*P.mean u+m*P.mean v+o*P.mean w+l*m*P.corr u v+
      l*o*P.corr u w+m*o*P.corr v w+l*m*o*extended P {u,v,w})/8
    rw [ht,P.fair u mu,P.fair v mv,P.independent u v mu uv,
      P.independent u w mu (by rwa [← hw]),P.independent v w mv (by rwa [← hw])]
    convert triple_probability (P.mean w) (P.corr d w) l m o s
      (fourier_budget _ _ (P.valid d w md)) hl hm ho hs using 1
    ring
  · intro i j k h l m o hl hm ho
    have eq : corrected Y j i k = corrected Y i j k := by
      rw [corrected,corrected,Set.insert_comm j i]
      congr 2; funext; ring
    convert h m l o hm hl ho using 1
    simp only [probThree,eq,show (hyperLaw r Y).corr j i = _ from sym j i]
    ring
  intro i j k h l m o hl hm ho
  have eq : corrected Y i k j = corrected Y i j k := by
    rw [corrected,corrected,show ({i,k,j} : Set (Wire n r)) = {i,j,k} by ext; simp; grind]
    congr 2; funext; ring
  convert h l o m hl ho hm using 1
  simp only [probThree,eq,show (hyperLaw r Y).corr k j = _ from sym k j]
  ring
