module

public import RhoFloor.Frontier.Track89Opposite

@[expose] public section
namespace RhoFloor.Track89

noncomputable section

/-- The colors index independent blocks. A product gate uses just one
color. A mask is private to an entry, which has at most one mask per color. -/
structure PathLaw (W C I : Type) where
  color : W → C
  entry : W → I
  mask : W → Prop
  gate : W → W → W → ℝ → Prop
  mean : W → ℝ
  corr : W → W → ℝ
  old : Set W → ℝ
  layout : ∀ {a b c s}, gate a b c s →
    mask a ∧ mask b ∧ mask c ∧ entry a = entry c ∧ entry b = entry c ∧
    color a ≠ color b ∧ color a ≠ color c ∧ color b ≠ color c ∧ s^2 = 1
  privateSlot : ∀ a b, mask a → mask b → entry a = entry b → color a = color b → a = b
  unique : ∀ {a b c s x y z t}, gate a b c s → gate x y z t →
    x ∈ ({a,b,c} : Set W) → y ∈ ({a,b,c} : Set W) → z ∈ ({a,b,c} : Set W) ∧ s = t
  fair : ∀ a, mask a → mean a = 0
  unit : ∀ a, corr a a = 1
  independent : ∀ a w, mask a → color a ≠ color w → corr a w = 0
  centered : ∀ a b w, mask a → mask b → color a ≠ color b → w ≠ a → w ≠ b → old {a,b,w} = 0
  valid : ∀ c w, mask c → ∀ u v : ℝ, u^2 = 1 → v^2 = 1 → 0 ≤ 1+u*mean w+v*corr c w

variable {W C I : Type} (P : PathLaw W C I)

def forced (S : Set W) (t : ℝ) := ∃ a b c w s, P.gate a b c s ∧ w ≠ a ∧ w ≠ b ∧
  S = {a,b,w} ∧ t = s*P.corr c w

private theorem forced_left (S : Set W) (t u : ℝ) (ht : forced P S t) (hu : forced P S u)
    (hne : t ≠ 0) : t = u := by
  obtain ⟨a,b,c,w,s,hg,ha,hb,rfl,rfl⟩ := ht
  obtain ⟨x,y,z,v,q,hj,hx,hy,he,rfl⟩ := hu
  obtain ⟨ma,mb,mc,ea,eb,ab,ac,bc,_⟩ := P.layout hg
  obtain ⟨mx,my,_,ex,ey,xy,xz,yz,_⟩ := P.layout hj
  have cw : P.color c = P.color w := by
    by_contra h
    exact hne (by rw [P.independent c w mc h,mul_zero])
  have hm (d : W) : (d = a ∨ d = b ∨ d = w) ↔ (d = x ∨ d = y ∨ d = v) := by
    simpa using Set.ext_iff.mp he d
  have xm := (hm x).mpr (by simp)
  have ym := (hm y).mpr (by simp)
  have vm := (hm v).mpr (by simp)
  have wx : x = w → w = c := by
    rintro rfl
    apply P.privateSlot _ _ mx mc _ cw.symm
    rcases ym with rfl|rfl|rfl <;> grind
  have wy : y = w → w = c := by
    rintro rfl
    apply P.privateSlot _ _ my mc _ cw.symm
    rcases xm with rfl|rfl|rfl <;> grind
  obtain ⟨hz,rfl⟩ := P.unique hg hj (by simp; grind) (by simp; grind)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  by_cases h : w = c
  · have hv : v = z := by grind
    rw [h,hv,P.unit,P.unit]
  have hv : v = w := by grind
  have heq : z = c := by grind
  rw [hv,heq]

theorem forced_consistent (S : Set W) (t u : ℝ) (ht : forced P S t) (hu : forced P S u) :
    t = u := by
  by_cases h : t = 0
  · by_cases g : u = 0
    · exact h.trans g.symm
    exact (forced_left P S u t hu ht g).symm
  exact forced_left P S t u ht hu h

def extended (S : Set W) : ℝ := by
  classical
  exact if h : ∃ t, forced P S t then h.choose else P.old S

theorem lifted_tree (a b c w : W) (s : ℝ) (h : P.gate a b c s) (ha : w ≠ a) (hb : w ≠ b) :
    extended P {a,b,w} = s * P.corr c w := by
  have ht : forced P {a,b,w} (s*P.corr c w) := ⟨a,b,c,w,s,h,ha,hb,rfl,rfl⟩
  have he := Exists.intro _ ht
  rw [extended,dite_eq_left he]
  exact forced_consistent P _ _ _ he.choose_spec ht


theorem changed_support (S : Set W) (h : extended P S ≠ P.old S) :
    ∃ a b c w s, P.gate a b c s ∧ S = {a,b,w} ∧ P.color c = P.color w ∧
      extended P S = s*P.corr c w := by
  classical
  unfold extended at h
  split at h
  · rename_i he
    obtain ⟨a,b,c,w,s,hg,ha,hb,rfl,ht⟩ := he.choose_spec
    obtain ⟨ma,mb,mc,_,_,ab,_⟩ := P.layout hg
    refine ⟨a,b,c,w,s,hg,rfl,?_,lifted_tree P _ _ _ _ _ hg ha hb⟩
    by_contra hc
    exact h (ht.trans (by rw [P.independent _ _ mc hc,mul_zero,P.centered _ _ _ ma mb ab ha hb]))
  exact False.elim (h rfl)

theorem product_unchanged (x y w : W) (hxy : x ≠ y) (hc : P.color x = P.color y) :
    extended P {x,y,w} = P.old {x,y,w} := by
  by_contra h
  obtain ⟨a,b,c,v,s,hg,he,hv,_⟩ := changed_support P _ h
  have hx : x ∈ ({a,b,v} : Set W) := he ▸ (by simp : x ∈ ({x,y,w} : Set W))
  have hy : y ∈ ({a,b,v} : Set W) := he ▸ (by simp : y ∈ ({x,y,w} : Set W))
  obtain ⟨_,_,_,_,_,ab,ac,bc,_⟩ := P.layout hg
  simp at hx hy
  grind

def fourierThree (a b w : W) (x y z : ℝ) :=
  (1 + x*P.mean a + y*P.mean b + z*P.mean w + x*y*P.corr a b + x*z*P.corr a w +
    y*z*P.corr b w + x*y*z*extended P {a,b,w})/8

theorem changed_positive (S : Set W) (h : extended P S ≠ P.old S) :
    ∃ a b w, S = {a,b,w} ∧ ∀ x y z : ℝ, x^2 = 1 → y^2 = 1 → z^2 = 1 →
      0 ≤ fourierThree P a b w x y z := by
  obtain ⟨a,b,c,w,s,hg,rfl,hc,he⟩ := changed_support P _ h
  obtain ⟨ma,mb,mc,_,_,ab,ac,bc,hs⟩ := P.layout hg
  refine ⟨a,b,w,rfl,?_⟩
  intro x y z hx hy hz
  rw [fourierThree,P.fair a ma,P.fair b mb,P.independent a b ma ab,
    P.independent a w ma (by rwa [← hc]),P.independent b w mb (by rwa [← hc]),he]
  convert triple_probability (P.mean w) (P.corr c w) x y z s
    (fourier_budget _ _ (P.valid c w mc)) hx hy hz hs using 1
  ring

theorem hyperbola_extension :
    ∃ T : Set W → ℝ,
    (∀ a b c w s, P.gate a b c s → w ≠ a → w ≠ b → T {a,b,w} = s * P.corr c w) ∧
    (∀ x y w, x ≠ y → P.color x = P.color y → T {x,y,w} = P.old {x,y,w}) ∧
    (∀ S, T S ≠ P.old S → ∃ a b w, S = {a,b,w} ∧
      ∀ x y z : ℝ, x^2 = 1 → y^2 = 1 → z^2 = 1 → 0 ≤ fourierThree P a b w x y z) :=
  ⟨extended P,lifted_tree P,product_unchanged P,changed_positive P⟩
