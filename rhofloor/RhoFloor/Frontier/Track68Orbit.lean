module

public import RhoFloor.Frontier.Track68Rank

/-! The fixed-point obstruction in characteristic two. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

variable {n : ℕ} {G : Type} [Group G]

abbrev Action (G : Type) [Group G] (n : ℕ) := G →* Equiv.Perm (Fin n)
abbrev Pair (n : ℕ) := Input n × Input n

theorem odd_cast {d : ℕ} (h : Odd d) : (d : Bit) = 1 := by
  obtain ⟨k,rfl⟩ := h
  simp [two_mul, CharTwo.add_self_eq_zero]

variable (ρ : Action G n)

def move (g : G) (x : Input n) : Input n := fun i => x ((ρ g).symm i)

@[simp] theorem move_one (x : Input n) : move ρ 1 x = x := by
  funext i
  simp [move]
  rfl

theorem move_mul (g h : G) (x : Input n) :
    move ρ (g*h) x = move ρ g (move ρ h x) := by
  funext i
  simp [move]
  rfl

@[simp] theorem move_at (g : G) (x : Input n) (i : Fin n) : move ρ g x (ρ g i) = x i :=
  congrArg x ((ρ g).symm_apply_apply i)

def shift (g : G) (z : Pair n) : Pair n := (move ρ g z.1, move ρ g z.2)

@[simp] theorem shift_one (z : Pair n) : shift ρ 1 z = z := by simp [shift]
theorem shift_mul (g h : G) (z : Pair n) : shift ρ (g*h) z = shift ρ g (shift ρ h z) := by
  simp [shift, move_mul]

def Preserves (f : Input n → Bit) := ∀ g x, f (move ρ g x) = f x

def Invariant (P : Kernel n) := ∀ g i x y, P (ρ g i) (move ρ g x) (move ρ g y) = P i x y

def HasFixed (f : Input n → Bit) := ∃ P ∈ MKW f, Invariant ρ P

def orbit (z : Pair n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ g, shift ρ g z = z ∧ ρ g i = j

theorem mem_orbit {z : Pair n} {i j : Fin n} :
    j ∈ orbit ρ z i ↔ ∃ g, shift ρ g z = z ∧ ρ g i = j := by
  classical
  simp [orbit]

theorem self_mem (z : Pair n) (i : Fin n) : i ∈ orbit ρ z i :=
  (mem_orbit ρ).mpr ⟨1, by simp, by simp⟩

theorem orbit_eq {z : Pair n} {i j : Fin n} : orbit ρ z j = orbit ρ z i ↔ j ∈ orbit ρ z i := by
  constructor
  · exact fun e => e ▸ self_mem ρ z j
  · intro h
    obtain ⟨g,hg,rfl⟩ := (mem_orbit ρ).mp h
    ext k
    rw [mem_orbit, mem_orbit]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a*g, by rw [shift_mul, hg, ha], by rw [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨a,ha,rfl⟩
      have hi : shift ρ g⁻¹ z = z := by
        calc
          _ = shift ρ g⁻¹ (shift ρ g z) := by rw [hg]
          _ = _ := by rw [← shift_mul, inv_mul_cancel, shift_one]
      exact ⟨a*g⁻¹, by rw [shift_mul, hi, ha], by simp⟩

theorem orbit_bits {z : Pair n} {i j : Fin n} (h : j ∈ orbit ρ z i) :
    z.1 j = z.1 i ∧ z.2 j = z.2 i := by
  obtain ⟨g,hg,rfl⟩ := (mem_orbit ρ).mp h
  exact ⟨(congrArg (fun p => p.1 (ρ g i)) hg).symm.trans (move_at _ _ _ _),
    (congrArg (fun p => p.2 (ρ g i)) hg).symm.trans (move_at _ _ _ _)⟩

def OddOrbit (f : Input n → Bit) := ∀ z : Pair n, f z.1 ≠ f z.2 →
  ∃ i, z.1 i ≠ z.2 i ∧ Odd (orbit ρ z i).card

variable {f : Input n → Bit}

theorem necessary (h : HasFixed ρ f) : OddOrbit ρ f := by
  obtain ⟨P,hP,hi⟩ := h
  intro z hz
  by_contra! hn
  let v := fun k => (z.1 k + z.2 k) * P k z.1 z.2
  have total : ∑ i, v i = 1 := (hP _ _).trans (bit_diff hz)
  rw [← Finset.sum_fiberwise _ (orbit ρ z), Finset.sum_eq_zero] at total
  · exact zero_ne_one total
  intro s _
  by_cases e : ∃ i, orbit ρ z i = s
  · obtain ⟨i,rfl⟩ := e
    have fiber : (Finset.univ.filter fun j => orbit ρ z j = orbit ρ z i) = orbit ρ z i := by
      ext j
      simp [orbit_eq]
    rw [fiber]
    have const : ∀ j ∈ orbit ρ z i, v j = v i := by
      intro j hj
      obtain ⟨h1,h2⟩ := orbit_bits ρ hj
      obtain ⟨g,hg,rfl⟩ := (mem_orbit ρ).mp hj
      have e := hi g i z.1 z.2
      rw [show move ρ g z.1 = z.1 from congrArg Prod.fst hg,
        show move ρ g z.2 = z.2 from congrArg Prod.snd hg] at e
      simp [v, h1, h2, e]
    rw [Finset.sum_congr rfl const, Finset.sum_const, nsmul_eq_mul]
    by_cases he : z.1 i = z.2 i
    · simp [v, he, CharTwo.add_self_eq_zero]
    · obtain ⟨d,hd⟩ := hn i he
      rw [hd, Nat.cast_add, CharTwo.add_self_eq_zero, zero_mul]
  · push Not at e
    simp [e]

def Local (f : Input n → Bit) (z : Pair n) (v : Fin n → Bit) :=
  (∑ i, (z.1 i + z.2 i) * v i = f z.1 + f z.2) ∧
  ∀ g, shift ρ g z = z → ∀ i, v (ρ g i) = v i

theorem local_exists (h : OddOrbit ρ f) (z : Pair n) : ∃ v, Local ρ f z v := by
  by_cases he : f z.1 = f z.2
  · exact ⟨0, by simp [Local, he, CharTwo.add_self_eq_zero]⟩
  obtain ⟨i,hi,ho⟩ := h z he
  refine ⟨fun j => if j ∈ orbit ρ z i then 1 else 0, ?_, ?_⟩
  · simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, bit_diff he]
    rw [show (Finset.univ.filter fun j => j ∈ orbit ρ z i) = orbit ρ z i by ext; simp]
    have hv : ∀ j ∈ orbit ρ z i, z.1 j + z.2 j = 1 := by
      intro j hj
      obtain ⟨a,b⟩ := orbit_bits ρ hj
      rw [a,b, bit_diff hi]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, Nat.smul_one_eq_cast, odd_cast ho]
  · intro g hg j
    have e := (orbit_eq ρ (i := j) (j := ρ g j) (z := z)).mpr ((mem_orbit ρ).mpr ⟨g,hg,rfl⟩)
    simp only [← orbit_eq, e]

/-- Choose one reference pair per orbit, then move each pair there. -/
theorem transports : ∃ τ : Pair n → G, ∀ z g,
    shift ρ (τ (shift ρ g z)) (shift ρ g z) = shift ρ (τ z) z := by
  let S := fun z => Set.range fun g => shift ρ g z
  have ne : ∀ z, (S z).Nonempty := fun z => ⟨_,1,rfl⟩
  let r := fun z => (ne z).some
  have hr : ∀ z, ∃ a, shift ρ a z = r z := fun z => (ne z).some_mem
  choose τ ht using hr
  refine ⟨τ, fun z g => ?_⟩
  rw [ht, ht]
  have e : S (shift ρ g z) = S z := by
    ext p
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a*g, shift_mul _ _ _ _⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a*g⁻¹, by dsimp only; rw [← shift_mul, inv_mul_cancel_right]⟩
  exact congrArg (fun s : {s : Set (Pair n) // s.Nonempty} => s.property.some)
    (show (⟨_,ne (shift ρ g z)⟩ : {s : Set (Pair n) // s.Nonempty}) = ⟨_,ne z⟩ from
      Subtype.ext e)

theorem sufficient (hf : Preserves ρ f) (ho : OddOrbit ρ f) : HasFixed ρ f := by
  choose V hv using local_exists ρ ho
  obtain ⟨τ,ht⟩ := transports ρ
  let P : Kernel n := fun i x y => V (shift ρ (τ (x,y)) (x,y)) (ρ (τ (x,y)) i)
  refine ⟨P, ?_, ?_⟩
  · intro x y
    have e := (hv (shift ρ (τ (x,y)) (x,y))).1
    rw [← Equiv.sum_comp (ρ (τ (x,y)))] at e
    simpa only [shift, move_at, hf _ _] using! e
  · intro g i x y
    let z : Pair n := (x,y)
    let a := τ (shift ρ g z)
    let b := τ z
    have he : shift ρ a (shift ρ g z) = shift ρ b z := ht z g
    have hs : shift ρ (a*g*b⁻¹) (shift ρ b z) = shift ρ b z := by
      rw [← shift_mul, inv_mul_cancel_right, shift_mul, he]
    change V (shift ρ a (shift ρ g z)) (ρ a (ρ g i)) = V (shift ρ b z) (ρ b i)
    rw [he]
    simpa using (hv _).2 _ hs (ρ b i)

theorem orbit_criterion (hf : Preserves ρ f) : HasFixed ρ f ↔ OddOrbit ρ f :=
  ⟨necessary ρ, sufficient ρ hf⟩

variable [Fintype G]

def average (P : Kernel n) : Kernel n := fun i x y => ∑ g, P (ρ g i) (move ρ g x) (move ρ g y)

theorem average_invariant (P : Kernel n) : Invariant ρ (average ρ P) := by
  intro g i x y
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulRight g) (fun a => P (ρ a i) (move ρ a x) (move ρ a y))]
  simp [move_mul]

theorem average_member (hg : Odd (Fintype.card G)) (hf : Preserves ρ f)
    {P : Kernel n} (hp : P ∈ MKW f) : average ρ P ∈ MKW f := by
  intro x y
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ g : G, ∑ i, (x i + y i) * P (ρ g i) (move ρ g x) (move ρ g y) = f x + f y := by
    intro g
    have hh := hp (move ρ g x) (move ρ g y)
    rw [← Equiv.sum_comp (ρ g)] at hh
    simpa only [move_at, hf _ _] using hh
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, odd_cast hg, one_mul]

theorem odd_fixed (hg : Odd (Fintype.card G)) (hf : Preserves ρ f) : HasFixed ρ f :=
  ⟨_, average_member ρ hg hf (cheat_member f), average_invariant ρ _⟩

def symAction (n : ℕ) : Action (Equiv.Perm (Fin n)) n := MonoidHom.id _
def allBits (x : Input n) : Bit := ∏ i, x i

theorem allBits_symmetric : Preserves (symAction n) allBits := by
  intro g x
  exact Equiv.prod_comp ((symAction n) g).symm x

theorem symmetric_obstruction (i j : Fin n) (hne : i ≠ j) :
    ¬ HasFixed (symAction n) allBits := by
  rintro ⟨P,hp,hi⟩
  let x : Input n := 1
  let y : Input n := fun k => if k = i ∨ k = j then 0 else 1
  let g := Equiv.swap i j
  have hx : move (symAction n) g x = x := rfl
  have hy : move (symAction n) g y = y := by
    funext k
    change y (Equiv.swap i j |>.symm <| k) = y k
    by_cases hki : k = i
    · simp [hki, y]
    by_cases hkj : k = j
    · simp [hkj, y]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have he := hi g i x y
  rw [hx, hy, show symAction n g i = j from Equiv.swap_apply_left i j] at he
  have hxy := hp x y
  have hy0 : allBits y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [y])
  have hx1 : allBits x = 1 := by simp [allBits, x]
  rw [hx1,hy0,add_zero, ← Finset.sum_subset (Finset.subset_univ {i,j})] at hxy
  · simp [hne, he, x, y, CharTwo.add_self_eq_zero] at hxy
  · intro k _ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    simp [x, y, h, CharTwo.add_self_eq_zero]

theorem and5_obstruction : ¬ HasFixed (symAction 5) allBits :=
  symmetric_obstruction 0 1 (by decide)

end RhoFloor.Track68
