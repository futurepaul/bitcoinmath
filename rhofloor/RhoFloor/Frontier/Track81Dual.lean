module

public import RhoFloor.Frontier.Track81Records

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

variable {α X Y : Type}

/-- A positive normalized rational functional on a finite sample space. -/
structure Law (X : Type) where
  e : (X → ℚ) → ℚ
  const (c : ℚ) : e (fun _ => c) = c
  add (f g : X → ℚ) : e (fun x => f x + g x) = e f + e g
  mul (c : ℚ) (f : X → ℚ) : e (fun x => c * f x) = c * e f
  mono {f g : X → ℚ} : (∀ x, f x ≤ g x) → e f ≤ e g

def Law.push (d : Law X) (f : X → Y) : Law Y where
  e g := d.e fun x => g (f x)
  const := d.const
  add _ _ := d.add _ _
  mul _ _ := d.mul _ _
  mono h := d.mono fun _ => h _

def spins (i : α) (x : Cube α) := sign (x i)
def prodSpin (i j : Option α) (x : Cube α) := liftSign x i * liftSign x j

def Dual (f : Cube α → Bool) (d : Law (Cube α)) (t : ℚ) :=
  0 ≤ t ∧ (∀ i j, d.e (fun x => sign (f x) * prodSpin i j x) = 0) ∧
    ∀ i, |d.e (spins i)| ≤ t

def Offset (f : Cube α → Bool) (q a : Poly α) :=
  ∀ x, 1 ≤ sign (f x) * evalQ q x + evalQ a x

def IsLin (a : Poly α) := ∀ z ∈ a, ∃ i, z.2 = (none,some i)
def Centered (a : Poly α) := ∀ z ∈ a, z.2.1 ≠ z.2.2

def Primal (f : Cube α → Bool) (b : ℚ) :=
  ∃ q a, IsLin a ∧ Offset f q a ∧ cost a = b

def Optimum (f : Cube α → Bool) (b t : ℚ) :=
  Primal f b ∧ (∃ d, Dual f d t) ∧
    (∀ b', Primal f b' → b ≤ b') ∧ (∀ d t', Dual f d t' → t ≤ t') ∧
    b = 1/t ∧ 1 ≤ b

theorem value_bound (a : Terms α) (v : Vec α) (hv : ∀ i, v i ^ 2 = 1) :
    |value a v| ≤ cost a := by
  induction a with
  | nil => simp [value,cost]
  | cons z a ih =>
    have he (i) : |v i| = 1 := by
      rcases sq_eq_one_iff.mp (hv i) with h|h <;> simp [h]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul,abs_mul,he,he,mul_one,mul_one]) ih)

theorem no_small_offset {f : Cube α → Bool} (hf : ¬DegreeTwo f)
    {q a : Poly α} (h : Offset f q a) : 1 ≤ cost a := by
  by_contra! he
  refine hf ⟨scaleQ (1-cost a)⁻¹ q,fun x => ?_⟩
  rw [scale_eval,mul_left_comm,le_inv_mul_iff₀ (sub_pos.mpr he)]
  have hh : evalQ a x ≤ cost a :=
    (le_abs_self _).trans (value_bound a _ (lift_square x))
  linarith only [hh,h x]

theorem dual_annihilation {f : Cube α → Bool} {d : Law (Cube α)} {t : ℚ}
    (hd : Dual f d t) (q : Poly α) :
    d.e (fun x => sign (f x) * evalQ q x) = 0 := by
  induction q with
  | nil => simp [evalQ,value,d.const]
  | cons z q ih =>
    have he (x) : sign (f x) * evalQ (z::q) x =
        z.1 * (sign (f x) * prodSpin z.2.1 z.2.2 x) + sign (f x) * evalQ q x := by
      simp only [evalQ,value,List.map_cons,List.sum_cons,prodSpin]; ring
    simp_rw [he]
    rw [d.add,d.mul,hd.2.1,ih,mul_zero,add_zero]

theorem weak_duality {f : Cube α → Bool} {d : Law (Cube α)} {b t : ℚ}
    (hp : Primal f b) (hd : Dual f d t) : 1 ≤ b*t := by
  obtain ⟨q,a,hl,hm,rfl⟩ := hp
  have low := d.mono hm
  rw [d.const,d.add,dual_annihilation hd,zero_add] at low
  apply low.trans
  clear low hm
  induction a with
  | nil => rw [show evalQ ([] : Poly α) = fun _ => 0 from rfl,d.const]; simp [cost]
  | cons z a ih =>
    obtain ⟨i,hi⟩ := hl z (by simp)
    have he : evalQ (z::a) = fun x => z.1 * spins i x + evalQ a x := by
      funext x; simp [evalQ,value,hi,liftSign,spins]
    rw [he]
    rw [d.add,d.mul,show cost (z::a) = |z.1| + cost a from rfl,add_mul]
    refine add_le_add ((le_abs_self _).trans ?_) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd.2.2 i) (abs_nonneg _)

theorem matching_bounds {f : Cube α → Bool} {d : Law (Cube α)} {b t : ℚ}
    (hp : Primal f b) (hd : Dual f d t) (hb : 1 ≤ b) (he : b*t = 1) : Optimum f b t := by
  have ht : 0 < t := hd.1.lt_of_ne (by intro h; rw [← h,mul_zero] at he; contradiction)
  refine ⟨hp,⟨d,hd⟩,fun b' h => ?_,fun d' t' h => ?_,(eq_div_iff ht.ne').mpr he,hb⟩
  · exact le_of_mul_le_mul_right (he.le.trans (weak_duality h hd)) ht
  exact le_of_mul_le_mul_left (he.le.trans (weak_duality hp h)) (by linarith : 0 < b)

theorem zero_bias_barrier {f : Cube α → Bool} {d : Law (Cube α)}
    (hd : Dual f d 0) (b : ℚ) : ¬Primal f b := by
  intro h
  have := weak_duality h hd; linarith

theorem uniform_pair_barrier {f : Cube α → Bool} {d : Law (Cube α)}
    (hd : Dual f d 0) (hu : ∀ i j, i ≠ j → d.e (prodSpin i j) = 0)
    {q a : Poly α} (hc : Centered a) : ¬Offset f q a := by
  intro h
  have low := d.mono h
  rw [d.const,d.add,dual_annihilation hd,zero_add] at low
  suffices hz : d.e (evalQ a) = 0 by change 1 ≤ d.e (evalQ a) at low; linarith
  clear h low
  induction a with
  | nil => exact d.const 0
  | cons z a ih =>
    have he : evalQ (z::a) = fun x => z.1 * prodSpin z.2.1 z.2.2 x + evalQ a x := by
      funext x; simp [evalQ,value,prodSpin,mul_assoc]
    rw [he,d.add,d.mul,hu _ _ (hc z (by simp)),ih (fun u h => hc u (by simp [h]))]
    simp
