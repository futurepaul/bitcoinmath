module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

variable {I K X : Type}

def Supported (d : Law X) (F : X → Prop) :=
  ∀ f g : X → ℚ, (∀ x, F x → f x ≤ g x) → d.e f ≤ d.e g

theorem supported_point (d : Law X) {F : X → Prop} (h : Supported d F) :
    ∃ x, F x := by
  by_contra! he
  have hh := h (fun _ => 1) (fun _ => 0) (by intro x hx; exact (he x hx).elim)
  rw [d.const,d.const] at hh; linarith

def Law.tilt (d : Law X) (w : X → ℚ) (hp : ∀ x, 0 ≤ w x) (hm : d.e w = 1) : Law X where
  e f := d.e fun x => w x * f x
  const c := by simp only [mul_comm _ c,d.mul,hm,mul_one]
  add f g := by simp only [mul_add,d.add]
  mul c f := by simp only [mul_left_comm (w _) c,d.mul]
  mono h := d.mono fun x => mul_le_mul_of_nonneg_left (h x) (hp x)

def Law.tensor (d : Law I) (e : Law K) : Law (I × K) where
  e f := d.e fun x => e.e fun y => f (x,y)
  const c := by simp only [e.const,d.const]
  add f g := by simp only [e.add,d.add]
  mul c f := by simp only [e.mul,d.mul]
  mono h := d.mono fun x => e.mono fun y => h (x,y)

def weightGate (f : Cube I → Bool) (b : Bool) (x : Cube I) := 1 + sign b * sign (f x)

theorem matching_fiber {t : ℚ} {f : Cube I → Bool} {d : Law (Cube I)}
    (hd : Dual f d t) (b : Bool) :
    ∃ u : Law (Cube I), Supported u (fun x => f x = b) ∧
      ∀ i j, u.e (prodSpin i j) = d.e (prodSpin i j) := by
  have hp (x) : 0 ≤ weightGate f b x := by unfold weightGate; cases b <;> cases f x <;> norm_num [sign]
  have hz : d.e (fun x => sign (f x)) = 0 := by
    simpa [prodSpin,liftSign] using hd.2.1 none none
  have hm : d.e (weightGate f b) = 1 := by
    change d.e (fun x => 1 + sign b * sign (f x)) = _
    rw [d.add,d.const,d.mul,hz,mul_zero,add_zero]
  refine ⟨d.tilt _ hp hm,fun u v h => d.mono fun x => ?_,fun i j => ?_⟩
  · by_cases he : f x = b
    · exact mul_le_mul_of_nonneg_left (h x he) (hp x)
    have e : weightGate f b x = 0 := by
      unfold weightGate; cases b <;> cases h' : f x <;> simp_all [sign]
    simp [e]
  simp only [Law.tilt,weightGate,add_mul,one_mul,mul_assoc,d.add,d.mul,hd.2.1,mul_zero,add_zero]

def Balanced (d : Law (Cube I)) := ∀ i, d.e (spins i) = 0

def Matches (d e : Law (Cube I)) :=
  Balanced d ∧ Balanced e ∧ ∀ i j, d.e (prodSpin (some i) (some j)) =
    e.e (prodSpin (some i) (some j))

def socket (i : Option I) (x : Cube I) := i.elim (0:ℚ) (fun j => spins j x)

def link (i : Option I) (j : Option K) (z : Cube I × Cube K) :=
  1 + socket i z.1 * socket j z.2

def joinCube (z : Cube I × Cube K) : Cube (I ⊕ K) := Sum.elim z.1 z.2

def joinEvent (F : Cube I → Prop) (G : Cube K → Prop) (i : Option I) (j : Option K)
    (z : Cube (I ⊕ K)) :=
  F (z ∘ Sum.inl) ∧ G (z ∘ Sum.inr) ∧ link i j (z ∘ Sum.inl,z ∘ Sum.inr) ≠ 0

private theorem socket_zero {d : Law (Cube I)} (hd : Balanced d) (i : Option I) :
    d.e (socket i) = 0 := by
  cases i with
  | none => exact d.const 0
  | some i => exact hd i

theorem link_pos (i : Option I) (j : Option K) (z : Cube I × Cube K) :
    0 ≤ link i j z := by
  cases i with
  | none => simp [link,socket]
  | some i =>
    cases j with
    | none => simp [link,socket]
    | some j =>
      change 0 ≤ 1 + sign (z.1 i) * sign (z.2 j)
      cases z.1 i <;> cases z.2 j <;> norm_num [sign]

theorem link_mass (d : Law (Cube I)) (e : Law (Cube K)) (he : Balanced e)
    (i : Option I) (j : Option K) : (d.tensor e).e (link i j) = 1 := by
  simp only [Law.tensor,link,e.add,e.const,e.mul,socket_zero he,mul_zero,add_zero,d.const]

def glue (d : Law (Cube I)) (e : Law (Cube K)) (he : Balanced e)
    (i : Option I) (j : Option K) :=
  (((d.tensor e).tilt (link i j) (link_pos i j) (link_mass d e he i j))).push joinCube

theorem glue_support {d : Law (Cube I)} {e : Law (Cube K)} {F G}
    (hd : Supported d F) (hs : Supported e G) (he : Balanced e) (i : Option I) (j : Option K) :
    Supported (glue d e he i j) (joinEvent F G i j) := by
  intro f g h
  apply hd
  intro x hx
  apply hs
  intro y hy
  by_cases hz : link i j (x,y) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h _ ⟨hx,hy,hz⟩) (link_pos ..)

theorem glue_tensor (d : Law (Cube I)) (e : Law (Cube K)) (he : Balanced e)
    (i : Option I) (j : Option K) (u : Cube I → ℚ) (v : Cube K → ℚ) :
    (glue d e he i j).e (fun x => u (x ∘ Sum.inl) * v (x ∘ Sum.inr)) =
      e.e v * d.e u + e.e (fun y => socket j y * v y) * d.e (fun x => socket i x * u x) := by
  have eq (x y) : link i j (x,y) * (u x * v y) =
      u x * v y + (socket i x * u x) * (socket j y * v y) := by unfold link; ring
  change d.e (fun x => e.e (fun y => link i j (x,y) * (u x * v y))) = _
  simp only [eq,e.add,e.mul]
  rw [d.add]
  congr 1 <;> rw [← d.mul] <;> congr 1 <;> funext x <;> ring
