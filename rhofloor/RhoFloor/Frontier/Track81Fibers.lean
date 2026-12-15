module

public import RhoFloor.Frontier.Track81Glue

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

theorem asymmetric {f : Four → Bool} {d : Law Four} {t : ℚ}
    (hd : Dual f d t) (q r : Poly (Fin 4)) (p : ℚ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : ∀ x, f x = false → 1 ≤ evalQ q x) (hr : ∀ x, f x = true → 1 ≤ evalQ r x) :
    ∃ x, 1 ≤ p * evalQ q x + (1-p) * evalQ r x := by
  have lower (b : Bool) (a : Poly (Fin 4)) (h : ∀ x, f x = b → 1 ≤ evalQ a x) :
      1 ≤ d.e (evalQ a) := by
    obtain ⟨u,s,he⟩ := matching_fiber hd b
    have hm := s _ _ h
    rw [u.const] at hm
    apply hm.trans_eq
    clear h hm
    induction a with
    | nil => exact (u.const 0).trans (d.const 0).symm
    | cons z a ih =>
      have ha : evalQ (z::a) = fun x => z.1 * prodSpin z.2.1 z.2.2 x + evalQ a x := by
        funext x; simp [evalQ,value,prodSpin,mul_assoc]
      rw [ha,u.add,d.add,u.mul,d.mul,he,ih]
  let g (x : Four) := p * evalQ q x + (1-p) * evalQ r x
  obtain ⟨x,_,hx⟩ := exists_max_image univ g univ_nonempty
  have e := d.mono (g := fun _ => g x) (fun y => hx y (mem_univ _))
  rw [d.const] at e
  refine ⟨x,le_trans ?_ e⟩
  unfold g; rw [d.add,d.mul,d.mul]
  linarith only [mul_le_mul_of_nonneg_left (lower false q hq) hp,
    mul_le_mul_of_nonneg_left (lower true r hr) (sub_nonneg.mpr hu)]

def affines := 0 :: 65535 :: planes

def spans (t : ℕ) :=
  affines.all fun a => decide (∀ b : Bool, (∀ x : Four, table t x = b → table a x = false) →
    ∀ x : Four, table a x = false)

theorem full_fibers : survivors.all (fun r => spans r.rep) = true := by decide +kernel

private theorem affine_step (a : ℕ) (ha : a ∈ affines) (i : Fin 4) (g : Bool → Bool) :
    ∃ c ∈ affines, ∀ x, table c x = (table a x ^^ g (x i)) := by
  let b := (if g false then 65535 else 0) ^^^
    (if g true != g false then character (2^i.val) else 0)
  have e : ∀ (j : Fin 4) (f : Bool → Bool) (v : Four),
      table ((if f false then 65535 else 0) ^^^
        (if f true != f false then character (2^j.val) else 0)) v = f (v j) := by decide +kernel
  have h : affines.all (fun u => decide (∀ (j : Fin 4) (f : Bool → Bool),
      (u ^^^ ((if f false then 65535 else 0) ^^^
        (if f true != f false then character (2^j.val) else 0))) ∈ affines)) = true := by
    decide +kernel
  refine ⟨a ^^^ b,of_decide_eq_true (List.all_eq_true.mp h a ha) i g,fun x => ?_⟩
  rw [← e i g x]
  exact Nat.testBit_xor ..

theorem fiber_extension (r : Row) (hr : r ∈ survivors) (i : Fin 4) (y : Bool)
    (a : ℕ) (ha : a ∈ affines) (g : Bool → Bool)
    (h : ∀ x, table r.rep x = y → table a x = g (x i)) : ∀ x, table a x = g (x i) := by
  obtain ⟨c,hc,e⟩ := affine_step _ ha i g
  have he := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp full_fibers _ hr) c hc)
  intro x
  have hx := he y (fun v hv => by rw [e,h v hv,Bool.xor_self]) x
  simpa [e] using hx

theorem fiber_slot (r : Row) (hr : r ∈ survivors) (i : Fin 4) (y b : Bool) :
    ∃ x : Four, table r.rep x = y ∧ x i = b := by
  by_contra! h
  have e := fiber_extension _ hr i y 0 (by simp [affines]) (fun z => decide (z = b))
    (fun x hx => by simp [table,h x hx]) (fun _ => b)
  simp [table] at e

/-- Every affine equation on the joined fiber holds on the whole seven-bit space. -/
theorem pair_span (r u : Row) (hr : r ∈ survivors) (hu : u ∈ survivors)
    (i j : Fin 4) (y z : Bool) (a b : ℕ) (ha : a ∈ affines) (hb : b ∈ affines)
    (h : ∀ x w, table r.rep x = y → table u.rep w = z → x i = w j → table a x = table b w) :
    ∀ x w, x i = w j → table a x = table b w := by
  choose v hv using fiber_slot u hu j z
  choose s hs using fiber_slot r hr i y
  let g d := table b (v d)
  have he := fiber_extension r hr i y a ha g (fun x hx =>
    h x (v (x i)) hx (hv _).1 (hv _).2.symm)
  have hf := fiber_extension u hu j z b hb g (fun w hw => by
    rw [← h (s (w j)) w (hs _).1 hw (hs _).2,he,(hs _).2])
  exact fun x w e => by rw [he,hf,e]

/-- All six squarefree quadratic monomials, added independently to each affine form. -/
def forms := [0x8888,0xa0a0,0xaa00,0xc0c0,0xcc00,0xf000].foldl
  (fun a b => a ++ a.map (· ^^^ b)) affines

def vanishCount (mask : ℕ) := (forms.filter (fun a => a &&& mask == 0)).length

theorem quadratic_counts :
    forms.length = 2048 ∧ forms.all (fun p => degree p ≤ 2) = true ∧
    survivors.all (fun r =>
      [1,2,4,8].contains (vanishCount (65535 ^^^ r.rep)) &&
      [8,16,32,64].contains (vanishCount r.rep)) = true := by decide +kernel
