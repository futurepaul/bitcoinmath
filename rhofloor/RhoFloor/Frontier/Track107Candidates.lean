module
public import RhoFloor.Frontier.Track107Scale
public import RhoFloor.Frontier.Track107Sparse

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

-- Horner evaluation in the polynomial basis, and affine masks by rows.
def fieldBill (k d : ℕ) := k*(4*d^2)+d
def biasBill (d r : ℕ) := d*(r^2+3*r)+r

theorem ag_subspace (N k d : ℕ) (room : k*d^3 ≤ N) (pos : 1 ≤ d) :
    d*fieldBill k d ≤ 4*N+d^2 ∧ k*(d*d+d+1) ≤ fieldBill k d := by
  unfold fieldBill
  constructor
  · nlinarith
  have e : d*d+d+1 ≤ 4*d^2 := by nlinarith
  exact (Nat.mul_le_mul_left k e).trans (Nat.le_add_right ..)

theorem rm_terms (d r : ℕ) :
    ∑ j ∈ range (r+1), #((univ : Finset (Fin d)).powersetCard j) =
      ∑ j ∈ range (r+1), d.choose j := by simp

theorem nw_banks {A : Type} (d q : ℕ) (select : A → Fin d → Fin q)
    (seed : Fin d → Fin q → Bit) (predicate : Bits d → Bit) :
    ∃ bank : Fin d → A → Bit, (∀ i x, bank i x = seed i (select x i)) ∧
      ∀ x, predicate (fun i => bank i x) = predicate (fun i => seed i (select x i)) :=
  ⟨fun i x => seed i (select x i),fun _ _ => rfl,fun _ => rfl⟩

theorem nw_price (d q r L control logic s : ℕ)
    (banks : 2*d*lookupPrice q L r ≤ s) (easy : 2*(control+logic) ≤ s) :
    d*lookupPrice q L r + control + logic ≤ s := by rw [mul_assoc] at banks; omega

-- Binary exponent expansion uses just one fixed multiplier per input bit.
theorem bias_multiplier {F : Type} [CommMonoid F] (v : F) (d : ℕ) (bits : Fin d → Bool) :
    v^(∑ i, if bits i then 2^i.val else 0) =
      ∏ i, if bits i then v^(2^i.val) else 1 := by
  rw [Finset.prod_ite,← Finset.sum_filter]
  simp [prod_pow_eq_pow_sum]

theorem bias_kill (d r : ℕ) :
    d*r^2 + 3*d*r + r = biasBill d r ∧ biasBill 34 68 = 164220 := by
  exact ⟨by unfold biasBill; ring,by decide⟩

def shear (L : ℕ) (z : ZMod (2^L) × ZMod (2^L)) (swap neg shift : Bool) :=
  let delta := fun v => (if neg then -1 else 1 : ZMod (2^L)) *
    (2*v + if shift then 1 else 0)
  if swap then (z.1,z.2+delta z.1) else (z.1+delta z.2,z.2)

theorem shear_inverse (L : ℕ) (z : ZMod (2^L) × ZMod (2^L)) (s n t : Bool) :
    shear L (shear L z s n t) s (!n) t = z := by
  cases s <;> cases n <;> cases t <;> simp [shear] <;> ext <;> ring

theorem checkpoint_replay {A D : Type} (step : A → D → A) (v : ℕ → A) (dir : ℕ → D)
    (walk : ∀ i, v (i+1) = step (v i) (dir i)) (k block offset : ℕ) :
    ((List.range offset).foldl (fun x j => step x (dir (block*k+j))) (v (block*k))) =
      v (block*k+offset) := by
  induction offset with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,ih]; exact (walk _).symm

theorem walk_storage (M N k L R : ℕ) (pos : 0 < k)
    (chunks : M = R*L*k) (wide : R*k ≤ N) :
    (L+3*k)*R ≤ M/k+3*N := by
  rw [chunks,Nat.mul_div_cancel _ pos]
  nlinarith

def walkBill (R L k r : ℕ) :=
  ((L+3*k)*R)/r + k*(L+Nat.log 2 k)+L

theorem walk_limit (R L k r s : ℕ → ℕ)
    (storage : ∀ C, ∀ᶠ n in Filter.atTop, C*((L n+3*k n)*R n) ≤ s n*r n)
    (logpos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (replay : ∀ C, ∀ᶠ n in Filter.atTop, C*(k n*(L n+Nat.log 2 (k n))+L n) ≤ s n) :
    ∀ C, ∀ᶠ n in Filter.atTop, C*walkBill (R n) (L n) (k n) (r n) ≤ s n := by
  intro C
  filter_upwards [storage (2*C),logpos,replay (2*C)] with n a b c
  have u := Nat.mul_le_mul_left (2*C) (Nat.div_mul_le_self ((L n+3*k n)*R n) (r n))
  rw [← mul_assoc] at u
  have e := Nat.le_of_mul_le_mul_right (u.trans a) b
  unfold walkBill
  rw [add_assoc,mul_add]
  rw [mul_assoc] at e c
  omega

theorem walk_example :
    shear 3 (1,2) false false true = (6,2) ∧
    walkBill 256 16 8 8 = 1448 := by decide

theorem design_intersection {F : Type} [Field F] (p q : Polynomial F)
    (different : p ≠ q) (S : Finset F) :
    #{x ∈ S | p.eval x = q.eval x} ≤ max p.natDegree q.natDegree := by
  have h : S.filter (fun x => p.eval x = q.eval x) ⊆ (p-q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr different),
      Polynomial.IsRoot.def,Polynomial.eval_sub]
    exact sub_eq_zero.mpr (mem_filter.mp hx).2
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_sub_le ..)))

end RhoFloor.Track107
