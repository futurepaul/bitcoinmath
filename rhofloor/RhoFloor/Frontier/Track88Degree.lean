module

public import RhoFloor.Frontier.Track74Powering
public import RhoFloor.Frontier.Track74Helper

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {n m d : ℕ}

def push (a : F) (x : Cube n) : Cube (n+1) := Fin.cons a x

def drop (x : Cube (n+1)) : Cube n := fun i => x i.succ

theorem cube_sum {R : Type} [AddCommMonoid R] (f : Cube (n+1) → R) :
    ∑ x, f x = (∑ x, f (push 0 x)) + ∑ x, f (push 1 x) := by
  let e := Fin.consEquiv (n := n) (fun _ => F)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type,
    show (univ : Finset F) = {0,1} by decide, sum_pair (by decide : (0:F) ≠ 1)]
  rfl

theorem parity_zero {f : Cube n → F} (hf : Deg d f) (hd : d < n) :
    ∑ x, f x = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [cube_sum]
    cases d with
    | zero =>
      have h : ∀ x, f (push 1 x) = f (push 0 x) := fun _ => hf _ _
      simp_rw [h,twice]
    | succ d =>
      have ha (a : F) (x y : Cube n) : push 0 x + push a y = push a (x+y) := by
        funext i
        cases i using Fin.cases <;> simp [push]
      have h := (hf (push 1 0)).pre (push 0) (fun x y => (ha 0 x y).symm)
      simpa only [diff,ha,add_zero,sum_add_distrib,add_comm] using ih h (by omega)

theorem top_degree {V : Type} [AddCommGroup V] (G : Cube m → F) (Q : V → Cube m)
    (hq : ∀ i, Deg d (fun x => Q x i)) : Deg (d*m) (fun x => G (Q x)) := by
  induction m with
  | zero => rw [mul_zero]; exact fun x y => congrArg G (Subsingleton.elim _ _)
  | succ m ih =>
    have h (a : F) := ih (fun y => G (push a y)) (fun x => drop (Q x))
      (fun i => hq i.succ)
    rw [Nat.mul_succ]
    have h' := ((h 0).mono (Nat.le_add_right _ d)).add (((h 0).add (h 1)).mul (hq 0))
    convert h' using 1
    funext x
    have e : push (Q x 0) (drop (Q x)) = Q x := Fin.cons_self_tail _
    rcases bit (Q x 0) with b|b <;> rw [b] at e ⊢ <;>
      simp only [e,mul_zero,mul_one,add_zero,← add_assoc,twice,zero_add]

theorem degree_cap (f : Cube n → F) : Deg n f := by
  simpa using top_degree (d := 1) f id (fun i => Deg.coord i)

def QuadraticList (Q : Cube n → Cube m) := ∀ i, Deg 2 (fun x => Q x i)

theorem width_upper (G : Cube m → F) (Q : Cube n → Cube m) (h : QuadraticList Q) :
    Deg (min n (2*m)) (G ∘ Q) := by
  rcases le_total n (2*m) with h'|h'
  · rw [min_eq_left h']; exact degree_cap _
  · rw [min_eq_right h']; exact top_degree G Q h

/-- Each disjoint product has odd fibers over both bits. -/
theorem pair_route (n m : ℕ) (hm : m = (n+1)/2) :
    ∃ Q : Cube n → Cube m, QuadraticList Q ∧
      ∀ f : Cube m → F, ∑ x, f (Q x) = ∑ y, f y := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    obtain _|_|n := n
    · have : m = 0 := by omega
      subst m
      exact ⟨id,fun i => (Deg.coord i).mono (by decide),fun _ => rfl⟩
    · have : m = 1 := by omega
      subst m
      exact ⟨id,fun i => (Deg.coord i).mono (by decide),fun _ => rfl⟩
    obtain _|m := m
    · omega
    obtain ⟨Q,hq,hp⟩ := ih n (by omega) m (by omega)
    refine ⟨fun x => push (x 0 * drop x 0) (Q (drop (drop x))),?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (Deg.coord 0).mul (Deg.coord (Fin.succ 0))
      | succ i => exact (hq i).pre (fun x => drop (drop x)) fun _ _ => rfl
    · intro f
      have h {k} (a : F) (x : Cube k) : drop (push a x) = x := Fin.tail_cons _ _
      have z {k} (a : F) (x : Cube k) : push a x 0 = a := Fin.cons_zero _ _
      simp only [cube_sum (n := n+1),cube_sum (n := n),h,z,
        zero_mul,one_mul,twice,zero_add]
      rw [cube_sum f,← hp (fun y => f (push 0 y)),← hp (fun y => f (push 1 y))]

theorem width_tight (n m : ℕ) :
    ∃ (G : Cube m → F) (Q : Cube n → Cube m), QuadraticList Q ∧
      ∀ d, Deg d (G ∘ Q) → min n (2*m) ≤ d := by
  let k := min n (2*m)
  let r := (k+1)/2
  have hk : k ≤ n := min_le_left ..
  have hr : r ≤ m := by unfold r k; omega
  obtain ⟨P,hp,hs⟩ := pair_route k r rfl
  let embed {a b : ℕ} (_ : a ≤ b) (x : Cube a) : Cube b :=
    fun i => if h : i.val < a then x ⟨i,h⟩ else 0
  let proj {a b : ℕ} (h : a ≤ b) (x : Cube b) : Cube a := fun i => x (Fin.castLE h i)
  have inv {a b : ℕ} (h : a ≤ b) (x : Cube a) : proj h (embed h x) = x := by
    funext i; simp [proj,embed]
  let top : Cube r → F := fun x => if x = 0 then 1 else 0
  refine ⟨top ∘ proj hr,fun x => embed hr (P (proj hk x)),?_,?_⟩
  · intro i
    by_cases hi : i.val < r
    · simp only [embed,dite_eq_left hi]
      exact (hp _).pre (proj hk) fun _ _ => rfl
    · simp only [embed,dite_eq_right hi]; exact .const _ _
  · intro d hd
    by_contra! lt
    have ha (x y : Cube k) : embed hk (x+y) = embed hk x + embed hk y := by
      funext i; simp [embed]; split <;> simp
    have hz := parity_zero (hd.pre _ ha) lt
    simp only [Function.comp_apply,inv,hs] at hz
    simp [top] at hz

theorem enumeration_boundary (q m n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    (2^(q*m) < (2:ℕ)^n ↔ m ≤ (n-1)/q) ∧
    (2 ≤ q → n ≤ 2*m → n ≤ q*m) := by
  rw [Nat.pow_lt_pow_iff_right (by decide : 1 < 2),Nat.le_div_iff_mul_le hq,mul_comm m]
  exact ⟨by omega,fun a b => b.trans (Nat.mul_le_mul_right m a)⟩

end RhoFloor.Track88
