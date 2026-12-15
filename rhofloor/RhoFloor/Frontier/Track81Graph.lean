module

public import RhoFloor.Frontier.Track81Power

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {V J E : Type}

structure Tags (J E : Type) where
  lab : E → Finset J
  act : E → Finset J → Finset J
  width : ∀ e S, (act e S).card ≤ S.card + 2
  loss : ∀ e S, S.card ≤ (act e S).card + 2
  fresh : ∀ e S, Disjoint S (lab e) → S.card + 1 ≤ (act e S).card
  eval : ∀ s e S, phase s (act e S) = phase s S * phase s (lab e)

variable [DecidableEq V] [Fintype E]

def pile (a : E → V) (v : V) (w : E → ℚ) :=
  ∑ e, if a e = v then w e else 0

theorem pile_mono (a : E → V) (v : V) {f g : E → ℚ}
    (h : ∀ e, a e = v → f e ≤ g e) : pile a v f ≤ pile a v g := by
  apply sum_le_sum
  intro e _
  split
  · exact h _ ‹_›
  exact le_rfl

theorem pile_nn (a : E → V) (v : V) {f : E → ℚ} (h : ∀ e, 0 ≤ f e) :
    0 ≤ pile a v f := by
  apply sum_nonneg
  intro e _
  split
  · exact h e
  exact le_rfl

theorem pile_all [Fintype V] (a : E → V) (w : E → ℚ) :
    ∑ v, pile a v w = ∑ e, w e := by unfold pile; rw [sum_comm]; simp

def network (a b : E → V) (w : E → ℚ) (t : Tags J E) (d : Vec V) :
    Walk J V (E × Bool) where
  next e := if e.2 then b e.1 else a e.1
  row v e := if (if e.2 then a e.1 else b e.1) = v then w e.1 / d v else 0
  label e := t.lab e.1
  change e := t.act e.1

variable (a b : E → V) (w : E → ℚ) (t : Tags J E) (d : Vec V)

private theorem load_eq (v : V) (hd : 0 < d v) (f : E → Prop) [DecidablePred f] :
    (∑ e : E × Bool, if f e.1 then |(network a b w t d).row v e| else 0) =
    (pile a v (fun i => if f i then |w i| else 0) +
     pile b v (fun i => if f i then |w i| else 0)) / d v := by
  rw [Fintype.sum_prod_type,pile,pile,← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro e _
  simp only [Fintype.sum_bool,network,Bool.false_eq_true,↓reduceIte,abs_ite,abs_zero,
    abs_div,abs_of_pos hd]
  by_cases ha : a e = v <;> by_cases hb : b e = v <;> by_cases hf : f e <;>
    simp [ha,hb,hf,add_mul,div_eq_mul_inv]

theorem network_sparse [DecidableEq J] {p : ℕ} {r τ : ℚ} (hr : 0 < r)
    (hr' : r ≤ 1) (hτ : 0 < τ) (hs : 2*((2*p : ℕ):ℚ) ≤ τ*r^3)
    (hd : ∀ v, 0 < d v)
    (ht : ∀ v, pile a v (fun i => |w i|) + pile b v (fun i => |w i|) ≤ d v)
    (hl : ∀ v j, ∀ c ∈ [a,b], τ * pile c v
      (fun i => if j ∈ t.lab i then |w i| else 0) ≤ d v) :
    Sparse (network a b w t d) p r := by
  refine ⟨hr,hr',fun e => t.width e.1,fun e => t.loss e.1,fun e => t.fresh e.1,
    fun v => ?_,fun v j => ?_⟩
  · have he := load_eq a b w t d v (hd v) (fun _ => True)
    simp only [↓reduceIte] at he
    rw [he,div_le_iff₀ (hd v),one_mul]
    exact ht v
  change _ * (∑ e : E × Bool, if j ∈ t.lab e.1 then |(network a b w t d).row v e| else 0) ≤ _
  rw [load_eq a b w t d v (hd v) (fun i => j ∈ t.lab i),← mul_div_assoc,div_le_iff₀ (hd v)]
  apply le_of_mul_le_mul_left _ hτ
  have hu := add_le_add (hl v j a (by simp)) (hl v j b (by simp))
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℚ) (2*p)),
    mul_le_mul_of_nonneg_right hs (hd v).le]

variable [Fintype V]

theorem network_bilinear (hd : ∀ v, 0 < d v) (s : Cube J) (x y : Vec V) :
    innerQ d x (transfer (network a b w t d) s y) = ∑ i,
      w i * phase s (t.lab i) * (x (a i) * y (b i) + x (b i) * y (a i)) := by
  unfold innerQ transfer
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [network,Bool.false_eq_true,↓reduceIte,ite_mul,zero_mul,mul_add,mul_ite,mul_zero,
    sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  have ha := hd (a i)
  have hb := hd (b i)
  field_simp

theorem network_bound [DecidableEq J] {k : ℕ} {r δ : ℚ}
    (hs : Sparse (network a b w t d) (2^(k+1)) r)
    (hd : ∀ v, 0 < d v) (hδ : 0 < δ) :
    ∃ P : Potential J, Splits P ∧ P (initial J) ≤ Fintype.card V * (2*r)^(2^(k+1)) ∧
      ∀ s, 0 ≤ P (phase s) ∧ (P (phase s) < δ^(2^(k+1)) →
        ∀ x : Vec V, (∀ v, x v ^ 2 = 1) →
        2 * |∑ i, w i * phase s (t.lab i) * (x (a i) * x (b i))| ≤ δ * ∑ v, d v) := by
  let A := network a b w t d
  refine ⟨walkTrace A _,trace_splits _ _,trace_budget _ hs,fun s => ?_⟩
  have rev : Reversible d (transfer A s) := by
    intro x y
    rw [inner_sym d _ y,network_bilinear a b w t d hd,network_bilinear a b w t d hd]
    exact sum_congr rfl (fun i _ => by ring)
  have h := power_certificate A s (fun e => t.eval s e.1) hd rev k
  refine ⟨h.1,fun hlt x hx => ?_⟩
  have he : innerQ d x x = ∑ v, d v := by
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← sq,hx,mul_one]
  have hu := h.2 δ hδ hlt x
  have eq : innerQ d x (transfer A s x) =
      2 * ∑ i, w i * phase s (t.lab i) * (x (a i) * x (b i)) := by
    rw [network_bilinear a b w t d hd,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  simpa only [he,eq,abs_mul,abs_of_pos (show (0:ℚ) < 2 by norm_num)] using hu
