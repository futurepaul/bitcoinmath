module

public import RhoFloor.Frontier.Track81Light

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J X : Type}

abbrev Term3 (I : Type) := ℚ × I × I × I

def evaluate (t : Term3 I) (x : Cube I) :=
  t.1 * (sign (x t.2.1) * sign (x t.2.2.1) * sign (x t.2.2.2))

def Wiring (f : X → Bool) (u : X → Cube I) :=
  ∃ q : Fin 15 → Term3 I, (∀ j, |(q j).1| ≤ 1) ∧
    ∀ x, 1 ≤ 7 * sign (f x) * ∑ j, evaluate (q j) (u x)

private theorem safe_abs (b) : |sign b| = 1 := by cases b <;> norm_num [sign]

private theorem hard_columns (r : Row) (hr : r ∈ rows) (hh : r.hard = true) :
    ∃ q : Fin 15 → ℕ × ℤ, (∀ i, (q i).1 ∈ cubic ∧ (q i).2.natAbs ≤ 7*r.den) ∧
    0 < r.den ∧ ∀ x : Four, (r.den:ℚ) ≤
      ∑ i, sign (table r.rep x) * sign (table (q i).1 x) * (q i).2 := by
  have he := List.all_eq_true.mp cubic_cost r (List.mem_filter.mpr ⟨hr,hh⟩)
  have hq : r.quad = false := by
    simp [Row.hard,Row.covered] at hh
    exact hh.1
  simp only [Bool.and_eq_true,primal,hq,hh,Bool.false_eq_true,↓reduceIte,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at he
  obtain ⟨⟨⟨⟨⟨hd,hl⟩,hc⟩,hm⟩,_⟩,_⟩ := he
  let p := cubic.zip r.coeff
  have hlen : p.length = 15 := by simp [p,hl]; decide
  obtain ⟨q,hp⟩ : ∃ q : Fin 15 → ℕ × ℤ, List.ofFn q = p := by
    have aux (n : ℕ) (h : p.length = n) : ∃ q : Fin n → ℕ × ℤ, List.ofFn q = p := by
      subst n; exact ⟨p.get,List.ofFn_get _⟩
    exact aux 15 hlen
  refine ⟨q,fun i => ?_,hd,fun x => ?_⟩
  · have hv : q i ∈ p := by rw [← hp]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨ha,hb⟩ := List.of_mem_zip hv
    exact ⟨ha,(List.le_sum_of_mem (List.mem_map_of_mem hb)).trans hc⟩
  have hx : ∀ y : Four, encode y ∈ points := by decide +kernel
  specialize hm _ (hx x)
  rw [zip_map,show cubic.zip r.coeff = List.ofFn q from hp.symm,List.map_ofFn] at hm
  have hcast := (Int.cast_le (R := ℚ)).mpr hm
  simpa only [Int.cast_natCast,Int.cast_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    signed_cast,Nat.testBit_xor,signed_xor,table] using hcast

def augment (x : Cube I) (i : Option I) := i.elim false x

theorem survivor_wiring (r : Row) (hr : r ∈ rows) (hh : r.hard = true)
    {f : Four → Bool} (hn : NPN (table r.rep) f) (w : Fin 4 → I) :
    Wiring (fun x => f (x ∘ w)) augment := by
  obtain ⟨q,hq,hd,hm⟩ := hard_columns r hr hh
  obtain ⟨p,z,b,he⟩ := hn
  let a (i : Slot) := i.map (w ∘ p)
  let c (i : Slot) := sign (bit z i)
  let tr (j : Fin 15) : Term3 (Option I) :=
    let t := three (q j).1
    ((q j).2 / (7*(r.den:ℚ)) * sign b * c t.1 * c t.2.1 * c t.2.2,a t.1,a t.2.1,a t.2.2)
  have hp : (0 : ℚ) < r.den := by exact_mod_cast hd
  refine ⟨tr,fun j => ?_,fun x => ?_⟩
  · simp only [tr,c,abs_mul,safe_abs,mul_one,abs_div,abs_of_pos hp]
    norm_num
    rw [div_le_one (by positivity)]
    have hv (n : ℤ) : |(n : ℚ)| = n.natAbs := by cases n <;> simp [Int.negSucc_eq,abs_of_nonneg]
    rw [hv]; exact_mod_cast (hq j).2
  let y := rewire p z (x ∘ w)
  have e (i : Slot) : liftSign y i = c i * sign (augment x (a i)) := by
    cases i with
    | none => norm_num [liftSign,c,bit,sign,augment,a]
    | some i => exact (signed_xor _ _).trans (mul_comm _ _)
  dsimp only
  rw [he,signed_xor,Finset.mul_sum]
  apply (one_le_div hp).mpr (hm y) |>.trans_eq
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [triple_column y (hq j).1,e,e,e]
  change _ = 7 * (sign (table r.rep y) * sign b) * evaluate (tr j) (augment x)
  simp only [tr,evaluate]
  field_simp
  cases b <;> norm_num [sign]

theorem simultaneous [Fintype I] [Fintype J] (g : Scale (Fintype.card I) (Fintype.card J))
    (hg : 45*g.budget < tol^g.power) (G : X → Cube J) (u : X → Cube I)
    (h : ∀ i, Wiring (fun x => G x i) u) : Avoid G := by
  classical
  choose q hq hm using h
  let F (j : Fin 15) (s : Cube J) (x : Cube I) := ∑ i, sign (s i) * evaluate (q i j) x
  have hc (j) : Controls g (3*g.budget) (Fintype.card J / (500 : ℚ)) (F j) := by
    have hv := cubic_control g (fun i => (q i j).2.1) (fun i => (q i j).2.2.1)
      (fun i => (q i j).2.2.2) (fun i => (q i j).1) (fun i => hq i j)
    have he : F j = cubicSum (fun i => (q i j).2.1) (fun i => (q i j).2.2.1)
        (fun i => (q i j).2.2.2) (fun i => (q i j).1) := by
      funext s x
      apply sum_congr rfl
      intro i _
      simp only [evaluate]; ring
    rwa [he]
  unfold Controls at hc
  choose P hp hi hs using hc
  let total : Potential J := fun v => ∑ j, P j v
  let s := greedy total ∅ univ.toList (fun _ => false)
  have ht : total (phase s) ≤ total (initial J) :=
    greedy_bound total (split_sum univ P (fun i _ => hp i))
  have hu : total (initial J) ≤ 45*g.budget := by
    have e := sum_le_sum (s := univ) fun j _ => hi j
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    unfold total
    push_cast at e; linarith only [e]
  have hv (j) : P j (phase s) < tol^g.power :=
    (single_le_sum (f := fun i => P i (phase s)) (fun i _ => (hs i s).1) (mem_univ j)).trans_lt
      (ht.trans_lt (hu.trans_lt hg))
  refine ⟨s,fun x he => ?_⟩
  have low := sum_le_sum (s := univ) fun i _ => hm i x
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one,Finset.mul_sum] at low
  rw [sum_comm] at low
  have upper := sum_le_sum (s := univ) fun j _ =>
    (le_abs_self _).trans ((hs j s).2 (hv j) (u x))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  simp only [F,mul_assoc,← Finset.mul_sum] at low upper
  push_cast at upper
  linarith only [upper,low,g.hn]
