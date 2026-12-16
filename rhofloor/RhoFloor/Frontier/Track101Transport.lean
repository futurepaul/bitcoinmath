module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

-- A row records (host number, bin number, new used charge). A packed prefix
-- is checked one boundary at a time, starting at host 0 with zero used bits.
def NextFit (cap h b used : ℕ) (xs : List ℕ) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (fun _ _ _ rs => rs = [])
    (fun x _ step host bin last rs =>
      List.casesOn (motive := fun _ => Prop) rs False fun row rest =>
        row.1 = host ∧
        (if cap < last+x then row.2.1 = bin+1 ∧ row.2.2 = x
         else row.2.1 = bin ∧ row.2.2 = last+x) ∧
        step (host+1) row.2.1 row.2.2 rest) xs h b used rows

private theorem fit_cons (cap h b used x i j u : ℕ) (xs : List ℕ) (t : List (ℕ × ℕ × ℕ)) :
    NextFit cap h b used (x::xs) ((i,j,u)::t) ↔
    i = h ∧ (if cap < used+x then j = b+1 ∧ u = x else j = b ∧ u = used+x) ∧
      NextFit cap (h+1) j u xs t := Iff.rfl

theorem next_fit (cap : ℕ) (xs : List ℕ) (h b used : ℕ) :
    ∃! rows, NextFit cap h b used xs rows := by
  induction xs generalizing h b used with
  | nil =>
    refine ⟨[],by simp [NextFit],?_⟩
    rintro (_|⟨⟨i,j,u⟩,t⟩) <;> simp [NextFit]
  | cons x xs ih =>
    by_cases move : cap < used+x
    · obtain ⟨r,ok,uniq⟩ := ih (h+1) (b+1) x
      refine ⟨(h,b+1,x)::r,by simp [fit_cons,move,ok],?_⟩
      rintro (_|⟨⟨i,j,u⟩,t⟩)
      · simp [NextFit]
      simp only [fit_cons,ite_eq_left move,List.cons.injEq]
      rintro ⟨rfl,⟨rfl,rfl⟩,ht⟩
      exact ⟨rfl,uniq _ ht⟩
    · obtain ⟨r,ok,uniq⟩ := ih (h+1) b (used+x)
      refine ⟨(h,b,used+x)::r,by simp [fit_cons,move,ok],?_⟩
      rintro (_|⟨⟨i,j,u⟩,t⟩)
      · simp [NextFit]
      simp only [fit_cons,ite_eq_right move,List.cons.injEq]
      rintro ⟨rfl,⟨rfl,rfl⟩,ht⟩
      exact ⟨rfl,uniq _ ht⟩

theorem bins_paid {cap c S : ℕ} (used next : Fin c → ℕ)
    (half : ∀ i, 2*next i ≤ cap) (overflow : ∀ i, cap < used i+next i)
    (total : ∑ i, used i ≤ S) : (c+1)*cap ≤ cap+2*S := by
  have h : ∑ _i : Fin c, cap ≤ ∑ i, 2*used i := by
    apply sum_le_sum
    intro i _
    have := half i
    have := overflow i
    omega
  rw [← mul_sum] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [add_mul,one_mul]
  omega

theorem replica_stream {xs ys : List (List Bool)} (sizes : xs.map List.length = ys.map List.length)
    (payload : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at sizes
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at sizes
      rw [List.flatten_cons,List.flatten_cons] at payload
      obtain ⟨e,f⟩ := List.append_inj payload sizes.1
      rw [e,ih sizes.2 f]

-- Positions break ties, so a row key includes the original position.
theorem stable_sort {R : Type} [LinearOrder R] (input : List R) :
    ∃! output : List R, output.Perm input ∧ output.Pairwise (· ≤ ·) := by
  let le (a b : R) := decide (a ≤ b)
  refine ⟨input.mergeSort le,⟨List.mergeSort_perm _ _,?_⟩,?_⟩
  · simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le]; exact fun _ _ _ => le_trans)
      (by simp [le]; exact le_total) input
  · intro other ok
    have h := List.pairwise_mergeSort (le := le)
      (by simp [le]; exact fun _ _ _ => le_trans)
      (by simp [le]; exact le_total) input
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ok.2
      (by simpa [le] using h) (ok.1.trans (List.mergeSort_perm _ _).symm)

theorem lifted_sort {base w n l calls cost C S : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ n)
    (size : n ≤ C*base*w) (lifting : calls*base ≤ C*(base+l)) (hw : 0 ≤ w)
    (pay : cost ≤ calls*n+C*l*w) (hb : 0 ≤ calls) (hbase : base*w ≤ n)
    (budget : n+l*w ≤ S) :
    cost ≤ (C^2+C)*S := by
  have aux := mul_le_mul_of_nonneg_left size hb
  have aux' := mul_le_mul_of_nonneg_right lifting (mul_nonneg hc hw)
  linarith only [aux,aux',pay,mul_le_mul_of_nonneg_left hbase (sq_nonneg C),
    mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ C^2+C),mul_nonneg hc hn]

-- Summing the canonical certificate variables can never change a coefficient.
theorem exact_extension {X Y : Type} [Fintype X] [Fintype Y]
    (check : X → Y → Prop) [∀ x, DecidablePred (check x)]
    (unique : ∀ x, ∃! y, check x y) (w : X → ZMod 2) :
    (∑ x, ∑ y, if check x y then w x else 0) = ∑ x, w x := by
  apply sum_congr rfl
  intro x _
  obtain ⟨y,hy,h⟩ := unique x
  rw [Fintype.sum_eq_single y,ite_eq_left hy]
  intro z hz
  exact ite_eq_right (fun p => hz (h z p))

theorem packing_instance :
    NextFit 8 0 0 0 [4,4,1,3] [(0,0,4),(1,0,8),(2,1,1),(3,1,4)] ∧
    ¬NextFit 8 0 0 0 [4,4] [(0,0,4),(1,1,4)] ∧
    ([[true],[],[false]] : List (List Bool)).flatten = [[true,false],[],[]].flatten := by
  norm_num [NextFit]

end RhoFloor.Track101
