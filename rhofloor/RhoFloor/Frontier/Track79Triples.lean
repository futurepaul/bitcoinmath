module

public import RhoFloor.Frontier.Track79Residual

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

def tri (i j l : J) (p : Form J 3) := entry p ![i,j,l]

theorem tri_swap (i j l : J) (p : Form J 3) : tri i j l p = tri i l j p := by
  rw [tri,tri,← perm_entry p ![i,l,j] (Equiv.swap 1 2)]
  congr 1; funext a; fin_cases a <;> rfl

theorem strict3 (s : Edge J 3) : chosen s 0 < chosen s 1 ∧ chosen s 1 < chosen s 2 :=
  ⟨(enumeration s).strictMono (by decide),(enumeration s).strictMono (by decide)⟩

def first (p : Form J 3) (s : Edge J 3) (i : J) := tri i (chosen s 1) (chosen s 2) p
def second (p : Form J 3) (s : Edge J 3) (i : J) := tri (chosen s 0) i (chosen s 2) p
def third (p : Form J 3) (s : Edge J 3) (i : J) := tri (chosen s 0) (chosen s 1) i p

theorem decode3 (p : Form J 3) (s : Edge J 3) (i : J) :
    decoded p s i = ![first p s i,second p s i,third p s i] := by
  funext a
  fin_cases a <;> simp only [decoded,first,second,third,tri] <;> congr 1 <;> funext j <;> fin_cases j <;> rfl

def wedge (u v : Word J) (a b : J) := u a * v b + u b * v a

theorem expand3 (p : Form J 3) (s t : Edge J 3) :
    plucker (decoded p s) t =
      wedge (second p s) (third p s) (chosen t 0) (chosen t 1) * first p s (chosen t 2) +
      wedge (second p s) (third p s) (chosen t 0) (chosen t 2) * first p s (chosen t 1) +
      wedge (second p s) (third p s) (chosen t 1) (chosen t 2) * first p s (chosen t 0) := by
  rw [plucker,det_fin_three]
  simp only [select,of_apply,Function.comp_apply,decode3,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,bit_sub,wedge,chosen]
  ring!

theorem slice_zero {p : Form J 3} {s : Edge J 3} (h : Pivot p s) (j l : J)
    (he : ¬(chosen s 0 < j ∧ j < l)) (hj : j < l) :
    tri (chosen s 0) j l p = 0 := by
  have hv : j ≤ chosen s 0 := le_of_not_gt fun h => he ⟨h,hj⟩
  rcases hv.eq_or_lt with e|e
  · exact repeat_zero (by decide : (1:Fin 3) ≠ 0) e
  · exact below_pivot h _ 1 e

theorem slice_min {p : Form J 3} {s : Edge J 3} (h : Pivot p s) {z : J}
    (hz : ∀ i, z ≤ i) (j : J) : tri (chosen s 0) z j p = 0 := by
  rcases (hz (chosen s 0)).eq_or_lt with e|e
  · exact repeat_zero (by decide : (1:Fin 3) ≠ 0) e
  · exact below_pivot h _ 1 e

variable [Fintype J]
def increasing (J : Type) [LinearOrder J] [Fintype J] :=
  (univ : Finset (J × J × J)).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2

theorem increasing_count : (increasing J).card ≤ (Fintype.card J).choose 3 := by
  rw [← Fintype.card_finset_len,← card_univ]
  apply card_le_card_of_surjOn (fun t : Edge J 3 => (chosen t 0,chosen t 1,chosen t 2))
  rintro ⟨a,b,c⟩ h
  obtain ⟨h1,h2⟩ := (mem_filter.mp h).2
  have hmono : StrictMono ![a,b,c] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i
    · exact h1
    · exact h2
  let s := edgeOf _ hmono.injective
  have he : ![a,b,c] = (enumeration s : Fin 3 → J) :=
    orderEmbOfFin_unique s.property (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) hmono
  exact ⟨s,mem_univ _,by simp only [chosen,← he]; rfl⟩

def rest (z : J) := (univ : Finset J).erase z
def incidences (z : J) := ((rest z ×ˢ rest z).filter (fun q => q.1 < q.2) ×ˢ univ).filter
  fun q : (J × J) × J => q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2

theorem incidence_count (z : J) : (incidences z).card =
    ((Fintype.card J-1).choose 2)*(Fintype.card J-2) := by
  let S := (rest z ×ˢ rest z).filter (fun q => q.1 < q.2)
  have hc (q : J × J) (hq : q ∈ S) :
      (∑ i : J, if i ≠ q.1 ∧ i ≠ q.2 then 1 else 0) = Fintype.card J-2 := by
    have he := (mem_filter.mp hq).2.ne
    have hu : univ.filter (fun i => i ≠ q.1 ∧ i ≠ q.2) = (univ.erase q.2).erase q.1 := by
      ext; simp
    rw [← card_filter,hu,card_erase_of_mem (by simp [he]),card_erase_of_mem (mem_univ _),
      card_univ,Nat.sub_sub]
  rw [incidences,card_filter,sum_product]
  rw [sum_congr rfl hc,sum_const,smul_eq_mul]
  simp only [S,card_product_filter_lt,rest,card_erase_of_mem (mem_univ _),card_univ]

theorem three_cost (n m q : ℕ) (hn : 4 ≤ n) (hm : m ≤ n.choose 3)
    (hq : q = (n-1).choose 2) :
    n.choose 3-2 + m + 2*q + 2*q + q*(n-2) + 2*q + q*(n-2) + (n.choose 3-1) ≤
      9*n.choose 3 + (3*n^2-n-28)/2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := Nat.add_one_mul_choose_eq (r+3) 2
  have h' := Nat.choose_succ_right_eq (r+3) 1
  rw [Nat.choose_one_right] at h'
  rw [show 4+r-1 = r+3 by omega] at hq
  subst q
  rw [show 4+r = r+3+1 by omega,show r+3+1-2 = r+2 by omega]
  rw [show r+3-1 = r+2 by omega] at h'
  have hh : (r+3).choose 2 * (r+2) + 2*(r+3).choose 2 = 3*(r+3+1).choose 3 := by nlinarith
  have h2 : 2*((r+3).choose 2) = (r+3)*(r+2) := by nlinarith
  rw [show 4+r = r+3+1 by omega] at hm
  have h3 : 2 ≤ (r+3+1).choose 3 := by
    have : 4 ≤ (r+3+1).choose 3 := Nat.choose_le_choose 3 (by omega : 4 ≤ r+3+1)
    omega
  have hh' : 4*((r+3).choose 2) + (r+3+1) + 22 ≤ 3*(r+3+1)^2 := by nlinarith
  omega

end Grass

end
end RhoFloor.Track79
