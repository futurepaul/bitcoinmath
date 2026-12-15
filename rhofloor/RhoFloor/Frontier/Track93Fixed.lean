module

public import RhoFloor.Frontier.Track93Slope

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Filter Real

/-- A single finite witness suffices. No dependence of this witness on the
eventual width, nor any lower bound on the number of copies, is assumed. -/
def Witness (p ρ α τ : ℝ) (red blue : ℕ) :=
  ∃ l d t w u count : ℕ, ∃ b loss : ℝ, ∃ Q : Fin l → Word (Cube l), ∃ G : Finset (Cube l),
    Table Q G d t w u count blue b loss ∧ 0 < l ∧ 0 < G.card ∧ 0 < count ∧
    (τ+1/(l:ℝ)*t)*log 2 + 1/l*log (l+1) < 1/l*log G.card ∧
    p*log 2 < 1/(l:ℝ)*log count ∧
    p+1/(l:ℝ)*t < τ ∧ τ < 1/(l:ℝ)*(l-t:ℕ) ∧
    1/(l:ℝ)*d+α < ρ ∧ 1/(l:ℝ)*w < α ∧
    (1/(l:ℝ)*w + 1/(l:ℝ)*u*(2*b*(1-b)))*(red+1) < α*red ∧
    1/(l:ℝ)*(t+loss)*(blue+1) < (1-τ)*blue

theorem fixed_table {p ρ α τ : ℝ} {red blue : ℕ} {k r a h : ℕ → ℕ}
    (witness : Witness p ρ α τ red blue)
    (kp : Slope (fun n => (k n:ℝ)) p) (rp : Slope (fun n => (r n:ℝ)) ρ)
    (ap : Slope (fun n => (a n:ℝ)) α) (hp : Slope (fun n => (h n:ℝ)) τ) :
    ∀ᶠ n in atTop, BlockData n (k n) (r n) (a n) (h n) red blue := by
  obtain ⟨l,d,t,w,u,count,b,loss,Q,G,cert,hl,hg,hc,vol,samples,cover,far,degree,light,
    weight,budget⟩ := witness
  obtain ⟨blocks,tail⟩ := slope_blocks hl
  have v := volume_growth (t := t) hl hg hp (by simpa using vol)
  have s := sample_growth hl hc (Nat.choose_pos (Nat.le_add_right red blue)) kp (by simpa using samples)
  have c := slope_compare (slope_add (slope_add kp (slope_const 1)) (slope_mul blocks t)) hp
    (by simpa using cover)
  have f := slope_compare hp (slope_mul blocks ((l-t:ℕ):ℝ)) far
  have d' := slope_compare (slope_add (slope_mul blocks d) ap) rp degree
  have w' := slope_compare (slope_mul blocks w) ap light
  have red' := slope_compare
    (slope_mul (slope_add (slope_mul blocks w) (slope_mul (slope_mul blocks u) (2*b*(1-b)))) (red+1))
    (slope_mul (slope_add ap (slope_const 1)) red) (by simpa using weight)
  have idrate : Slope (fun n => (n:ℝ)) 1 := ⟨0,by simp⟩
  have blue' := slope_compare
    (slope_mul (slope_add tail (slope_mul blocks (t+loss))) (blue+1))
    (slope_mul (slope_add idrate (slope_mul hp (-1))) blue) (by simpa [sub_eq_add_neg] using budget)
  filter_upwards [v,s,c,f,d',w',red',blue',eventually_ge_atTop l] with
    n vn sn cn fn dn wn redn bluen ln
  refine tile_data cert (m := n/l) (tail := n%l)
    (by rw [Nat.mul_comm,Nat.div_add_mod]) (Nat.div_pos ln hl) (hl.trans_le ln)
    vn sn ?_ ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast cn.le
  · exact_mod_cast fn
  · rw [Nat.mul_comm d]
    exact_mod_cast dn.le
  · exact_mod_cast wn.le
  · rw [mul_comm (red:ℝ)]; push_cast; exact redn
  rw [mul_comm (blue:ℝ)]
  apply bluen.trans_le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_neg_one,← sub_eq_add_neg]
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : n ≤ n-h n+h n)

theorem fixed_baseline
    (w : Witness (602/1000) (3409/10000) (34085/100000) (60201/100000) 99999 999) :
    ∀ᶠ n in atTop, let P := family (fun j => 602*j/1000) (fun j => 3409*j/10000) n
                   Equiv.Perm.sign P = 1 ∧ 2*n+602*n/1000-3409*n/10000-2 ≤ Tclean P ∧
                     (22611:ℚ)/10000*n-3 ≤ Tclean P := by
  apply eventual_baseline
  apply fixed_table w <;> apply slope_floor <;> decide

theorem fixed_upgrade
    (w : Witness (6332/10000) (36677/100000) (366769/1000000) (6332003/10000000) 999999 999) :
    ∀ᶠ n in atTop, let P := family (fun j => 6332*j/10000) (fun j => 36677*j/100000) n
                   Equiv.Perm.sign P = 1 ∧ 2*n+6332*n/10000-36677*n/100000-2 ≤ Tclean P ∧
                     (226643:ℚ)/100000*n-3 ≤ Tclean P := by
  apply eventual_retained
  apply fixed_table w <;> apply slope_floor <;> decide

end RhoFloor.Track93
