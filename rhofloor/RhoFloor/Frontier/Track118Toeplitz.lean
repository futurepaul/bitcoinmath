module
public import RhoFloor.Frontier.Track116Tails
public import RhoFloor.Frontier.Track112Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105
variable {b k : ℕ}

-- Reverse the input coordinates so diagonal names are i+j.
def diagID (i : Fin k) (j : Fin b) : Fin (b+k) := ⟨i.val+j.val,by omega⟩
def toe (d : Cube (b+k)) (x : Cube b) : Cube k := fun i => ∑ j, d (diagID i j)*x j

theorem toe_add (d e : Cube (b+k)) (x : Cube b) :
    toe (k := k) (d+e) x = toe d x + toe e x := by
  funext i
  simp [toe,add_mul,sum_add_distrib]

theorem toe_linear (d : Cube (b+k)) (x y : Cube b) :
    toe (k := k) d (x+y) = toe d x + toe d y := by
  funext i
  simp [toe,mul_add,sum_add_distrib]

theorem toe_onto (x : Cube b) (nz : x ≠ 0) :
    Function.Surjective (fun d : Cube (b+k) => toe (k := k) d x) := by
  intro y
  let S := univ.filter fun j => x j ≠ 0
  have ne : S.Nonempty := by
    by_contra! empty
    exact nz (funext fun i => by
      by_contra h
      exact notMem_empty i (empty ▸ (show i ∈ S from mem_filter.mpr ⟨mem_univ _,h⟩)))
  let p := S.max' ne
  have xp : x p ≠ 0 := (mem_filter.mp (max'_mem S ne)).2
  have solve (r : ℕ) (le : r ≤ k) :
      ∃ d : Cube (b+k), ∀ i : Fin k, i.val < r → toe d x i = y i := by
    induction r with
    | zero => exact ⟨0,by simp⟩
    | succ r ih =>
      obtain ⟨d,h⟩ := ih (by omega)
      let t : Fin k := ⟨r,le⟩
      let v := (y t-toe d x t)/x p
      let e : Cube (b+k) := fun j => if j = diagID t p then v else 0
      refine ⟨d+e,fun i hi => ?_⟩
      rw [toe_add,Pi.add_apply]
      by_cases eq : i = t
      · subst i
        have ev : toe e x t = v*x p := by
          unfold toe
          rw [sum_eq_single p]
          · simp [e]
          · intro j _ diff
            have q : diagID t j ≠ diagID t p := by simpa [diagID,Fin.ext_iff] using diff
            simp [e,q]
          simp
        rw [ev,div_mul_cancel₀ _ xp]
        ring
      have lt : i.val < r := by have : i.val ≠ r := fun e => eq (Fin.ext e); omega
      rw [h i lt]
      have ev : toe e x i = 0 := by
        apply sum_eq_zero
        intro j _
        by_cases m : x j = 0
        · rw [m,mul_zero]
        have le' : j ≤ p := le_max' S j (mem_filter.mpr ⟨mem_univ _,m⟩)
        have diff : diagID i j ≠ diagID t p := by simp [diagID,t]; omega
        simp [e,diff]
      rw [ev,add_zero]
  obtain ⟨d,h⟩ := solve k le_rfl
  exact ⟨d,funext fun i => h i i.isLt⟩

abbrev Seed (b k : ℕ) := Cube (b+k) × Cube k
def hashWord (s : Seed b k) (x : Cube b) := toe s.1 x + s.2

theorem pair_uniform (x y : Cube b) (diff : x ≠ y) (u v : Cube k) :
    2^(2*k) * #{s : Seed b k | hashWord s x = u ∧ hashWord s y = v} =
      Fintype.card (Seed b k) := by
  let f := fun s : Seed b k => (hashWord s x,hashWord s y)
  have onto : Function.Surjective f := by
    rintro ⟨a,c⟩
    have nz : y + -x ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr diff.symm
    obtain ⟨d,e⟩ := toe_onto (k := k) _ nz (c-a)
    have h : toe d y - toe d x = c-a := by
      have inv : toe (k := k) d (-x) = -toe d x := by
        funext i
        simp [toe]
      change toe d (y + -x) = _ at e
      rwa [toe_linear,inv,← sub_eq_add_neg] at e
    refine ⟨(d,a-toe d x),Prod.ext ?_ ?_⟩
    · change toe d x + (a-toe d x) = a; abel
    change toe d y + (a-toe d x) = c
    rw [show toe d y + (a-toe d x) = toe d y - toe d x+a by abel,h,sub_add_cancel]
  have lin (s t) : f (s+t) = f s + f t := by
    apply Prod.ext <;> simp only [f,hashWord,Prod.fst_add,Prod.snd_add,toe_add] <;> abel
  have h := uniform_projection f lin onto {(u,v)}
  simpa only [f,mem_singleton,Prod.mk.injEq,card_singleton,one_mul,Fintype.card_prod,Cube,
    Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 by decide,← pow_add,two_mul] using h

theorem hash_misses (μ misses variance : ℝ) (large : 8 ≤ μ)
    (zeroContribution : misses*μ^2 ≤ variance) (bound : variance ≤ μ) :
    misses ≤ 1/8 := by
  apply le_of_mul_le_mul_right _ (show 0 < μ^2 by nlinarith)
  nlinarith

theorem variance_bound (t p expectation second : ℝ)
    (non : 0 ≤ t) (mean : expectation = t*p)
    (pairs : second = t*p+t*(t-1)*p^2) :
    second-expectation^2 ≤ expectation := by
  rw [mean,pairs]
  nlinarith [mul_nonneg non (sq_nonneg p)]

end RhoFloor.Track118
