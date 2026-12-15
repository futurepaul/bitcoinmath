module

public import RhoFloor.Frontier.Track93Pairs
public import RhoFloor.Frontier.Track93Rates

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Filter Equiv
variable {n k r a t l m d red blue : ℕ}

def cost (Q : Fin m → Fin l → Word (Cube n)) (x : Cube n) :=
  ∑ i, score (Q i) x

def SmallAverage (V : Finset (Cube n)) (k a : ℕ) (f : Cube n → Cube n → ℕ) :=
  ∀ T ⊆ V, T.card = k+1 → ∑ i ∈ T, ∑ j ∈ T.erase i, f i j < T.card*k*a

/-- Finite input to the matching theorem. The two estimates sum over ordered,
distinct samples. Local repetitions are allowed in both estimates. -/
def BlockData (n k r a t red blue : ℕ) : Prop :=
  ∃ l m d : ℕ, ∃ Q : Fin m → Fin l → Word (Cube n), ∃ S : Finset (Cube n),
    let H := univ.filter (fun x => cost Q x ≤ t)
    (∀ i j, Q i j ∈ Poly n d) ∧ d*m+a ≤ r ∧
    2 ≤ H.card ∧ H.card ≤ S.card+1 ∧
    (∀ w U, Flat n (k+1) w U → ∃ x ∈ U, cost Q x ≤ t) ∧
    (∃ x ∉ S, (support x).card ≤ a ∧ t < cost Q x) ∧
    ∀ x ∈ S, (support x).card ≤ a ∧ t < cost Q x ∧
    ∃ V : Finset (Cube n),
      (red+blue).choose red * 2^(k+1) < V.card ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → x+i+j ∉ S) ∧
      SmallAverage V red (a+1) (fun i j => (support (x+i+j)).card) ∧
      SmallAverage V blue (n-t) (fun i j => n-cost Q (x+i+j))

theorem block_price (data : BlockData n k r a t red blue) (gap : r+k+1 < n) :
    ∃ P : Perm (Cube n), Perm.sign P = 1 ∧ Detects P r k ∧ 2*n+k-r-2 ≤ Tclean P := by
  obtain ⟨l,m,d,Q,S,hq,degree,lo,hi,hit,⟨w,hw,sw,cw⟩,center⟩ := data
  let H := univ.filter (fun x => cost Q x ≤ t)
  let X := univ.filter (fun x => (support x).card ≤ a ∧ x ∉ H)
  have mem (x) : x ∈ H ↔ cost Q x ≤ t := by simp [H]
  have sub : S ⊆ X := fun x hx => mem_filter.mpr
    ⟨mem_univ _,(center x hx).1,fun e => (not_lt.mpr ((mem x).mp e)) (center x hx).2.1⟩
  have dis : Disjoint X H := disjoint_left.mpr fun _ h => (mem_filter.mp h).2.2
  have main : (X \ S).Nonempty := ⟨w,mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,sw,mt (mem w).mp cw.not_ge⟩,hw⟩⟩
  apply four_conditions sub dis lo hi main _ _ _ gap
  · intro x U flat
    obtain ⟨y,hy,cy⟩ := hit _ _ flat
    exact ⟨y,(mem y).mpr cy,hy⟩
  · intro x hx U flat
    obtain ⟨_,_,V,size,off,wt,loss⟩ := center x hx
    apply center_hit S H V size off _ _ flat
    · exact exclude_total _ wt
    intro T st ct
    obtain ⟨i,hi,j,hj,ne,e⟩ := exclude_total _ loss T st ct
    exact ⟨i,hi,j,hj,ne,fun h => e (Nat.sub_le_sub_left ((mem _).mp h) n)⟩
  · apply (tagless (X := X) (H := H) (fun x hx => (mem_filter.mp hx).2.1) _ degree).1
    intro x hx
    obtain ⟨q,dq,eq,inc⟩ := block_product Q hq x
    refine ⟨q,dq,eq,fun y hy => (bit _).resolve_right fun h => ?_⟩
    exact (mem_filter.mp hx).2.2 ((mem _).mpr ((inc y h).trans ((mem y).mp hy)))

def priced (n k r : ℕ) (P : Perm (Cube n)) :=
  Perm.sign P = 1 ∧ Detects P r k ∧ 2*n+k-r-2 ≤ Tclean P

open scoped Classical in
def family (k r : ℕ → ℕ) (n : ℕ) : Perm (Cube n) :=
  if h : ∃ P, priced n (k n) (r n) P then Classical.choose h else 1

theorem eventual_price (k r a t : ℕ → ℕ) (red blue : ℕ)
    (data : ∀ᶠ n in atTop, BlockData n (k n) (r n) (a n) (t n) red blue)
    (gap : ∀ᶠ n in atTop, r n+k n+1 < n) :
    ∀ᶠ n in atTop, priced n (k n) (r n) (family k r n) := by
  filter_upwards [data,gap] with n hn hg
  have ex : ∃ P, priced n (k n) (r n) P := block_price hn hg
  rw [family,dite_eq_left ex]
  exact Classical.choose_spec ex

theorem eventual_baseline
    (data : ∀ᶠ n in atTop, BlockData n (602*n/1000) (3409*n/10000)
      (34085*n/100000) (60201*n/100000) 99999 999) :
    ∀ᶠ n in atTop, let P := family (fun j => 602*j/1000) (fun j => 3409*j/10000) n
                   Perm.sign P = 1 ∧ 2*n+602*n/1000-3409*n/10000-2 ≤ Tclean P ∧
                     (22611:ℚ)/10000*n-3 ≤ Tclean P := by
  have h := eventual_price (fun j => 602*j/1000) (fun j => 3409*j/10000)
    (fun j => 34085*j/100000) (fun j => 60201*j/100000) _ _ data
    (by filter_upwards [eventually_ge_atTop 100] with j hj; omega)
  filter_upwards [h] with j hj
  exact ⟨hj.1,hj.2.2,(baseline_floor _).trans (Nat.cast_le.mpr hj.2.2)⟩

theorem eventual_retained
    (data : ∀ᶠ n in atTop, BlockData n (6332*n/10000) (36677*n/100000)
      (366769*n/1000000) (6332003*n/10000000) 999999 999) :
    ∀ᶠ n in atTop, let P := family (fun j => 6332*j/10000) (fun j => 36677*j/100000) n
                   Perm.sign P = 1 ∧ 2*n+6332*n/10000-36677*n/100000-2 ≤ Tclean P ∧
                     (226643:ℚ)/100000*n-3 ≤ Tclean P := by
  have h := eventual_price (fun j => 6332*j/10000) (fun j => 36677*j/100000)
    (fun j => 366769*j/1000000) (fun j => 6332003*j/10000000) _ _ data
    (by filter_upwards [eventually_ge_atTop 100000] with j hj; omega)
  filter_upwards [h] with j hj
  exact ⟨hj.1,hj.2.2,(retained_floor _).trans (Nat.cast_le.mpr hj.2.2)⟩

end RhoFloor.Track93
