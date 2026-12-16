module
public import RhoFloor.Frontier.Track109Triggers

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset
open scoped Classical

variable {I : Type}

theorem trigger_partition (miss : Finset I → ℝ)
    (unit : miss ∅ = 1) (nn : ∀ s, 0 ≤ miss s)
    (add : ∀ s i, i ∈ s → miss (s.erase i) ≤ miss s + 1/4)
    (corr : ∀ s t, miss s * miss t ≤ miss (s ∪ t))
    (b : ℕ) (pool : Finset I) (small : miss pool * 4^b < 1/2) :
    ∃ groups : List (Finset I), groups.length = b+1 ∧ groups.Pairwise Disjoint ∧
      ∀ s ∈ groups, s ⊆ pool ∧ 1/4 ≤ miss s ∧ miss s ≤ 1/2 := by
  have choose (u : Finset I) (h : miss u < 1/2) :
      ∃ a ⊆ u, 1/4 ≤ miss a ∧ miss a ≤ 1/2 := by
    let P := u.powerset.filter (fun s => miss s ≤ 1/2)
    have mem (s) : s ∈ P ↔ s ⊆ u ∧ miss s ≤ 1/2 := by simp [P]
    obtain ⟨a,ha,minimal⟩ := exists_min_image P card ⟨u,(mem u).mpr ⟨Subset.rfl,h.le⟩⟩
    obtain ⟨sub,low⟩ := (mem a).mp ha
    have ne : a.Nonempty := nonempty_iff_ne_empty.mpr (by intro e; rw [e,unit] at low; norm_num at low)
    obtain ⟨i,hi⟩ := ne
    have high : 1/2 < miss (a.erase i) := by
      by_contra! le
      exact (card_erase_lt_of_mem hi).not_ge
        (minimal _ ((mem _).mpr ⟨(erase_subset _ _).trans sub,le⟩))
    exact ⟨a,sub,by linarith [add a i hi],low⟩
  induction b generalizing pool with
  | zero =>
    obtain ⟨a,ha⟩ := choose pool (by simpa using small)
    exact ⟨[a],rfl,by simp,by simpa using ha⟩
  | succ b ih =>
    have low : miss pool < 1/2 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (nn _) (one_le_pow₀ (by norm_num))) small
    obtain ⟨a,sub,lo,hi⟩ := choose pool low
    have tailBound : miss (pool \ a) * 4^b < 1/2 := by
      have pay := corr a (pool \ a)
      rw [union_sdiff_of_subset sub] at pay
      have e := (mul_le_mul_of_nonneg_right lo (nn _)).trans pay
      rw [pow_succ] at small
      linarith [mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ 4^b)]
    obtain ⟨g,len,pair,valid⟩ := ih _ tailBound
    refine ⟨a::g,by simp [len],List.pairwise_cons.mpr ⟨?_,pair⟩,?_⟩
    · intro s hs
      exact Disjoint.mono_right (valid s hs).1 disjoint_sdiff_self_right
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨sub,lo,hi⟩
      exact ⟨(valid _ hs).1.trans sdiff_subset,(valid _ hs).2⟩

theorem simultaneous_triggers {p : ℝ} (hp : 0 ≤ p) (sp : p ≤ 1) (n : ℕ)
    (f : I → List Bool → ℝ) (positive : ∀ i x, 0 ≤ f i x)
    (up : ∀ i, increasing (f i)) (g : List I)
    (high : ∀ i ∈ g, 1/2 ≤ average p (f i) n) :
    let allHit := fun x => (g.map fun i => f i x).prod
    (1/2:ℝ)^g.length ≤ average p allHit n := by
  have one (m) : average p (fun _ => 1) m = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [average_step,ih]; ring
  induction g with
  | nil => simpa using (one n).ge
  | cons i g ih =>
    let h := fun x => (g.map fun j => f j x).prod
    have inc : increasing h := by
      intro x y le
      unfold h
      clear h ih high
      induction g with
      | nil => exact le_rfl
      | cons j l rec =>
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
        exact mul_le_mul (up j _ _ le) rec
          (List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨z,_,rfl⟩; exact positive z _))
          (positive _ _)
    have tailBound : (1/2:ℝ)^g.length ≤ average p h n :=
      ih (fun j mem => high j (List.mem_cons_of_mem _ mem))
    rw [List.length_cons,pow_succ,mul_comm]
    apply le_trans _ (harris hp sp n (f i) h (up i) inc)
    exact mul_le_mul (high _ List.mem_cons_self) tailBound (by positivity)
      (by linarith [high i List.mem_cons_self])

private theorem avg_sub (p : ℝ) (n : ℕ) (f g : List Bool → ℝ) :
    average p (fun x => f x - g x) n = average p f n - average p g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [average_step,average_step,average_step,ih,ih]; ring

def trigger (T : I → List Bool → Prop) (s : Finset I) (x : List Bool) : ℝ :=
  if ∃ i ∈ s, T i x then 1 else 0

theorem grouped_product {p : ℝ} (hp : 0 ≤ p) (sp : p ≤ 1) (n b : ℕ)
    (T : I → List Bool → Prop)
    (mono : ∀ i x y, List.Forall₂ (· ≤ ·) x y → T i x → T i y)
    (rate : ∀ i, average p (trigger T {i}) n ≤ 1/4)
    (pool : Finset I) (rare : (1 - average p (trigger T pool) n)*4^b < 1/2) :
    ∃ g : List (Finset I), g.length = b+1 ∧ g.Pairwise Disjoint ∧
      (∀ s ∈ g, s ⊆ pool) ∧
      (1/2:ℝ)^(b+1) ≤ average p (fun x => (g.map fun i => trigger T i x).prod) n := by
  let f := trigger T
  let miss := fun s => 1 - average p (f s) n
  have inc (s) : increasing (f s) := by
    intro x y le
    unfold f trigger
    split_ifs with a d d <;> norm_num
    obtain ⟨i,hi,u⟩ := a
    exact (d ⟨i,hi,mono i x y le u⟩).elim
  have const (a : ℝ) (m) : average p (fun _ => a) m = a := by
    induction m with
    | zero => rfl
    | succ m ih => rw [average_step,ih]; ring
  have compare (m) (u v : List Bool → ℝ) (le : ∀ x, u x ≤ v x) :
      average p u m ≤ average p v m := by
    induction m generalizing u v with
    | zero => exact le []
    | succ m ih =>
      rw [average_step,average_step]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun x => le _) (by linarith))
        (mul_le_mul_of_nonneg_left (ih _ _ fun x => le _) hp)
  have unit : miss ∅ = 1 := by
    have e : f ∅ = fun _ => 0 := by ext x; simp [f,trigger]
    simp [miss,e,const]
  have nn (s) : 0 ≤ miss s := sub_nonneg.mpr
    ((compare n (f s) (fun _ => 1) (by intro x; unfold f trigger; split <;> norm_num)).trans_eq (const 1 n))
  have add (s) (i) (_hi : i ∈ s) : miss (s.erase i) ≤ miss s + 1/4 := by
    have u : average p (fun x => f s x - f (s.erase i) x) n ≤ average p (f {i}) n := by
      apply compare
      intro x
      unfold f trigger
      simp only [mem_erase,mem_singleton,exists_eq_left]
      split_ifs <;> norm_num; grind
    rw [avg_sub] at u
    unfold miss
    linarith [u.trans (rate i)]
  have corr (s t) : miss s * miss t ≤ miss (s ∪ t) := by
    have e : f (s ∪ t) = fun x => f s x - (f s x*f t x - f t x) := by
      funext x
      unfold f trigger
      simp only [mem_union,or_and_right,exists_or]
      split_ifs <;> norm_num <;> grind
    unfold miss
    rw [e,avg_sub,avg_sub]
    linarith [harris hp sp n (f s) (f t) (inc s) (inc t)]
  obtain ⟨g,len,part,h⟩ := trigger_partition miss unit nn add corr b pool rare
  refine ⟨g,len,part,fun i hi => (h i hi).1,?_⟩
  rw [← len]
  apply simultaneous_triggers hp sp n f _ inc g
  · intro i hi
    have m := (h i hi).2.2
    unfold miss at m
    linarith
  · intro i x
    unfold f trigger
    split <;> norm_num

end RhoFloor.Track109
