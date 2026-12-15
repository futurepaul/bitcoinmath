module

public import RhoFloor.Frontier.Track81Cycles
public import RhoFloor.Frontier.Track81Tail

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
open scoped Classical
variable {J A I : Type}

def Matching (S : Finset J) (f : J → A) (k : ℕ) :=
  ∃ p q : Fin k → J, Function.Injective p ∧ Function.Injective q ∧
    (∀ i j, p i ≠ q j) ∧ ∀ i, p i ∈ S ∧ q i ∈ S ∧ f (p i) = f (q i)

private theorem add_inj {k : ℕ} {p : Fin k → J} {a : J} (h : Function.Injective p)
    (ha : ∀ i, p i ≠ a) : Function.Injective (Fin.cons a p : Fin (k+1) → J) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha,Ne.symm (ha _),h.eq_iff]

theorem disjoint_pairs [DecidableEq A] (f : J → A) (k : ℕ) (S : Finset J)
    (h : (S.image f).card + 2*k ≤ S.card) : Matching S f k := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have coll : ¬ Set.InjOn f S := by
      intro he
      rw [card_image_of_injOn he] at h; omega
    unfold Set.InjOn at coll
    push Not at coll
    obtain ⟨a,ha,b,hb,e,ne⟩ := coll
    let T := (S.erase a).erase b
    have ht : b ∈ S.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
    have he : T.card + 2 = S.card := by
      unfold T; have := card_erase_add_one ht
      have := card_erase_add_one ha; omega
    have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hc := card_le_card (image_mono (f := f) hsub)
    obtain ⟨p,q,hp,hq,hd,hm⟩ := ih T (by omega)
    have left (i) := mem_erase.mp (hm i).1
    have right (i) := mem_erase.mp (hm i).2.1
    refine ⟨Fin.cons a p,Fin.cons b q,add_inj hp (fun i => (mem_erase.mp (left i).2).1),
      add_inj hq (fun i => (right i).1),?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact ne
      · exact (mem_erase.mp (right _).2).1.symm
      · exact (left _).1
      exact hd _ _
    intro i; cases i using Fin.cases
    · exact ⟨ha,hb,e⟩
    next i => exact ⟨hsub (hm i).1,hsub (hm i).2.1,(hm i).2.2⟩

variable [DecidableEq A] [Nonempty A] [Fintype J] [DecidableEq J] [Fintype A]

def rare (u : J → A) (k : ℕ) (v : J → A) :=
  (Fintype.card J + Fintype.card J) < ((univ.image u) ∪ (univ.image v)).card + 2*k

/-- The first half of the bins may be fixed adversarially. -/
theorem birthday_tail (u : J → A) (k : ℕ) (r : ℚ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hc : 20*r*Fintype.card A + 2*k ≤ (Fintype.card J:ℚ))
    (hn : 2*k ≤ 10*r*Fintype.card J) :
    ((univ.filter (rare u k)).card:ℚ) * (1+r^2)^Fintype.card J ≤
      (Fintype.card A:ℚ)^Fintype.card J := by
  let S := univ.image u
  by_cases ht : S.card + 2*k < Fintype.card J
  · have he (v) : ¬ rare u k v := by
      have h := card_union_le S (univ.image v)
      have hp : (univ.image v).card ≤ Fintype.card J := card_image_le.trans_eq card_univ
      unfold rare; unfold S at *; omega
    rw [filter_false_of_mem (fun v _ => he v)]
    simp
  let Z (_ : Unit) (_ : J) (a : A) := 20*r - (if a ∈ S then 1 else 0)
  have hS : 20*r*Fintype.card A ≤ S.card := by
    have e : (Fintype.card J:ℚ) ≤ S.card + 2*(k:ℚ) := by exact_mod_cast le_of_not_gt ht
    linarith
  have hu : 20*r ≤ 1 := by
    have h := hS.trans (Nat.cast_le.mpr (card_le_univ S))
    exact le_of_mul_le_mul_right (by simpa using h) (by positivity : (0:ℚ) < Fintype.card A)
  have hZ (x j a) : |Z x j a| ≤ 2 := by
    unfold Z; split <;> rw [abs_le] <;> constructor <;> linarith
  have hz (x j) : ∑ a, Z x j a ≤ 0 := by
    unfold Z
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    linarith only [hS]
  have fail (v : J → A) (hv : rare u k v) :
      ∃ x, 10*r*Fintype.card J ≤ ∑ j, Z x j (v j) := by
    let T := univ.filter fun j => v j ∈ S
    have he : S ∪ univ.image v ⊆ S ∪ (univ \ T).image v := by
      intro a ha
      rcases mem_union.mp ha with hs|he
      · exact mem_union_left _ hs
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      by_cases h : v j ∈ S
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun ht => h (mem_filter.mp ht).2⟩,rfl⟩)
    have h := (card_le_card he).trans ((card_union_le ..).trans
      (Nat.add_le_add (show S.card ≤ Fintype.card J from card_image_le.trans_eq card_univ) card_image_le))
    rw [card_sdiff_of_subset (subset_univ T),card_univ] at h
    have hT := card_le_univ T
    have hc' : (T.card:ℚ) < 2*k := by
      exact_mod_cast (show T.card < 2*k by unfold rare at hv; unfold S at h; omega)
    refine ⟨(),?_⟩
    unfold Z
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold T at hc'; linarith only [hc',hn]
  simpa using simultaneous_tail (rare u k) Z r hr hr' hZ hz fail

variable [Fintype I] [DecidableEq I]

def goldGate (a b : J → I) (f : J → I × I) (x : Cube I) (j : J) :=
  table 0x1ee1 ![x (a j),x (b j),x (f j).1,x (f j).2]

omit [DecidableEq J] in
theorem collapse_avoid (a b : J → I) (f : J → I × I) (k : ℕ)
    (hk : 2646*(Fintype.card I+1) ≤ k)
    (h : (univ.image f).card + 2*k ≤ Fintype.card J) : Avoid (goldGate a b f) := by
  classical
  obtain ⟨p,q,hp,hq,hd,hm⟩ := disjoint_pairs f k univ (by rwa [card_univ])
  let G (x : Cube I) i := goldGate a b f (fun v => !(x v)) (p i)
  let H (x : Cube I) i := goldGate a b f (fun v => !(x v)) (q i)
  let w i := ![a (p i),b (p i),a (q i),b (q i)]
  have hc (x i) : (G x i ^^ H x i) = bentTwo (x ∘ w i) := by
    unfold G H goldGate
    rw [(hm i).2.2,(core_boolean _).1,(core_boolean _).1]
    simp [w,bentTwo,Bool.xor_left_comm,Bool.xor_comm]
  obtain ⟨⟨s,t⟩,ht⟩ := bent_avoid G H w hc (by rwa [Fintype.card_fin])
  let y := Function.extend p s (Function.extend q t (fun _ => false))
  refine ⟨y,fun x hx => ht (fun v => !(x v)) (Prod.ext ?_ ?_)⟩
  · funext i
    change G (fun v => !(x v)) i = s i
    simp only [G,Bool.not_not,hx,y,hp.extend_apply]
  funext i
  change H (fun v => !(x v)) i = t i
  have he : ¬∃ j, p j = q i := fun ⟨j,hj⟩ => hd j i hj
  simp only [H,Bool.not_not,hx,y,Function.extend_apply' _ _ _ he,hq.extend_apply]

theorem birthday_scale (m n k : ℚ) (hk : 0 < k) (hn : 4*k ≤ n)
    (hs : 80*k*m^2 ≤ n^2) :
    ∃ r : ℚ, 0 < r ∧ r ≤ 1/4 ∧ 20*r*m^2 + 2*k ≤ n ∧ 2*k ≤ 10*r*n := by
  have hp : 0 < n := by linarith
  refine ⟨k/(5*n),by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_,?_⟩
  · field_simp
    linarith only [hs,mul_le_mul_of_nonneg_left hn hp.le,sq_nonneg n]
  field_simp; linarith

theorem birthday_avoid [Nonempty I] (a b : J ⊕ J → I) (u : J → I × I)
    (k : ℕ) (hk : 2646*(Fintype.card I+1) ≤ k)
    (hn : 4*k ≤ Fintype.card J)
    (hs : 80*k*Fintype.card I^2 ≤ Fintype.card J^2) :
    ∃ r : ℚ, 0 < r ∧ r ≤ 1/4 ∧ 2*k ≤ 10*r*Fintype.card J ∧
      ((univ.filter (rare u k)).card:ℚ) * (1+r^2)^Fintype.card J ≤
        (Fintype.card (I × I):ℚ)^Fintype.card J ∧
      ∀ v, ¬ rare u k v → Avoid (goldGate a b (Sum.elim u v)) := by
  obtain ⟨r,hr,hr',hc,hd⟩ := birthday_scale (Fintype.card I) (Fintype.card J) k
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hn) (by exact_mod_cast hs)
  refine ⟨r,hr,hr',hd,birthday_tail u k r hr hr' ?_ hd,fun v hv => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,← sq]; exact hc
  apply collapse_avoid _ _ _ k hk
  rw [Fintype.card_sum]
  have hsub : univ.image (Sum.elim u v) ⊆ univ.image u ∪ univ.image v := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl i => exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    | inr i => exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact (Nat.add_le_add_right (card_le_card hsub) _).trans (le_of_not_gt hv)
