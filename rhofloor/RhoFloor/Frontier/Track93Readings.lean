module

public import RhoFloor.Frontier.Track93Calibration

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n r d a k : ℕ} {X H : Finset (Cube n)} {P : Equiv.Perm (Cube n)}

def readings (P : Equiv.Perm (Cube n)) (X : Finset (Cube n)) :=
  lin (fun x : X => fun h : Word (Cube n) => h x + h (P x))

theorem prefix_reading (m : ℕ) (path : ∀ i < m, P^[i] 0 ∈ X) :
    (fun h => h 0 + h (P^[m] 0)) ∈ readings P X := by
  induction m with
  | zero => simp; exact (readings P X).zero_mem
  | succ m ih =>
    have e : (fun h : Word (Cube n) => h 0 + h (P^[m+1] 0)) =
        (fun h => h 0 + h (P^[m] 0)) + (fun h => h (P^[m] 0) + h (P (P^[m] 0))) := by
      ext h
      simp only [Pi.add_apply,Function.iterate_succ_apply',add_assoc,← add_assoc (h (P^[m] 0)),twice,zero_add]
    rw [e]
    exact add_mem (ih fun i hi => path i (by omega)) (lin_mem
      (fun x : X => fun h : Word (Cube n) => h x + h (P x)) ⟨_,path m m.lt_succ_self⟩)

def PrefixBall (P : Equiv.Perm (Cube n)) (X : Finset (Cube n)) (d : ℕ) :=
  ∀ J : Finset (Fin n), J.card ≤ d → ∃ m, P^[m] 0 = word J ∧ ∀ i < m, P^[i] 0 ∈ X

theorem coefficient_reading (ball : PrefixBall P X d) (J : Finset (Fin n))
    (small : J.card ≤ d) (ne : J.Nonempty) :
    (fun h => coeff h J) ∈ readings P X := by
  have eq : (fun h => coeff h J) = ∑ K ∈ J.powerset, (fun h : Word (Cube n) => h 0+h (word K)) := by
    ext h
    simp [coeff,Finset.sum_apply,sum_add_distrib,card_powerset,ne.card_pos.ne',show (2:B) = 0 by decide]
  rw [eq]
  apply sum_mem
  intro K hk
  obtain ⟨m,e,good⟩ := ball K ((card_le_card (mem_powerset.mp hk)).trans small)
  rw [← e]
  exact prefix_reading m good

theorem calibrated_reading (ball : PrefixBall P X d) (x : Cube n) (hx : x ∈ X) :
    (fun h => corrected d P h x) ∈ readings P X := by
  apply add_mem (lin_mem (fun i : X => fun h : Word (Cube n) => h i + h (P i)) ⟨x,hx⟩)
  let c (J : Finset (Fin n)) := mon (coords id) J x + mon (coords id) J (P x)
  have e : (fun h => low d h x + low d h (P x)) =
      ∑ J ∈ univ.filter (fun s : Finset (Fin n) => s.card ≤ d), c J • (fun h => coeff h J) := by
    ext h
    simp only [low,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,← sum_add_distrib,← mul_add]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  apply sum_mem
  intro J hj
  rcases J.eq_empty_or_nonempty with rfl|ne
  · simp [c]
  exact smul_mem _ _ (coefficient_reading ball J (mem_filter.mp hj).2 ne)

theorem realize_reading (ip : Interpolates X H r)
    (fix : ∀ x, x ∉ X → x ∉ H → P x = x) (gap : r+k+1 < n)
    (u : Word (Word (Cube n))) (hu : u ∈ readings P X) :
    ∃ f ∈ Poly n r, (∀ y ∈ H, f y = 0) ∧
      ∀ h ∈ Poly n (k+1), moment f (h ∘ P) = u h := by
  induction hu using span_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    obtain ⟨f,deg,zero,eq⟩ := ip (Pi.single x.val 1)
    refine ⟨f,deg,zero,fun h hh => ?_⟩
    rw [no_returns fix deg hh gap zero,sum_eq_single_of_mem x.val x.property]
    · simp [eq x x.property]
    intro y hy ne
    simp [eq y hy,Pi.single_eq_of_ne ne]
  | zero => exact ⟨0,zero_mem _,by simp,by simp [moment]⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf,hz,he⟩ := hu
    obtain ⟨g,hg,gz,ge⟩ := hv
    refine ⟨f+g,add_mem hf hg,fun y hy => by simp [hz y hy,gz y hy],fun h hh => ?_⟩
    rw [Pi.add_apply,← he h hh,← ge h hh]
    simp [moment,add_mul,sum_add_distrib]
  | smul c v _ hv =>
    rcases bit c with rfl|rfl
    · exact ⟨0,zero_mem _,by simp,by simp [moment]⟩
    simpa using hv

theorem shared_rows (q : Cube n → Word (Cube n)) (wt : ∀ x ∈ X, (support x).card ≤ a)
    (sep : ∀ x ∈ X, q x ∈ Poly n d ∧ q x x = 1 ∧ ∀ y ∈ H, q x y = 0) :
    let E := fun x => q x * dual a x
    let F := ∑ x ∈ X, E x
    F ∈ Poly n (d+a) ∧ (∀ y ∈ H, F y = 0) ∧ (∀ x ∈ X, F x = 1) ∧
      ∀ x ∈ X, F + E x ∈ Poly n (d+a) ∧
        (∀ g, moment F g + moment (F+E x) g = moment (E x) g) ∧
        ∀ y ∈ X, x ≠ y → (X.filter (fun w => (F+E x) w = 1 ∧ (F+E y) w = 1)).card = X.card - 2 := by
  intro E F
  have deg (x) (hx : x ∈ X) : E x ∈ Poly n (d+a) := by
    unfold Poly; rw [pow_add]; exact mul_mem_mul (sep x hx).1 (dual_degree _)
  have one (x) (hx : x ∈ X) : F x = 1 := by
    unfold F
    rw [Finset.sum_apply,sum_eq_single_of_mem x hx]
    · simp [E,dual_value _ _ (wt x hx),(sep x hx).2.1]
    intro y _ ne
    simp [E,dual_value _ _ (wt x hx),ne]
  have mem : F ∈ Poly n (d+a) := sum_mem deg
  refine ⟨mem,?_,one,fun x hx => ⟨add_mem mem (deg x hx),?_,?_⟩⟩
  · intro y hy
    simp only [F,Finset.sum_apply]
    exact sum_eq_zero fun x hx => by simp [E,(sep x hx).2.2 _ hy]
  · intro g
    simp [moment,add_mul,sum_add_distrib,← add_assoc]
  intro y hy ne
  rw [← dense_overlap hx hy ne]
  congr 1
  ext w
  by_cases hw : w ∈ X
  · by_cases e : x = w
    · subst w; simp [one x hx,E,dual_value _ _ (wt x hx),(sep x hx).2.1]
    by_cases f : y = w
    · subst w; simp [one y hy,E,dual_value _ _ (wt y hy),(sep y hy).2.1]
    simp [hw,one w hw,E,dual_value _ _ (wt w hw),e,f,Ne.symm e,Ne.symm f]
  simp [hw]


end RhoFloor.Track93
