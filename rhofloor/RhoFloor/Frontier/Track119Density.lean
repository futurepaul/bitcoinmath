module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

def slots (t : ℕ) := (t-1)*(t-2)

theorem even_slots (t : ℕ) : slots t = 2*(slots t/2) := by
  have h : Even (slots t) := by
    unfold slots
    rcases Nat.even_or_odd (t-1) with e|o
    · exact e.mul_right _
    rw [Nat.odd_iff] at o
    exact Even.mul_left (by rw [Nat.even_iff]; omega) _
  rw [Nat.even_iff] at h
  omega

abbrev Tape (B : Type) (t : ℕ) := Finset (Fin (slots t)) × B

def Dense {B : Type} {t : ℕ} (x : Tape B t) := slots t ≤ 2*x.1.card

/-- Complement pairs give symmetry. A central subset gives strictness, even at zero. -/
theorem central_atom (B : Type) [Fintype B] [Nonempty B] (t : ℕ) :
    Fintype.card (Tape B t) < 2 * #{x : Tape B t | Dense x} := by
  let D := univ.filter (fun x : Tape B t => Dense x)
  let e : Tape B t ≃ Tape B t :=
    ⟨fun x => (x.1ᶜ,x.2),fun x => (x.1ᶜ,x.2),by intro x; simp,by intro x; simp⟩
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (slots t))))
    (show slots t/2 ≤ _ by simp; omega)
  let mid : Tape B t := (z,Classical.arbitrary B)
  have sym (x : Tape B t) : (e x).1.card = slots t-x.1.card := by
    simp [e,card_compl]
  have h : Dᶜ.map e.toEmbedding ⊂ D := by
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      have a : ¬ slots t ≤ 2*x.1.card := fun a => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,a⟩)
      apply mem_filter.mpr
      exact ⟨mem_univ _,show slots t ≤ 2*(e x).1.card by rw [sym]; omega⟩
    intro sub
    have eq : 2*mid.1.card = slots t := by simpa [mid,hz] using (even_slots t).symm
    have hm : mid ∈ D := mem_filter.mpr ⟨mem_univ _,eq.ge⟩
    obtain ⟨x,hx,he⟩ := mem_map.mp (sub hm)
    have a : ¬ slots t ≤ 2*x.1.card := fun a => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,a⟩)
    change e x = mid at he
    rw [← he,sym] at eq
    omega
  have lt := card_lt_card h
  rw [card_map,card_compl] at lt
  change _ < 2*D.card
  omega

def height (b d : ℕ) := (b+1)*d
def margin (b D : ℕ) := 8*b^2+(b+1)*D+D+4
def steps (N d H C X : ℕ) := X+1+((d+1)*N+X)/(H-C-1)

theorem strict_integer (N d H C X : ℕ) (gap : C+1 < H) :
    let t := steps N d H C X
    (d+1)*N+t+1 ≤ (H-C)*(t-X) ∧
    (H-C-1)*(t-X-1) ≤ (d+1)*N+X := by
  let m := (d+1)*N+X
  let r := H-C-1
  have h := Nat.lt_mul_div_succ m (show 0 < r by unfold r; omega)
  have e := Nat.mul_div_le m r
  have a : H-C = r+1 := by unfold r; omega
  intro t
  have b : t-X = m/r+1 := by simp [t,steps,m,r,add_assoc,add_comm]
  rw [b,a,add_mul r 1,one_mul]
  change m < r*(m/r+1) at h
  unfold m at *
  constructor
  · have te : t = X+1+((d+1)*N+X)/r := rfl
    omega
  simpa using e

theorem filtered_budget {I : Type} [Fintype I] (rank : ℕ → I → ℕ) (H t : ℕ)
    (mono : ∀ k i, rank k i ≤ rank (k+1) i) :
    #{k ∈ range t | ∃ i, rank k i < H ∧ rank k i < rank (k+1) i} ≤ Fintype.card I*H := by
  let P (k) := ∑ i, min H (rank k i)
  have strong (n : ℕ) :
      #{k ∈ range n | ∃ i, rank k i < H ∧ rank k i < rank (k+1) i} ≤ P n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_add_one,filter_insert]
      have le (i : I) (_ : i ∈ univ) : min H (rank n i) ≤ min H (rank (n+1) i) :=
        min_le_min_left _ (mono n i)
      split
      · rename_i e
        obtain ⟨i,h,k⟩ := e
        have inc : P n < P (n+1) :=
          sum_lt_sum le ⟨i,mem_univ _,by omega⟩
        exact (card_insert_le ..).trans (by omega)
      exact ih.trans (sum_le_sum le)
  exact (strong t).trans (by
    simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ => min_le_left H (rank t i)))

theorem surviving_half {X F : Type} [Fintype X] [DecidableEq X] [Fintype F] (N d H C t E : ℕ)
    (charts : Fintype.card F ≤ 2^((d+1)*N)) (bad : F → Finset X)
    (count : F → Finset (Fin t) → ℕ → ℕ)
    (start : ∀ a p, count a p 0 ≤ Fintype.card X)
    (step : ∀ a p i, i < t-E → count a p (i+1)*2^(H-C) ≤ count a p i)
    (cover : ∀ a, (bad a).card ≤ ∑ p, count a p (t-E))
    (neg : (d+1)*N+t+1 ≤ (H-C)*(t-E)) :
    2*(univ.biUnion bad).card ≤ Fintype.card X := by
  let q := 2^((H-C)*(t-E))
  have contraction (a p) (n) (hn : n ≤ t-E) :
      count a p n * 2^((H-C)*n) ≤ Fintype.card X := by
    induction n with
    | zero => simpa using start a p
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,mul_comm (2^_),← mul_assoc]
      exact (Nat.mul_le_mul_right _ (step a p n hn)).trans (ih (by omega))
  have per (a) : (bad a).card*q ≤ 2^t*Fintype.card X := by
    apply (Nat.mul_le_mul_right q (cover a)).trans
    rw [sum_mul]
    simpa [q] using sum_le_sum (s := (univ : Finset (Finset (Fin t))))
      (fun p _ => contraction a p _ le_rfl)
  have union := Nat.mul_le_mul_right q (card_biUnion_le (s := univ) (t := bad))
  rw [sum_mul] at union
  have bound := union.trans (sum_le_sum (fun a _ => per a))
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at bound
  have e : 2*(Fintype.card F*2^t) ≤ q := by
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ charts)).trans
    rw [← pow_add,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) neg
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by unfold q; positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 2 bound).trans
  rw [← mul_assoc,mul_comm (Fintype.card X)]
  exact Nat.mul_le_mul_right _ e

/-- The bits in the first coordinate are precisely the unrestricted older slots. -/
theorem dense_construction {B F : Type} [Fintype B] [Nonempty B] [Fintype F]
    (N d b D : ℕ) (gap : margin b D+1 < height b d)
    (charts : Fintype.card F ≤ 2^((d+1)*N))
    (t : ℕ) (size : t = steps N d (height b d) (margin b D) (D*height b d))
    (bad : F → Finset (Tape B t)) (count : F → Finset (Fin t) → ℕ → ℕ)
    (start : ∀ a p, count a p 0 ≤ Fintype.card (Tape B t))
    (step : ∀ a p i, i < t-D*height b d →
      count a p (i+1)*2^(height b d-margin b D) ≤ count a p i)
    (cover : ∀ a, (bad a).card ≤ ∑ p, count a p (t-D*height b d)) :
    ∃ x : Tape B t, (t-1)*(t-2) ≤ 2*x.1.card ∧ ∀ a, x ∉ bad a := by
  have neg := (strict_integer N d _ _ (D*height b d) gap).1
  rw [← size] at neg
  have survival := surviving_half N d _ _ t _ charts bad count start step cover neg
  by_contra! h
  have sub : univ.filter (fun x : Tape B t => Dense x) ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨a,ha⟩ := h x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
  exact (central_atom B t).not_ge ((Nat.mul_le_mul_left _ (card_le_card sub)).trans survival)

theorem plain_size (N d D : ℕ) (big : 2*D+5 < d) :
    let t := steps N d (height 0 d) (margin 0 D) (D*height 0 d)
    N ≤ t ∧ (d-(2*D+5))*(t-D*d-1) ≤ (d+1)*N+D*d := by
  simp only [height,margin,zero_add,one_mul,show 8*(0:ℕ)^2 = 0 by decide]
  have g : D+D+4+1 < d := by omega
  have a := strict_integer N d d _ (D*d) g
  have aux : d-(D+D+4)-1 = d-(2*D+5) := by omega
  refine ⟨?_,by rw [← aux]; exact a.2⟩
  have x := a.1
  let t := steps N d d (D+D+4) (D*d)
  have h : (d-(D+D+4))*(t-D*d) ≤ d*t := Nat.mul_le_mul (by omega) (by omega)
  by_contra! e
  change t < N at e
  nlinarith [Nat.mul_le_mul_left d e.le]

end
end RhoFloor.Track119
