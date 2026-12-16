module
public import RhoFloor.Frontier.Track119Plain

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

def stepLaw (alive : ℕ → Finset X) (rank : ℕ → X → ℕ) (r t : ℕ) :=
  ∀ i < t, ∀ k, #{x ∈ alive (i+1) | rank i x = k ∧ rank (i+1) x = k}*2^r ≤
    #{x ∈ alive i | rank i x = k}

theorem filter_count (alive : ℕ → Finset X) (rank : ℕ → X → ℕ) (r t E : ℕ)
    (down : ∀ i, alive (i+1) ⊆ alive i) (mono : ∀ i x, rank i x ≤ rank (i+1) x)
    (cap : ∀ i x, rank i x ≤ E) (law : stepLaw alive rank r t) :
    (alive t).card * 2^(r*(t-E)) ≤ 2^t*Fintype.card X := by
  let w (i : ℕ) (x : X) := (2^r)^(i-rank i x)
  have price (i : ℕ) (hi : i ≤ t) : ∑ x ∈ alive i, w i x ≤ 2^i*Fintype.card X := by
    induction i with
    | zero => simpa [w] using card_le_univ (alive 0)
    | succ i ih =>
      specialize ih (by omega)
      let same (x : X) := rank (i+1) x = rank i x
      let S := (alive (i+1)).filter same
      have stay : ∑ x ∈ S, w (i+1) x ≤ ∑ x ∈ alive i, w i x := by
        have map (s : Finset X) (f : X → ℕ) := sum_fiberwise_of_maps_to (s := s) (t := range (E+1))
          (g := rank i) (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (cap i x))) f
        rw [← map S (w (i+1)),← map (alive i) (w i)]
        apply sum_le_sum
        intro k _
        let P := S.filter fun x => rank i x = k
        let Q := (alive i).filter fun x => rank i x = k
        have sz : P.card*2^r ≤ Q.card := by
          have e : P = (alive (i+1)).filter (fun x => rank i x = k ∧ rank (i+1) x = k) := by
            ext x
            simp only [P,S,same,mem_filter]
            grind
          rw [e]
          exact law i hi k
        have eq : ∑ x ∈ Q, w i x = Q.card*(2^r)^(i-k) := by
          rw [← smul_eq_mul,← sum_const]
          exact sum_congr rfl fun x hx => by simp [w,(mem_filter.mp hx).2]
        apply le_trans _ eq.ge
        apply le_trans _ (Nat.mul_le_mul_right _ sz)
        rw [mul_assoc,← pow_succ',← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro x hx
        obtain ⟨hx',a⟩ := mem_filter.mp hx
        have b : rank (i+1) x = rank i x := (mem_filter.mp hx').2
        unfold w
        exact Nat.pow_le_pow_right (by positivity) (by omega)
      have grow : ∑ x ∈ (alive (i+1)).filter (fun x => ¬same x), w (i+1) x ≤
          ∑ x ∈ alive i, w i x := by
        apply le_trans _ (sum_le_sum_of_subset (f := w i) (s := (alive (i+1)).filter (fun x => ¬same x))
          ((filter_subset ..).trans (down i)))
        apply sum_le_sum
        intro x hx
        have h : rank (i+1) x ≠ rank i x := (mem_filter.mp hx).2
        have := mono i x
        exact Nat.pow_le_pow_right (by positivity) (by omega)
      rw [← sum_filter_add_sum_filter_not (alive (i+1)) same,pow_succ]
      exact (add_le_add (stay.trans ih) (grow.trans ih)).trans (by ring_nf; exact le_rfl)
  apply le_trans _ (price t le_rfl)
  rw [pow_mul,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_left (cap t x) _)

variable {F B : Type} [Fintype F] [Fintype B] [Nonempty B]

theorem local_to_dense (N d H C E t : ℕ) (charts : Fintype.card F ≤ 2^((d+1)*N))
    (gap : C+1 < H) (size : t = steps N d H C E)
    (alive : F → ℕ → Finset (Tape B t)) (rank : F → ℕ → Tape B t → ℕ)
    (down : ∀ a i, alive a (i+1) ⊆ alive a i)
    (mono : ∀ a i x, rank a i x ≤ rank a (i+1) x)
    (cap : ∀ a i x, rank a i x ≤ E)
    (law : ∀ a, stepLaw (alive a) (rank a) (H-C) t) :
    ∃ x : Tape B t, Dense x ∧ ∀ a, x ∉ alive a t := by
  let P := univ.filter (fun x : Tape B t => Dense x)
  let q := 2^((H-C)*(t-E))
  by_contra! h
  have sub : P ⊆ univ.biUnion (fun a => alive a t) := by
    intro x hx
    obtain ⟨a,ha⟩ := h x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
  have start := Nat.mul_le_mul_right q ((card_le_card sub).trans card_biUnion_le)
  rw [sum_mul] at start
  have bound := start.trans (sum_le_sum fun a _ =>
    filter_count (alive a) (rank a) _ _ _ (down a) (mono a) (cap a) (law a))
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at bound
  have neg := (strict_integer N d H C E gap).1
  rw [← size] at neg
  have e : 2*(Fintype.card F*2^t) ≤ q := by
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ charts)).trans
    rw [← pow_add,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) neg
  have atom : Fintype.card (Tape B t) < 2*P.card := central_atom B t
  apply (Nat.mul_lt_mul_of_pos_right atom (show 0 < q by unfold q; positivity)).not_ge
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 2 bound).trans
  rw [← mul_assoc,mul_comm (Fintype.card (Tape B t))]
  exact Nat.mul_le_mul_right _ e


def lowerDegree (d j : ℕ) : Submodule Bit (Cube d → Bit) where
  carrier := {f | Degree j f}
  zero_mem' := degree_const _ _
  add_mem' := fun hx hy => degree_sum _ _ _ hx hy
  smul_mem' := fun a _ hx => degree_scale _ a _ hx

variable {N d t : ℕ}

def clipped (D : ℕ) (A : Cube d → Cube N) (i : ℕ) (x : Tape (Raw N t) t) :=
  ∑ j : Fin D, min d (finrank Bit (Submodule.span Bit
    (Set.range fun k : {k : Fin t // k.val < i} => (lowerDegree d (j.val+1)).mkQ
      (fun y => triangularGate x (A y) k.val))))

def survives (D : ℕ) (A : Cube d → Cube N) (i : ℕ) :=
  univ.filter fun x : Tape (Raw N t) t =>
    ∀ k : Fin t, k.val < i → Degree D (fun y => triangularGate x (A y) k)

theorem clipped_mono (D : ℕ) (A : Cube d → Cube N) (i : ℕ) (x : Tape (Raw N t) t) :
    clipped D A i x ≤ clipped D A (i+1) x := by
  apply sum_le_sum
  intro j _
  apply min_le_min_left
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨⟨k,hk⟩,rfl⟩
  exact ⟨⟨k,Nat.lt_succ_of_lt hk⟩,rfl⟩

theorem clipped_cap (D : ℕ) (A : Cube d → Cube N) (i : ℕ) (x : Tape (Raw N t) t) :
    clipped D A i x ≤ D*d := by
  unfold clipped
  apply le_trans (sum_le_sum fun _ _ => min_le_left ..)
  simp

/-- The only probability input here is the single-step stationary count on
the concrete space of ordered programs. No pattern or union bound is assumed. -/
theorem dense_plain (D : ℕ) (big : 2*D+5 < d)
    (size : t = steps N d d (D+D+4) (D*d))
    (chart : F → Cube d → Cube N) (charts : Fintype.card F ≤ 2^((d+1)*N))
    (stationary : ∀ a, stepLaw (survives (t := t) D (chart a)) (clipped D (chart a))
      (d-(D+D+4)) t) :
    ∃ p : Tape (Raw N t) t, (t-1)*(t-2) ≤ 2*p.1.card ∧
      ∀ a, ∃ j, ¬ Degree D (fun x => triangularGate p (chart a x) j) := by
  have down (a : F) (i : ℕ) : survives (t := t) D (chart a) (i+1) ⊆ survives D (chart a) i := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun k h => (mem_filter.mp hx).2 k (Nat.lt_succ_of_lt h)⟩
  obtain ⟨p,h,ob⟩ := local_to_dense N d d (D+D+4) (D*d) t charts (by omega) size
    _ (fun a => clipped D (chart a)) down (fun a => clipped_mono D (chart a))
    (fun a => clipped_cap D (chart a)) stationary
  refine ⟨p,h,fun a => ?_⟩
  by_contra! fail
  exact ob a (mem_filter.mpr ⟨mem_univ _,fun j _ => fail j⟩)

end
end RhoFloor.Track119
