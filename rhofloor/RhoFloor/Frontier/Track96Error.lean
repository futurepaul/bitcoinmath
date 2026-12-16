module

public import RhoFloor.Frontier.Track96Packing

@[expose] public section
namespace RhoFloor.Track96

open Finset Module Submodule
noncomputable section
variable {n d m r k : ℕ}

def spikes (m n d r k : ℕ) : Fin m → Row n :=
  fun i j => if i.val < k ∧ j.val = d+r+i.val then 1 else 0

private theorem zeros (s : Frame n) :
    weight d (chart m s 0) = 0 := by
  induction m generalizing s with
  | zero => simp [weight]
  | succ m ih =>
    rw [weight,Fin.sum_univ_succ]
    simp only [chart_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,map_zero]
    have h : active d (0 : Row n) = 0 := by simp [active,pivots]
    rw [h,zero_add]
    exact ih _

private theorem fresh_step (s : Frame n) (hs : s.1 = r) (i : Fin n) (hi : i.val = d+r)
    (fixed : ∀ j : Fin n, d+r ≤ j.val → s.2 (Pi.single j 1) = Pi.single j 1) :
    let t := advance s (Pi.single i 1)
    t.1 = r+1 ∧ ∀ j : Fin n, d+(r+1) ≤ j.val → t.2 (Pi.single j 1) = Pi.single j 1 := by
  let y : Row n := Pi.single i 1
  have ne : (pivots s.1 y).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,by omega,by simp [y]⟩⟩
  let a := (pivots s.1 y).min' ne
  have ha : y a = 1 := (mem_filter.mp ((pivots s.1 y).min'_mem ne)).2.2
  have eq : a = i := by
    by_contra hn
    simp [y,hn] at ha
  let b : Fin n := ⟨s.1,by omega⟩
  have ht : advance s y = (s.1+1,s.2.trans (rotate y a b ha)) := by
    simp only [advance,ne,↓reduceDIte]
    rfl
  change (advance s y).1 = _ ∧ _
  constructor
  · rw [ht]; exact congrArg Nat.succ hs
  change ∀ j : Fin n, _ → (advance s y).2 _ = _
  intro j hj
  rw [ht]
  change rotate y a b ha (s.2 (Pi.single j 1)) = _
  rw [fixed j (by omega)]
  apply rotate_fixed
  · exact Pi.single_eq_of_ne (by omega : a ≠ j) _
  exact Pi.single_eq_of_ne (by intro h; have e : s.1 = j.val := congrArg Fin.val h; omega : b ≠ j) _

theorem spike_weight (s : Frame n) (hs : s.1 = r) (hm : k ≤ m) (hn : d+r+k ≤ n)
    (fixed : ∀ j : Fin n, d+r ≤ j.val → s.2 (Pi.single j 1) = Pi.single j 1) :
    weight d (chart m s (spikes m n d r k)) = k := by
  induction k generalizing m r s with
  | zero =>
    rw [show spikes m n d r 0 = 0 by ext; simp [spikes]]
    exact zeros s
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      let i : Fin n := ⟨d+r,by omega⟩
      have hy : spikes (m+1) n d r (k+1) 0 = Pi.single i 1 := by
        funext j
        simp [spikes,Pi.single_apply,Fin.ext_iff,i]
      have ht : (fun j : Fin m => spikes (m+1) n d r (k+1) j.succ) =
          spikes m n d (r+1) k := by
        funext a b
        simp [spikes,show d+r+(a.val+1) = d+(r+1)+a.val by omega]
      have h : active d (Pi.single i 1 : Row n) = 1 := by
        have ne : (pivots d (Pi.single i 1 : Row n)).Nonempty :=
          ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [i],by simp⟩⟩
        simp [active,ne]
      obtain ⟨h₁,h₂⟩ := fresh_step s hs i rfl fixed
      rw [weight,Fin.sum_univ_succ]
      simp only [chart_succ,Fin.cons_zero,Fin.cons_succ,hy,fixed i le_rfl,h,ht]
      rw [add_comm]
      exact congrArg Nat.succ (ih _ h₁ (by omega) (by omega) h₂)

theorem clean_spikes (n d : ℕ) :
    finrank Bit (span Bit (Set.range (spikes n n d 0 d))) ≤ d := by
  let f := fun i : Fin d => fun j : Fin n => if j.val = d+i.val then (1 : Bit) else 0
  have le : span Bit (Set.range (spikes n n d 0 d)) ≤ span Bit (Set.range f) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i.val < d
    · apply subset_span
      exact ⟨⟨i.val,h⟩,by ext; simp [spikes,h,f]⟩
    simp [show spikes n n d 0 d i = 0 by ext; simp [spikes,h]]
  apply (finrank_mono le).trans
  apply (finrank_span_le_card (R := Bit) (Set.range f)).trans
  simp only [Set.toFinset_range]
  exact card_image_le.trans (by simp)

theorem error_escape (hn : n = 4*d) (hd : 4 ≤ d) :
    let x := spikes n n d 0 d
    let y := spikes n n d 0 (d+1)
    (∀ i j, x i j ≠ y i j ↔ i.val = d ∧ j.val = 2*d) ∧
    ∃ D : Equiv.Perm (Square n),
      (∀ z, finrank Bit (span Bit (Set.range z)) ≤ d → ∃ w, D (padWord n d w) = z) ∧
      (∃ w, D (padWord n d w) = x) ∧ ∀ w, D (padWord n d w) ≠ y := by
  intro x y
  constructor
  · intro i j
    unfold x y spikes
    split_ifs <;> simp <;> omega
  have hw : weight d (chart n (standard n) y) = d+1 :=
    spike_weight (standard n) rfl (by omega) (by omega) (fun _ _ => rfl)
  obtain ⟨D,hD,hbad⟩ := decoder hn hd
  exact ⟨D,hD,hD x (clean_spikes n d),hbad y (by omega) (by omega)⟩
