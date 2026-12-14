module
public import RhoFloor.Frontier.Track65Grid

@[expose] public section
namespace RhoFloor.Track65
open Track59 Finset Equiv
noncomputable section

variable {V : Type} [DecidableEq V] {G : Graph V} {c d t u L : ℕ}

omit [DecidableEq V] in
lemma LocalCircuit.append {g h : List (Operation V Bit)}
    (hg : LocalCircuit G g c t) (hh : LocalCircuit G h d u) :
    LocalCircuit G (g++h) (c+d) (t+u) := by
  induction hg with
  | nil => simpa using hh
  | site => exact .site _ ‹_› ‹_› (by assumption)
  | one g a b hab hl hr ht _ ih =>
    rw [Nat.succ_add]; exact .one g a b hab hl hr ht ih
  | two g a b x hab hbx hl hr ht _ ih =>
    rw [Nat.succ_add]; exact .two g a b x hab hbx hl hr ht ih

lemma simulate_append (g h : List (Operation V Bit)) (x : Data V) :
    simulate (g++h) x = simulate h (simulate g x) := by
  induction g generalizing x <;> simp [simulate, *]

def Routes (G : Graph V) (f : V → V) (n : ℕ) :=
  ∃ c ≤ n, ∃ gs : List (Operation V Bit), LocalCircuit G gs c 0 ∧ ∀ x, simulate gs x = x ∘ f

lemma Routes.concat {f g : V → V} (h : Routes G f c) (k : Routes G g d) :
    Routes G (f ∘ g) (c+d) := by
  obtain ⟨a,ha,p,hp,e⟩ := h
  obtain ⟨b,hb,q,hq,r⟩ := k
  exact ⟨a+b,by omega,p++q,hp.append hq,fun x => by rw [simulate_append,r,e]; rfl⟩

lemma Routes.mono {f : V → V} (h : Routes G f c) (hc : c ≤ d) : Routes G f d := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b.trans hc,h⟩

lemma empty_route : Routes G id c := ⟨0,Nat.zero_le _,[],.nil,fun _ => rfl⟩

def cx (a b : V) : Operation V Bit := ⟨a,b,b,id,fun _ => 1,(· + ·)⟩

lemma neighbor_swap (a b : V) (h : Adj G a b) : Routes G (swap a b) 3 := by
  by_cases he : a = b
  · subst a; rw [swap_self]; exact empty_route
  refine ⟨3,le_rfl,[cx a b,cx b a,cx a b],.one _ a b h (.inr rfl) (.inr rfl) (.inl rfl)
    (.one _ a b h (.inl rfl) (.inl rfl) (.inr rfl)
      (.one _ a b h (.inr rfl) (.inr rfl) (.inl rfl) .nil)),?_⟩
  intro x; funext i
  by_cases ha : i = a
  · subst i; simp [simulate,cx,Operation.apply,he,Ne.symm he]; grind
  by_cases hb : i = b
  · subst i; simp [simulate,cx,Operation.apply,Ne.symm he]; grind
  simp [simulate,cx,Operation.apply,ha,hb,swap_apply_def]

def distance (x y : Grid L d) :=
  ∑ i, ((x i).val - (y i).val + ((y i).val - (x i).val))

lemma grid_step {x y : Grid L d} (hne : x ≠ y) :
    ∃ z, Adj (dGridGraph L d) x z ∧ distance z y < distance x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hval : (x i).val ≠ (y i).val := fun h => hi (Fin.ext h)
  let a := (x i).val
  let b := (y i).val
  let v : Fin L := ⟨if a < b then a+1 else a-1,by unfold a b; split <;> omega⟩
  let z := Function.update x i v
  have he : z i = v := Function.update_self ..
  have hf (j : Fin d) (h : j ≠ i) : z j = x j := Function.update_of_ne h ..
  refine ⟨z,?_,?_⟩
  · by_cases h : a < b
    · exact .inl (mem_filter.mpr ⟨mem_univ _,i,by simp [he,v,h,a],fun j hj => (hf j hj).symm⟩)
    · exact .inr (mem_filter.mpr ⟨mem_univ _,i,by
        change (z i).val + 1 = (x i).val
        rw [he]; simp [v,h]; unfold a b at *; omega,hf⟩)
  unfold distance
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase (s := univ) (fun j =>
    (x j).val - (y j).val + ((y j).val - (x j).val)) (mem_univ i)]
  apply Nat.add_lt_add_of_lt_of_le
  · rw [he]; simp only [v,a,b]; split <;> omega
  · exact le_of_eq (sum_congr rfl (fun j hj => by rw [hf j (mem_erase.mp hj).1]))

lemma grid_swap (x y : Grid L d) : Routes (dGridGraph L d) (swap x y) (6 * distance x y) := by
  by_cases he : x = y
  · subst x; rw [swap_self]; exact empty_route
  obtain ⟨z,hz,hd⟩ := grid_step he
  have e := neighbor_swap x z hz
  by_cases hy : z = y
  · subst z; exact e.mono (by omega)
  have h := (e.concat (grid_swap z y)).concat e
  have heq : (swap x z ∘ swap z y) ∘ swap x z = (swap x y : Grid L d → Grid L d) := by
    change ⇑(swap x z * swap z y * swap x z) = _
    rw [swap_comm x z,swap_comm z y,swap_mul_swap_mul_swap (Ne.symm hy) (Ne.symm he)]
  rw [heq] at h
  exact h.mono (by omega)
termination_by distance x y

lemma grid_diam (x y : Grid L d) : distance x y ≤ d*L := by
  calc
    _ ≤ ∑ _ : Fin d, L := sum_le_sum (fun i _ => by omega)
    _ = _ := by simp

def paired (f : V → V) (s : Finset V) (x : V) := if x ∈ s ∨ f x ∈ s then f x else x

lemma involution_route (f : V → V) (hf : Function.Involutive f)
    (sw : ∀ x, Routes G (swap x (f x)) c)
    (s : Finset V) (hs : ∀ x ∈ s, f x ∉ s) : Routes G (paired f s) (s.card*c) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show paired f ∅ = id by funext i; simp [paired]]
    exact empty_route
  | @insert a s ha ih =>
    have hfa : f a ∉ s := fun h => hs a (mem_insert_self ..) (mem_insert_of_mem h)
    have e : paired f (insert a s) = paired f s ∘ swap a (f a) := by
      funext i
      by_cases hi : i = a
      · subst i; simp [paired,hfa,hf a,ha]
      by_cases hj : i = f a
      · subst i; simp [paired,hfa,hf a,ha]
      have hk : f i ≠ a := fun h => hj ((hf i).symm.trans (congrArg f h))
      simp [paired,swap_apply_def,hi,hj,hk]
    rw [e,card_insert_of_notMem ha,Nat.succ_mul]
    exact (ih fun i h hi => hs i (mem_insert_of_mem h) (mem_insert_of_mem hi)).concat (sw a)

theorem grid_cnot_ub (L d : ℕ) : Routes (dGridGraph L d) reverseGrid (6*d*L^d*L) := by
  let e := Fintype.equivFin (Grid L d)
  let s := univ.filter fun x => e x < e (reverseGrid x)
  have hi : Function.Involutive (reverseGrid (L := L) (d := d)) :=
    fun x => funext fun i => Fin.rev_involutive _
  have dis : ∀ x ∈ s, reverseGrid x ∉ s := by
    intro x hx h
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp h).2
    rw [hi x] at h2
    exact h1.not_ge h2.le
  have eq : paired reverseGrid s = reverseGrid := by
    funext x; unfold paired
    split
    · rfl
    · rename_i hn
      apply e.injective
      have h1 : ¬ e x < e (reverseGrid x) := fun h => hn (.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
      have h2 : ¬ e (reverseGrid x) < e x := fun h =>
        hn (.inr (mem_filter.mpr ⟨mem_univ _,by rwa [hi x]⟩))
      exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
  have h := involution_route reverseGrid hi (fun x =>
    (grid_swap x (reverseGrid x)).mono (Nat.mul_le_mul_left 6 (grid_diam _ _))) s dis
  rw [eq] at h
  have hs : s.card ≤ L^d := by simpa [Grid] using card_le_univ s
  exact h.mono ((Nat.mul_le_mul_right _ hs).trans (le_of_eq (by ring)))

theorem grid_theta {R : Type} {gs : List (Operation (Grid L d) R)}
    (hl : 2 ≤ L) (h : LocalCircuit (dGridGraph L d) gs c t) (init : Grid L d → Bit → R)
    (out : Grid L d → R → Bit)
    (he : ∀ x : Data (Grid L d), ∀ i, x (reverseGrid i) =
      out i (simulate gs (fun j => init j (x j)) i)) :
    d*L^d*L ≤ 4*(c+2*t) ∧ Routes (dGridGraph L d) reverseGrid (6*d*L^d*L) := by
  refine ⟨?_,grid_cnot_ub L d⟩
  have hx := grid_nonlinear_lb h init out he
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.add_sub_cancel] at hx
    have hs : L^2 ≤ 8*(L^2/4) := by have := Nat.pow_le_pow_left hl 2; omega
    rw [pow_succ]
    linarith [Nat.mul_le_mul_left ((d+1)*L^d) hs]

end
end RhoFloor.Track65
