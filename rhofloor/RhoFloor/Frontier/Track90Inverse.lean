module

public import RhoFloor.Frontier.Track90Parity

@[expose] public section
namespace RhoFloor.Track90
open Finset


private theorem parity_add (n x y : ℕ) :
    weightBits n (x ^^^ y)%2 = (weightBits n x + weightBits n y)%2 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [weightBits,Nat.xor_div_two]
    have h : (x ^^^ y)%2 = x%2 ^^^ y%2 := by
      rw [← Nat.and_one_is_mod,Nat.and_xor_distrib_right,Nat.and_one_is_mod,Nat.and_one_is_mod]
    rw [h]
    have e := ih (x/2) (y/2)
    rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> rw [hx,hy] <;> simp <;> omega

private theorem orth_sum {p x y : ℕ} (hx : parity32 p x = 0) (hy : parity32 p y = 0) :
    parity32 p (x ^^^ y) = 0 := by
  unfold parity32 at *
  rw [Nat.and_xor_distrib_left,weight32_eq,parity_add,Nat.add_mod,← weight32_eq,← weight32_eq,hx,hy]

private theorem orth_span (l : List ℕ) (p : ℕ) (h : ∀ x ∈ l, parity32 p x = 0) :
    ∀ x ∈ tables l, parity32 p x = 0 := by
  induction l with
  | nil => simp [tables,parity32]; decide +kernel
  | cons a l ih =>
    specialize ih (fun _ hx => h _ (.tail _ hx))
    intro x hx
    change x ∈ tables l ++ (tables l).map (fun y => y ^^^ a) at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ih _ hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact orth_sum (ih _ hy) (h _ (.head _))

private theorem orth_product (l : List ℕ) (p : ℕ)
    (h : ∀ x ∈ l, ∀ y ∈ l, parity32 p (x &&& y) = 0) :
    ∀ x ∈ tables l, ∀ y ∈ tables l, parity32 p (x &&& y) = 0 := by
  intro x hx y hy
  have he (a b : ℕ) : parity32 p (a &&& b) = parity32 (p &&& b) a := by
    unfold parity32
    rw [Nat.and_comm a,← Nat.and_assoc]
  rw [he]
  refine orth_span l _ (fun a ha => ?_) x hx
  rw [← he,Nat.and_comm,he]
  exact orth_span l _ (fun b hb => by rw [← he,Nat.and_comm]; exact h a ha b hb) _ hy

def firstSpace (g : ℕ) := joined affinePool g

private theorem first_eq (g : ℕ) : firstSpace g = (tables (g::inputMasks)).toFinset := by
  ext x; simp [firstSpace,affinePool,affine5,tables,joined]

/-- Each first direction has a functional killing the full quadratic
product space, plus a family killing its linear space on selected cuts. -/
theorem inverse_tests {g : ℕ} (hg : g ∈ firstMasks) :
    ∃ m, parity32 m 4196241618 = 1 ∧
      (∀ u ∈ firstSpace g, parity32 m u = 0) ∧
      (∀ u ∈ firstSpace g, ∀ v ∈ firstSpace g, parity32 m (u &&& v) = 0) ∧
      ∀ v ∈ firstSpace g, m &&& v = m ∨
        ∃ p, p &&& v = 0 ∧ parity32 p 4196241618 = 1 ∧
          ∀ u ∈ firstSpace g, parity32 p u = 0 := by
  have he : probes.map Prod.fst = firstMasks := by decide +kernel
  rw [← he] at hg
  obtain ⟨⟨g,l,m⟩,h,rfl⟩ := List.mem_map.mp hg
  have e := List.all_eq_true.mp parity_sieve _ h
  simp only [passMasks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,Bool.or_eq_true] at e
  obtain ⟨⟨⟨⟨hm,hm'⟩,hp⟩,hs⟩,cover⟩ := e
  simp only [first_eq,List.mem_toFinset]
  refine ⟨m,hm,orth_span _ _ hm',orth_product _ _ hp,fun v hv => ?_⟩
  rcases cover _ hv with h|⟨p,hh,ht⟩
  · exact .inl h
  exact .inr ⟨p,ht,(hs p hh).1,orth_span _ _ (hs p hh).2⟩

private theorem serial {S : Finset ℕ} {b x y : ℕ} (hc : closedXor S) (h1 : 4294967295 ∈ S)
    (hb : b < 2^32) (bound : ∀ v ∈ S, v < 2^32)
    (hx : x ∈ joined S b) (hy : y ∈ joined S b)
    (h : 4196241618 ∈ joined (joined S b) (x &&& y)) :
    (∃ a ∈ joined S b, ∃ u ∈ S, ∃ v ∈ S, 4196241618 = a ^^^ (u &&& v)) ∨
    ∃ a ∈ S, ∃ u ∈ S, ∃ v ∈ S, 4196241618 = a ^^^ ((u ^^^ b) &&& v) := by
  have one (t : ℕ) (ht : t < 2^32) : t &&& 4294967295 = t :=
    (Nat.and_two_pow_sub_one_eq_mod t 32).trans (Nat.mod_eq_of_lt ht)
  have chain (a u v : ℕ) (ha : a ∈ joined S b) (hu : u ∈ S) (hv : v ∈ S)
      (e : a ^^^ ((u ^^^ b) &&& v) = 4196241618) :
      ∃ c ∈ S, ∃ w ∈ S, ∃ z ∈ S, 4196241618 = c ^^^ ((w ^^^ b) &&& z) := by
    rcases joined_mem.mp ha with h|⟨c,hh,rfl⟩
    · exact ⟨_,h,_,hu,_,hv,e.symm⟩
    refine ⟨_,hc.2 _ hh _ hu,u,hu,_,hc.2 _ h1 _ hv,?_⟩
    rw [← e,Nat.and_xor_distrib_left,one _ (Nat.xor_lt_two_pow (bound u hu) hb),
      ← Nat.xor_assoc, Nat.xor_assoc c u,xor_cancel]
  rcases joined_mem.mp h with h|⟨a,ha,e⟩
  · exact .inl ⟨_,h,0,hc.1,0,hc.1,by simp⟩
  rcases joined_mem.mp hx with hx|⟨u,hu,rfl⟩ <;> rcases joined_mem.mp hy with hy|⟨v,hv,rfl⟩
  · exact .inl ⟨_,ha,_,hx,_,hy,e.symm⟩
  · rw [Nat.and_comm] at e
    exact .inr (chain _ _ _ ha hv hx e)
  · exact .inr (chain _ _ _ ha hu hy e)
  right
  apply chain a u (4294967295 ^^^ (u ^^^ v)) ha hu (hc.2 _ h1 _ (hc.2 _ hu _ hv))
  rw [← e]
  have eq : 4294967295 ^^^ (u ^^^ v) = 4294967295 ^^^ ((u ^^^ b) ^^^ (v ^^^ b)) := by
    rw [Nat.xor_comm v b,Nat.xor_assoc u b,xor_cancel]
  rw [eq,Nat.and_xor_distrib_left,one _ (Nat.xor_lt_two_pow (bound u hu) hb),
    Nat.and_xor_distrib_left,Nat.and_self,xor_cancel]

theorem no_third_gate {g r s x y : ℕ} (hg : g ∈ firstMasks)
    (hr : r ∈ firstSpace g) (hs : s ∈ firstSpace g)
    (hx : x ∈ joined (firstSpace g) (r &&& s)) (hy : y ∈ joined (firstSpace g) (r &&& s)) :
    4196241618 ∉ joined (joined (firstSpace g) (r &&& s)) (x &&& y) := by
  intro h
  have bound : ∀ v ∈ firstSpace g, v < 2^32 := by
    have ga : ∀ a ∈ firstMasks, a < 2^32 := by decide +kernel
    have ba : ∀ a ∈ affinePool, a < 2^32 := by decide +kernel
    intro v hv
    rcases joined_mem.mp hv with h|⟨a,ha,rfl⟩
    · exact ba _ h
    exact Nat.xor_lt_two_pow (ba _ ha) (ga _ hg)
  obtain ⟨m,hm,ha,hp,cover⟩ := inverse_tests hg
  have hb : parity32 m (r &&& s) = 0 := hp _ hr _ hs
  rcases serial (joined_closed affine_spec.1 g) (joined_sub _ _ affine_spec.2.2)
    (Nat.and_lt_two_pow r (bound _ hs)) bound hx hy h with
    ⟨a,hj,u,hu,v,hv,e⟩ | ⟨a,hj,u,hu,v,hv,e⟩
  · have Z : parity32 m a = 0 := by
      rcases joined_mem.mp hj with h|⟨a',h',rfl⟩
      · exact ha _ h
      exact orth_sum (ha _ h') hb
    rw [e,orth_sum Z (hp _ hu _ hv)] at hm
    exact Nat.zero_ne_one hm
  rcases cover _ hv with he | ⟨p,he,hp',hh⟩
  · have hz := orth_sum (ha _ hu) hb
    have z : parity32 m ((u ^^^ r &&& s) &&& v) = 0 := by
      unfold parity32
      rw [Nat.and_comm (u ^^^ _),← Nat.and_assoc,he]; exact hz
    rw [e,orth_sum (ha _ hj) z] at hm
    exact Nat.zero_ne_one hm
  have z : parity32 p ((u ^^^ r &&& s) &&& v) = 0 := by
    unfold parity32
    rw [Nat.and_comm (u ^^^ _),← Nat.and_assoc,he,Nat.zero_and]
    decide +kernel
  rw [e,orth_sum (hh _ hj) z] at hp'
  exact Nat.zero_ne_one hp'

theorem inverse_low_exclusion {V : Finset ℕ} (p : XorGates affinePool 3 V) : 4196241618 ∉ V := by
  cases p with
  | @step _ _ x y p hx hy =>
    cases p with
    | @step _ _ r s p hr hs =>
      cases p with
      | @step _ _ u v p hu hv =>
        cases p
        obtain ⟨g,hg,he⟩ := first_gate hu hv
        have h₁ := joined_le (joined_closed affine_spec.1 g) (joined_sub _ _) he
        have h₂ := joined_le (joined_closed (joined_closed affine_spec.1 g) (r &&& s))
          (Subset.trans h₁ (joined_sub ..)) (joined_new (joined_closed affine_spec.1 g) _)
        intro hz
        apply no_third_gate hg (h₁ hr) (h₁ hs) (h₂ hx) (h₂ hy)
        exact joined_le (joined_closed (joined_closed (joined_closed affine_spec.1 g) (r &&& s)) (x &&& y))
            (Subset.trans h₂ (joined_sub ..))
            (joined_new (joined_closed (joined_closed affine_spec.1 g) (r &&& s)) _) hz

end RhoFloor.Track90
