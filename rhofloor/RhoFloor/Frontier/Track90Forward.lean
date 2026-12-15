module

public import RhoFloor.Frontier.Track90Code

@[expose] public section
namespace RhoFloor.Track90
open Finset


def fixAffine (x : ℕ) :=
  let t := if x%2 = 0 then 0 else 4294967295
  let y := x ^^^ t
  t ^^^ (if y.testBit 1 then 2863311530 else 0) ^^^ (if y.testBit 2 then 3435973836 else 0) ^^^
    (if y.testBit 4 then 4042322160 else 0) ^^^ (if y.testBit 8 then 4278255360 else 0) ^^^
    (if y.testBit 16 then 4294901760 else 0)

theorem first_gate {x y : ℕ} (hx : x ∈ affinePool) (hy : y ∈ affinePool) :
    ∃ g ∈ firstMasks, x &&& y ∈ joined affinePool g := by
  have e : (affine5.all fun a => affine5.all fun b =>
      let z := a &&& b
      let u := fixAffine z
      affine5.contains u && (decide (u = z) || firstMasks.contains (u ^^^ z))) = true := by
    decide +kernel
  obtain ⟨ha,hg⟩ := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp (List.all_eq_true.mp e x (List.mem_toFinset.mp hx)) y
      (List.mem_toFinset.mp hy))
  have hu : fixAffine (x &&& y) ∈ affinePool := List.mem_toFinset.mpr (List.contains_iff_mem.mp ha)
  rcases Bool.or_eq_true_iff.mp hg with h|h
  · rw [of_decide_eq_true h] at hu
    exact ⟨3947520,by decide,joined_sub _ _ hu⟩
  exact ⟨_,List.contains_iff_mem.mp h,joined_mem.mpr (.inr ⟨_,hu,xor_cancel ..⟩)⟩

def cosetIndices : List (ℕ × ℕ) :=
  [ (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (15, 0),
    (17, 0), (23, 0), (26, 0), (27, 15), (23, 15), (19, 15), (16, 15), (11, 15), (9, 15), (3, 15),
    (2, 15), (18, 27), (15, 27), (25, 27), (23, 27), (1, 27), (2, 27), (4, 26), (0, 26), (11, 26),
    (8, 26), (24, 21), (23, 21), (28, 21), (27, 21), (20, 21), (19, 21), (21, 1), (16, 1), (30, 1),
    (24, 1), (26, 14), (25, 14), (8, 11), (12, 11), (26, 11), (28, 11), (20, 4), (22, 4), (16, 4),
    (18, 4), (0, 4), (2, 4), (24, 16), (29, 16), (10, 16), (13, 16), (14, 31), (12, 31), (11, 17),
    (14, 17), (7, 17), (10, 17), (19, 17), (22, 17), (15, 30), (19, 30), (7, 30), (14, 30), (26, 10),
    (23, 10), (9, 5), (11, 5), (17, 5), (22, 5), (25, 23), (30, 23), (0, 23), (6, 23), (13, 24),
    (12, 24), (10, 24), (7, 24), (18, 24), (15, 24), (1, 12), (4, 12), (24, 12), (28, 12), (28, 3),
    (29, 3), (21, 13), (19, 13), (18, 13), (16, 13), (5, 13), (3, 13), (1, 2), (6, 2), (17, 2),
    (20, 2), (8, 22), (10, 22), (16, 25), (22, 25), (0, 25), (4, 25), (25, 28), (26, 28), (27, 28),
    (28, 28), (17, 28), (18, 28), (21, 19), (15, 19), (29, 19), (24, 19), (29, 7), (30, 7), (5, 8),
    (2, 8), (13, 8), (9, 8), (6, 9), (5, 9), (4, 9), (3, 9), (14, 9), (13, 9), (22, 9),
    (20, 9), (30, 9), (27, 9), (12, 29), (9, 29), (3, 29), (1, 29), (30, 29), (25, 29), (21, 29),
    (17, 29), (20, 18), (21, 18), (27, 18), (29, 18), (6, 18), (5, 18), (8, 18), (7, 18), (10, 18),
    (9, 18), (12, 18), (11, 18), (14, 18), (13, 18) ]

def cosetTriples := (firstMasks.zip cosetIndices).map fun p =>
  (p.1,forwardCases[p.2.1]?.getD (0,[]),forwardCode[p.2.2]?.getD 0)

theorem coset_cover (g : ℕ) (hg : g ∈ firstMasks) :
    ∃ c ∈ forwardCases, g ^^^ c.1 ∈ reachableCode ∧ g ∉ reachableCode := by
  have e : cosetTriples.map Prod.fst = firstMasks := by decide +kernel
  have he : cosetTriples.all (fun t => forwardCases.contains t.2.1 &&
      forwardCode.contains t.2.2 && affine5.contains (t.2.2 ^^^ t.1 ^^^ t.2.1.1)) = true := by
    decide +kernel
  rw [← e] at hg
  obtain ⟨⟨a,c,u⟩,ha,rfl⟩ := List.mem_map.mp hg
  have ht := List.all_eq_true.mp he _ ha
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ht
  obtain ⟨⟨hc,hu⟩,hat⟩ := ht
  let g := a
  have hm : g ^^^ c.1 ∈ reachableCode := binary_mem.mpr ⟨u,List.mem_toFinset.mpr hu,_,
    List.mem_toFinset.mpr hat,
    by rw [Nat.xor_assoc u g,xor_cancel]⟩
  refine ⟨c,hc,hm,fun h => ?_⟩
  have h1 := xor_sub code_spec.1 h hm
  obtain ⟨a,ha,b,hb,hc'⟩ := binary_mem.mp h1
  have hl := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp coset_sieve c hc)
  have hw := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hl.2 a (List.mem_toFinset.mp ha)) b (List.mem_toFinset.mp hb))
  rw [← hc',xor_cancel,Nat.xor_self,show wt32 0 = 0 by decide] at hw
  split at hw <;> omega

private theorem first_nonlinear {k : ℕ} {V : Finset ℕ} (p : XorGates affinePool k V)
    (h : ¬ V ⊆ affinePool) : ∃ g ∈ firstMasks, g ∈ V := by
  induction p with
  | start => exact (h Subset.rfl).elim
  | @step k V x y p hx hy ih =>
    obtain ⟨hs,hv,_⟩ := gates_spec affine_spec.1 p
    by_cases h' : V ⊆ affinePool
    · obtain ⟨g,hg,he⟩ := first_gate (h' hx) (h' hy)
      rcases joined_mem.mp he with h0|⟨a,ha,e⟩
      · exact (h (joined_le affine_spec.1 h' h0)).elim
      refine ⟨g,hg,xor_sub (joined_closed hv _) (joined_sub _ _ (hs ha)) ?_⟩
      rw [e]; exact joined_new hv _
    obtain ⟨g,hg,hv⟩ := ih h'
    exact ⟨g,hg,joined_sub _ _ hv⟩

theorem cube_lower {k : ℕ} (p : tableCost affinePool k cubeMasks) : 7 ≤ k := by
  obtain ⟨V,hg,ho⟩ := p
  obtain ⟨hs,hv,hd⟩ := gates_spec affine_spec.1 hg
  have hc : reachableCode ⊆ V := by
    intro a ha
    obtain ⟨u,hu,b,hb,rfl⟩ := binary_mem.mp ha
    exact hv.2 _ (tables_le hv ho _ (List.mem_toFinset.mp hu)) _ (hs hb)
  have hm := card_le_card hc
  rw [code_spec.2] at hm
  obtain ⟨g,hg',hgv⟩ := first_nonlinear hg (by
    intro h; have := card_le_card h; rw [affine_spec.2.1] at this; omega)
  obtain ⟨c,he,hm',hn⟩ := coset_cover g hg'
  have hn' : c.1 ∉ reachableCode := by
    intro h
    rw [Nat.xor_comm] at hm'
    exact hn (xor_sub code_spec.1 h hm')
  have sub := joined_le hv hc (xor_sub hv hgv (hc hm'))
  have bound := card_le_card sub
  rw [joined_double code_spec.1 hn',code_spec.2] at bound
  by_contra! h
  have hk : 2^k ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [affine_spec.2.1] at hd
  have hh := six_closed he hg (eq_of_subset_of_card_le sub (by
    rw [joined_double code_spec.1 hn',code_spec.2]; omega)).symm.subset
  have hs' := (card_le_card hh).trans (sums_spec affine_spec.1 c.2).2.2.2
  have hl : c.2.length ≤ 5 := of_decide_eq_true
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp coset_sieve _ he)).1
  have ht : 2^c.2.length ≤ 2^5 := Nat.pow_le_pow_right (by decide) hl
  rw [affine_spec.2.1] at hs'
  omega

def productsOf (l : List (ℕ × ℕ)) := l.map fun t => t.1 &&& t.2

def admissibleInputs (l : List (ℕ × ℕ)) :=
  l.all (fun t => affine5.contains t.1 && affine5.contains t.2)

def availableAfter (l : List (ℕ × ℕ)) (x : ℕ) :=
  (tables (productsOf l)).any fun b => affine5.contains (b ^^^ x)

theorem parallel_gates (l : List (ℕ × ℕ)) (h : admissibleInputs l = true) :
    ∃ V, XorGates affinePool l.length V ∧ ∀ x, availableAfter l x = true → x ∈ V := by
  have aux (t : List (ℕ × ℕ)) (h : admissibleInputs t = true) :
      ∃ V, XorGates affinePool t.length V ∧ ∀ z ∈ productsOf t, z ∈ V := by
    induction t with
    | nil => exact ⟨_,.start,by simp [productsOf]⟩
    | cons p t ih =>
      rw [admissibleInputs,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
        List.contains_iff_mem,List.contains_iff_mem] at h
      obtain ⟨V,hv,hm⟩ := ih h.2
      obtain ⟨sub,hc,_⟩ := gates_spec affine_spec.1 hv
      refine ⟨_,.step hv (sub (List.mem_toFinset.mpr h.1.1)) (sub (List.mem_toFinset.mpr h.1.2)),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact joined_new hc _
      exact joined_sub _ _ (hm _ hh)
  obtain ⟨V,hv,hm⟩ := aux l h
  obtain ⟨sub,hc,_⟩ := gates_spec affine_spec.1 hv
  refine ⟨V,hv,fun x hx => ?_⟩
  obtain ⟨b,hb,he⟩ := List.any_eq_true.mp hx
  exact xor_sub hc (tables_le hc hm b hb) (sub (List.mem_toFinset.mpr (List.contains_iff_mem.mp he)))

def cubeProducts : List (ℕ × ℕ) :=
  [(1010580540,16776960), (1515870810,16776960), (267390960,4294901760),
   (1010580540,1431677610), (869020620,2779077210), (2573637990,3284352060),
   (3435973836,2774181210)]

theorem cube_exact : tableCost affinePool 7 cubeMasks ∧
    ∀ k, tableCost affinePool k cubeMasks → 7 ≤ k := by
  obtain ⟨V,p,h⟩ := parallel_gates cubeProducts (by decide +kernel)
  have e : cubeMasks.all (availableAfter cubeProducts) = true := by decide +kernel
  exact ⟨⟨V,p,fun x hx => h _ (List.all_eq_true.mp e x hx)⟩,fun _ h => cube_lower h⟩

def inverseProducts : List (ℕ × ℕ) :=
  [(2863311530,267390960), (2573637990,859032780), (3275539260,1431677610)]

theorem inverse_four : tableCost affinePool 4 [4196241618] := by
  obtain ⟨V,p,h⟩ := parallel_gates inverseProducts (by decide +kernel)
  have ha := h 3612233256 (by decide +kernel)
  have hb := h 3284352060 (by decide +kernel)
  have hc := h (4196241618 ^^^ (3612233256 &&& 3284352060)) (by decide +kernel)
  refine ⟨_,.step p ha hb,?_⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact joined_mem.mpr (.inr ⟨_,hc,by decide⟩)

end RhoFloor.Track90
