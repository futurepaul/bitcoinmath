module

public import RhoFloor.Frontier.Track90Cosets
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace RhoFloor.Track90
open Finset


def binarySum (S T : Finset ℕ) := (S ×ˢ T).image fun p => p.1 ^^^ p.2

variable {S T V : Finset ℕ} {x y g : ℕ} {k : ℕ}

theorem binary_mem : x ∈ binarySum S T ↔ ∃ a ∈ S, ∃ b ∈ T, a ^^^ b = x := by
  simp [binarySum]; grind

theorem binary_closed (hS : closedXor S) (hT : closedXor T) : closedXor (binarySum S T) := by
  refine ⟨binary_mem.mpr ⟨0,hS.1,0,hT.1,rfl⟩,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := binary_mem.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := binary_mem.mp hy
  exact binary_mem.mpr ⟨_,hS.2 _ ha _ hc,_,hT.2 _ hb _ hd,by ac_rfl⟩

theorem xor_cancel (x y : ℕ) : x ^^^ (x ^^^ y) = y := by rw [← Nat.xor_assoc]; simp

theorem binary_card (hS : closedXor S) (hT : closedXor T)
    (h : ∀ x ∈ S, x ∈ T → x = 0) : (binarySum S T).card = S.card*T.card := by
  rw [binarySum,← card_product]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  obtain ⟨hc,hd⟩ := mem_product.mp hc
  change a ^^^ b = c ^^^ d at e
  have he : a ^^^ c = b ^^^ d := by
    calc
      _ = (a ^^^ b) ^^^ (b ^^^ c) := by rw [Nat.xor_assoc,xor_cancel]
      _ = _ := by rw [e]; calc
        _ = b ^^^ d ^^^ (c ^^^ c) := by ac_rfl
        _ = _ := by simp
  have e0 := h _ (hS.2 _ ha _ hc) (he.symm ▸ hT.2 _ hb _ hd)
  have ac : a = c := by simpa [xor_cancel] using (congrArg (fun t => a ^^^ t) e0).symm
  subst c
  have bd : b = d := by simpa [xor_cancel] using congrArg (fun t => a ^^^ t) e
  rw [bd]

def affinePool := affine5.toFinset

theorem affine_spec : closedXor affinePool ∧ affinePool.card = 64 ∧ 4294967295 ∈ affinePool := by
  exact ⟨tables_closed _,by decide +kernel,by decide +kernel⟩

def reachableCode := binarySum forwardCode.toFinset affinePool

theorem code_spec : closedXor reachableCode ∧ reachableCode.card = 2048 := by
  have c : closedXor forwardCode.toFinset := tables_closed _
  refine ⟨binary_closed c affine_spec.1,?_⟩
  have hi : ∀ x ∈ forwardCode.toFinset, x ∈ affinePool → x = 0 := by decide +kernel
  rw [reachableCode,binary_card c affine_spec.1 hi,affine_spec.2.1,
    show forwardCode.toFinset.card = 32 by decide +kernel]

private theorem bits_partition (x y : ℕ) (n : ℕ) :
    let z := x &&& y
    weightBits n z + weightBits n (x ^^^ z) + weightBits n (y ^^^ z) +
      weightBits n (2^n-1 ^^^ (x ^^^ (y ^^^ z))) = n := by
  dsimp only
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have he : 2^(n+1)-1 = 2*(2^n-1)+1 := by
      have : 0 < 2^n := Nat.two_pow_pos _
      rw [pow_succ]; omega
    simp only [weightBits,Nat.xor_div_two,Nat.and_div_two,he,
      show (2*(2^n-1)+1)/2 = 2^n-1 by omega]
    have xy (a b : ℕ) : (a ^^^ b)%2 = a%2 ^^^ b%2 := by
      rw [← Nat.and_one_is_mod,Nat.and_xor_distrib_right,Nat.and_one_is_mod,Nat.and_one_is_mod]
    have zz : (x &&& y)%2 = x%2 &&& y%2 := by
      rw [← Nat.and_one_is_mod,← Nat.and_one_is_mod,← Nat.and_one_is_mod]
      calc
        _ = x &&& y &&& (1 &&& 1) := by rw [Nat.and_self]
        _ = _ := by ac_rfl
    simp only [xy,zz,show (2*(2^n-1)+1)%2 = 1 by omega]
    have h := ih (x/2) (y/2)
    rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> rw [hx,hy] <;> simp <;> omega

theorem xor_sub {a b : ℕ} (h : closedXor S) (ha : a ∈ S) (e : a ^^^ b ∈ S) : b ∈ S := by
  simpa [xor_cancel] using h.2 _ ha _ e

theorem test_gate (hv : closedXor V) (hs : closedXor S) (sv : S ⊆ V) (one : 4294967295 ∈ S)
    (weight : ∀ t ∈ V, t ∉ S → 9 ≤ weightBits 32 t)
    (hx : x ∈ S) (hy : y ∈ S) (hz : x &&& y ∈ V) : x &&& y ∈ S := by
  by_contra hn
  have aux (u : ℕ) (hu : u ∈ S) : 9 ≤ weightBits 32 (u ^^^ x &&& y) :=
    weight _ (hv.2 _ (sv hu) _ hz) (fun he => hn (xor_sub hs hu he))
  have a := aux x hx
  have b := aux y hy
  have c := aux _ (hs.2 _ one _ (hs.2 _ hx _ hy))
  rw [Nat.xor_assoc,Nat.xor_assoc] at c
  have d := weight _ hz hn
  have e := bits_partition x y 32
  change weightBits 32 _ + weightBits 32 _ + weightBits 32 _ +
    weightBits 32 (4294967295 ^^^ (x ^^^ (y ^^^ x &&& y))) = 32 at e
  omega

theorem sieve_bound {c : ℕ × List ℕ} (hc : c ∈ forwardCases)
    (hv : V ⊆ joined reachableCode c.1) :
    ∀ x ∈ V, x ∉ sums affinePool c.2 → 9 ≤ weightBits 32 x := by
  have hd := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp coset_sieve _ hc)
  have hs := sums_spec affine_spec.1 c.2
  intro x hx hn
  rcases joined_mem.mp (hv hx) with h|⟨y,hy,rfl⟩
  · obtain ⟨u,hu,a,ha,rfl⟩ := binary_mem.mp h
    have h' := List.all_eq_true.mp (List.all_eq_true.mp code_distance u (List.mem_toFinset.mp hu))
      a (List.mem_toFinset.mp ha)
    rcases of_decide_eq_true h' with h0|hw
    · exact (hn (h0.symm ▸ hs.2.1.1)).elim
    rwa [weight32_eq] at hw
  obtain ⟨u,hu,a,ha,rfl⟩ := binary_mem.mp hy
  have he : u ^^^ a ^^^ c.1 = u ^^^ c.1 ^^^ a := by ac_rfl
  rw [he] at hn ⊢
  have h' := List.all_eq_true.mp (List.all_eq_true.mp hd.2 u (List.mem_toFinset.mp hu))
    a (List.mem_toFinset.mp ha)
  have hh : ¬ (c.2.contains (u ^^^ c.1)) = true := fun e =>
    hn (hs.2.1.2 _ (hs.2.2.1 _ (List.contains_iff_mem.mp e)) _ (hs.1 ha))
  rw [ite_eq_right hh,weight32_eq] at h'
  exact of_decide_eq_true h'

theorem six_closed {c : ℕ × List ℕ} (hc : c ∈ forwardCases)
    (p : XorGates affinePool k V) (hv : V ⊆ joined reachableCode c.1) :
    V ⊆ sums affinePool c.2 := by
  have hs := sums_spec affine_spec.1 c.2
  induction p with
  | start => exact hs.1
  | @step k V x y p hx hy ih =>
    have sub := ih (Subset.trans (joined_sub ..) hv)
    have hv' := joined_closed code_spec.1 c.1
    have emb : sums affinePool c.2 ⊆ joined reachableCode c.1 := by
      have e : forwardCases.all (fun d => d.2.all (fun x => forwardCode.contains (x ^^^ d.1))) =
          true := by decide +kernel
      refine sums_le hv' (fun a ha => joined_sub _ _ (binary_mem.mpr
        ⟨0,(tables_closed cubeMasks).1,a,ha,Nat.zero_xor _⟩)) ?_
      intro a ha
      have h' := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp e c hc) a ha)
      apply joined_mem.mpr
      right
      refine ⟨a ^^^ c.1,binary_mem.mpr ⟨_,List.mem_toFinset.mpr h',0,affine_spec.1.1,
        Nat.xor_zero _⟩,by simp [Nat.xor_assoc]⟩
    apply joined_le hs.2.1 sub
    exact test_gate hv' hs.2.1 emb (hs.1 affine_spec.2.2) (sieve_bound hc Subset.rfl)
      (sub hx) (sub hy) (hv (joined_new (gates_spec affine_spec.1 p).2.1 _))

end RhoFloor.Track90
