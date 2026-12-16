module
public import RhoFloor.Frontier.Track112Prices
public import RhoFloor.Frontier.Track112Scale
public import RhoFloor.Frontier.Track112Occupancy

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

open Real Module
variable {I C X : Type}

theorem sparse_obstruction [Fintype I] [Fintype C] [Fintype X]
    (addr : I → X → C) (post : I → X → Bool → Bool)
    (J : ℕ) (positive : 0 < J) (room : 32*J ≤ Fintype.card X)
    (cells : 0 < Fintype.card C) (menus : Fintype.card I ≤ 2^J)
    (tail : (8/exp 8)^J < 1/2) :
    ∃ frozen : Finset C, (#frozen:ℝ) ≤ 2*(32*J/Fintype.card X)*Fintype.card C ∧
      let tables := fun i => univ.image (fun c : C → Bool => fun x =>
        post i x (if addr i x ∈ frozen then false else c (addr i x)))
      #(univ.biUnion tables)*2^J ≤ 2^Fintype.card X := by
  let S := fun i => univ.image (addr i)
  let U := Fintype.card X
  let p : ℝ := 32*J/U
  have hu : 0 < U := by unfold U; omega
  have hp : 0 < p := by unfold p; positivity
  have small : p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast room)
  let Long := {i // U-2*J < #(S i)}
  have count : Fintype.card Long ≤ 2^J := (Fintype.card_subtype_le _).trans menus
  have large (i : Long) : 16*(J:ℝ) ≤ p*#(S i.val) := by
    have h : (U:ℝ) ≤ 2*#(S i.val) := by
      exact_mod_cast (by have := i.property; unfold U at *; omega : U ≤ 2*#(S i.val))
    unfold p
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x,price,hit⟩ := sparse_choice (fun i : Long => S i.val) J p hp small cells count large tail
  let F := univ.filter fun j => x j
  refine ⟨F,price,?_⟩
  intro tables
  have same : univ.biUnion tables = @Finset.biUnion I (X → Bool)
      (fun a b => Classical.propDecidable (a=b)) univ tables := by ext; simp
  rw [same]
  apply absent_fraction tables (Fintype.card X) _ menus (by omega)
  intro i
  apply (address_count (addr i) F (post i)).trans
  apply Nat.pow_le_pow_right (by decide)
  change #(S i \ F) ≤ U-2*J
  by_cases h : U-2*J < #(S i)
  · have hi : 2*J ≤ #(S i ∩ F) := by
      have e : S i ∩ F = (S i).filter fun j => x j := by ext; simp [F]
      rw [e]; exact hit ⟨i,h⟩
    have le : #(S i) ≤ U := card_image_le.trans card_univ.le
    have := card_sdiff_add_card_inter (S i) F
    omega
  exact card_le_card sdiff_subset |>.trans (le_of_not_gt h)

theorem real_mixed_price (D n s : ℕ) (big : 2 ≤ n)
    (cost : 2*n+D*n/Nat.log 2 n < s) :
    2*(n:ℝ)+D*n/logb 2 n < s := by
  let m := Nat.log 2 n
  have p : 0 < m := Nat.le_log_of_pow_le (by decide) (by simpa using big)
  have h : (m:ℝ) ≤ logb 2 n := by
    have le : (2:ℝ)^m ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have b := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) le
    rwa [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at b
  have e : (D:ℝ)*n < ((D*n/m:ℕ)+1 : ℝ)*m := by
    exact_mod_cast (Nat.lt_div_mul_add (a := D*n) p).trans_eq (by ring : _ = (D*n/m+1)*m)
  have le : 2*n+(D*n/m+1) ≤ s := by unfold m; omega
  apply lt_of_lt_of_le _ (show (2:ℝ)*n+((D*n/m:ℕ)+1 : ℝ) ≤ s by exact_mod_cast le)
  exact add_lt_add_right (lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (by positivity) h) ((div_lt_iff₀ (by positivity)).mpr e)) _

theorem degree_log (K η F : ℝ) (e : ℕ) (hk : 0 < K) (hη : 0 < η) (hf : 0 < F)
    (bound : K*η ≤ F*2^e) :
    logb 2 K + logb 2 η - logb 2 F ≤ e := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) bound
  rw [logb_mul hk.ne' hη.ne',logb_mul hf.ne' (by positivity),logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2)] at h
  linarith

theorem rank_degree [AddCommGroup X] (u : ℕ) (g : X → Cube u)
    (ports : ∀ i, Degree 1 (fun x => g x i)) (out : Cube u → Bit) :
    Degree u (fun x => out (g x)) := by
  let eq := fun (y : Cube u) i x => 1 + (g x i - y i)
  have deg (y i) : Degree 1 (eq y i) := by
    have e : eq y i = fun x => (1-y i)+g x i := by funext x; unfold eq; ring
    rw [e]
    exact degree_sum _ _ _ (degree_const _ _) (ports i)
  have expansion (s : Finset (Cube u)) :
      Degree u (fun x => ∑ y ∈ s, out y * ∏ i, eq y i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact degree_const _ _
    | @insert y s hy ih =>
      simp only [sum_insert hy]
      apply degree_sum _ _ _ _ ih
      apply degree_scale
      simpa using system_degree univ 1 (eq y) (fun i _ => deg y i)
  convert expansion univ using 1
  funext x
  symm
  rw [Fintype.sum_eq_single (g x)]
  · simp [eq]
  intro y ne
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have b : ∀ a b : Bit, b ≠ a → 1+(a-b) = 0 := by decide
  rw [prod_eq_zero (mem_univ i) (show eq y i x = 0 from b _ _ h),mul_zero]

theorem affine_solve {Y : Type} [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y] (R : X →ₗ[Bit] Y) (y : Y) :
    #{x | R x = y} =
      if y ∈ LinearMap.range R then 2^(finrank Bit X-finrank Bit (LinearMap.range R)) else 0 := by
  split
  · rename_i h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨e⟩ := nonempty_fiber R u
    have dim := R.finrank_range_add_finrank_ker
    rw [← Fintype.card_subtype,← Fintype.card_congr e,Module.card_eq_pow_finrank (K := Bit)]
    rw [show Fintype.card Bit = 2 by decide,show finrank Bit X-finrank Bit (LinearMap.range R) =
      finrank Bit (LinearMap.ker R) by omega]
  rename_i h
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ e => h ⟨x,e⟩)

theorem projection_cover {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] [Fintype I]
    (w H T d m : ℕ) (projMap : I → V →ₗ[Bit] Cube m) (allowed : I → Finset (Cube m))
    (independent : ∀ i, Function.Injective (projMap i).dualMap)
    (splice : ∀ i, #(allowed i)*2^d ≤ 2^m)
    (pairs : Fintype.card I ≤ H*T*2^(2*w)) (cover : ∀ v, ∃ i, projMap i v ∈ allowed i) :
    2^d ≤ H*T*2^(2*w) := by
  let events := fun i => univ.filter fun v => projMap i v ∈ allowed i
  refine adaptive_cover events ?_ H T w d pairs ?_
  · intro v _
    obtain ⟨i,h⟩ := cover v
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  intro i
  have h := uniform_projection (projMap i) (map_add _) (LinearMap.dualMap_injective_iff.mp
    (independent i)) (allowed i)
  have count : Fintype.card (Cube m) = 2^m := by simp [Cube,Bit]
  rw [count] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  have e : 2^m * #(events i) = #(allowed i)*Fintype.card V := by
    convert h using 3
    ext; simp [events]
  rw [← mul_assoc,e]
  nlinarith [Nat.mul_le_mul_right (Fintype.card V) (splice i)]

theorem universal_mixed_lower (D : ℝ) :
    ∃ table : Oracle → (n : ℕ) → Signal n, ∀ A, ∀ᶠ n in Filter.atTop,
    ∀ b : List Bool, ∀ s, Priced A (table A n) (inputs n ++ b.map fun v => fun _ => v) s →
      2*(n:ℝ)+D*n/logb 2 n < s := by
  obtain ⟨K,hK⟩ := exists_nat_gt D
  obtain ⟨table,hard⟩ := oracle_lower K
  refine ⟨table,fun A => ?_⟩
  filter_upwards [hard A,Filter.eventually_ge_atTop 2] with n bound big b s net
  apply lt_of_le_of_lt _ (real_mixed_price K n s big (bound b s net))
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n from big)
  have hlog : 0 < logb 2 n := Real.logb_pos (by norm_num) hn
  gcongr

theorem comparator_price [AddCommGroup X] (u t e : ℕ) (test : X → Bit)
    (g : X → Cube u) (aff : X → Bit) (out : Cube u → Bit)
    (raw : ∀ i, Degree 1 (fun x => g x i)) (linear : Degree 1 aff)
    (read : ∀ x, test x = aff x + out (g x))
    (net : Track106.Circuit t X test) (rank : u ≤ 2*t)
    (hard : ∀ j, Degree j test → e ≤ j) :
    e ≤ t+1 ∧ e ≤ max 1 u ∧ 755*(e-1) ≤ min (2000*u) (2287*t-766*u) := by
  have prod := hard _ (Track106.circuit_degree _ _ net)
  have raise {a b : ℕ} {f : X → Bit} (h : Degree a f) (le : a ≤ b) : Degree b f := by
    induction b,le using Nat.le_induction with
    | base => exact h
    | succ _ _ ih => exact Track106.raise_bit _ ih
  have lim : e ≤ max 1 u := by
    apply hard
    rw [funext read]
    exact degree_sum _ _ _ (raise linear (le_max_left ..))
      (raise (rank_degree _ g raw out) (le_max_right ..))
  exact ⟨prod,lim,by omega⟩

theorem full_occupancy {I X : Type} [Fintype I] [Fintype X]
    (d M s extra : ℕ) (large : 256 ≤ d/12) (size : 64*Fintype.card X = M)
    (scale : 8*M ≤ 65*s*d) (pos : 0 < M)
    (packets : 64*d*Fintype.card I ≤ M+64*d*extra)
    (reserve : 4096*d*extra ≤ M) (whereAt : X ↪ I × Fin (64*d)) (f : X → Bool) :
    ∃ b : Bool, ∃ G : I → List (Finset (Fin (64*d))),
      (∀ i g, g ∈ G i → 1 ≤ #g ∧ #g ≤ d/12) ∧
      (∑ i, (G i).length)+extra < s ∧
      ∀ x, (b ^^ decide (packetValue (G (whereAt x).1) (whereAt x).2 = 1)) = f x := by
  obtain ⟨b,G,mask,cost,eq⟩ := arbitrary_positions d (by omega) whereAt f
  have h := (sparse_slack M d s (Fintype.card I) extra scale pos packets reserve large).2
  rw [show Fintype.card X/2 = M/128 by omega] at cost
  exact ⟨b,G,mask,by omega,eq⟩

end RhoFloor.Track112
