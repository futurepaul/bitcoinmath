module
public import RhoFloor.Frontier.Track118Suffix

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

def allowance (D n L : ℕ) := D*n/L + 4*(n/L)

theorem select_past_three {n : ℕ} {V : Type} [LinearOrder V] (read : Fin n → V)
    (ports : V → Finset V) (f : V → ℕ) (o : V) (G : Finset V) (L s D : ℕ)
    (lo : 2 ≤ L) (logn : n ≤ 2^L)
    (room : 4*L*(4*((L+1)*L)+2) + 12*L + 5 ≤ n/L)
    (cheap : s ≤ 3*n+D*n/L) (live : ∀ v ∈ G, 2 ≤ f v) (out : o ∉ G)
    (count : (∑ v ∈ G, (f v-1)) + #(univ.image read) ≤ s+2)
    (roots : univ.image read ⊆ insert o G) (pins : ∀ i, #(ports i) ≤ f i)
    (closed : ∀ i ∈ G, (ports i).Nonempty ∧ ports i ⊆ insert o G)
    (time : ∀ i j, j ∈ ports i → i < j) :
    Window read ports f o (20*allowance D n L) (3*L) := by
  let a := allowance D n L
  have ha : a = D*n/L+4*(n/L) := rfl
  have fit : n/L ≤ n := Nat.div_le_self ..
  have dn : 4*(n/L) ≤ a := Nat.le_add_left ..
  by_cases few : #(univ.image read)+3*L ≤ n
  · exact repeated_reads read ports f o _ _ (by change 2*(3*L) ≤ 20*a; omega) (by simpa)
  let B := (univ.image read).erase o
  have bo : o ∉ B := by simp [B]
  have sub : B ⊆ G := fun v hv =>
    (mem_insert.mp (roots (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  have many : #(univ.image read) ≤ #B+1 := by
    by_cases h : o ∈ univ.image read
    · unfold B; rw [card_erase_of_mem h]; omega
    simp [B,h]
  obtain ⟨R,rt,rc,rfee,order,reason⟩ := paid_suffix G B f a (by omega)
  have ro : o ∉ R := fun h => out (mem_sdiff.mp (rt h)).1
  let X := insert o (B ∪ R)
  have shut : ends ports R ⊆ X := by
    intro v hv
    obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp ((closed i (mem_sdiff.mp (rt hi)).1).2 hiv) with eq|vg
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases b : v ∈ B
    · exact mem_union_left _ b
    exact mem_union_right _ (order i hi v (mem_sdiff.mpr ⟨vg,b⟩) (time i v hiv))
  rcases reason with costly|⟨allR,low⟩
  · let S := B.filter fun v => f v = 2
    have sb : S ⊆ B := filter_subset ..
    have sz : #S ≤ n := (card_le_card (sb.trans (erase_subset ..))).trans
      (card_image_le.trans (by simp))
    have deg (i) (h : i ∈ S) : f i = 2 := (mem_filter.mp h).2
    let p := fun i => if i ∈ S then hide X ports i else {none}
    have eq (u : Finset V) (h : u ⊆ S) : ends p u = ends (hide X ports) u :=
      biUnion_congr rfl fun i hi => ite_eq_left (h hi)
    have two (i) : #(p i) ≤ 2 := by
      unfold p
      split
      · rename_i hi; exact card_image_le.trans ((pins _).trans (deg i hi).le)
      simp
    have ne (i) : (p i).Nonempty := by
      unfold p
      split
      · rename_i hi; exact (closed i (sub (sb hi))).1.image _
      simp
    have dom : ends ports S \ X ⊆ (G \ B) \ R := by
      intro v hv
      obtain ⟨m,k⟩ := mem_sdiff.mp hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp m
      have g := (closed i (sub (sb hi))).2 hv
      simp only [X,mem_insert,mem_union,mem_sdiff] at g k ⊢
      tauto
    have bound : #(ends p S) ≤ #((G \ B) \ R)+1 := by
      rw [eq S Subset.rfl]
      exact (lifting ports X S).2.trans (Nat.add_le_add_right (card_le_card dom) _)
    have bill := branch_bill G B f sub live
    change (∑ i ∈ G, (f i-1)) + #S = _ at bill
    have := card_sdiff_add_card_eq_card rt
    obtain ⟨U,us,c,gain⟩ := small_excess p S two ne n L lo logn sz (by omega)
    rw [eq U us] at gain
    have fee : (∑ i ∈ U, f i) = 2*#U := by
      rw [sum_congr rfl (fun i hi => deg i (us hi))]; simp [mul_comm]
    exact exposed_heads read ports f o B U R a L (by omega) (erase_subset ..) (us.trans sb)
      bo ro pins shut (by omega) (by omega) rfee
      ((Nat.add_le_add_right (outside_count X U ports) _).trans gain)
  obtain ⟨U,ub,c⟩ := exists_subset_card_eq (show 4*L ≤ #B by omega)
  have fee := sum_le_sum_of_subset (f := residue B f) (ub.trans sub)
  have b := sum_le_sum (s := U) (f := f) (g := fun i => 3 + residue B f i)
    (fun i _ => by unfold residue; split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  have noZ : ends ports U \ X = ∅ := by
    apply sdiff_eq_empty_iff_subset.mpr
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    have g := (closed i (sub (ub hi))).2 hv
    simp only [X,allR,mem_insert,mem_sdiff,mem_union] at g ⊢
    tauto
  exact exposed_heads read ports f o B U R a L (by omega) (erase_subset ..) ub bo ro pins
    shut (by omega) (by omega) rfee (by change #(ends ports U \ X)+_ ≤ _; simp [noZ,c])

def budget (D : ℕ) := 400+1000*(D+4)

theorem menu_bits (D n L : ℕ) (pos : 1 ≤ n) (lo : 1 ≤ L) (width : n ≤ 2^L) :
    Fintype.card (Menu n (20*allowance D n L)) ≤ 2^(budget D*n) := by
  let K := 20*allowance D n L
  let m := 32*n+1
  have e : m ≤ 2^(L+6) := by unfold m; rw [pow_add]; omega
  have ptr : m*m+1 ≤ 2^(2*L+13) := by
    have h := Nat.mul_le_mul e e
    rw [← pow_add,show L+6+(L+6) = 2*L+12 by omega] at h
    rw [show 2*L+13 = (2*L+12)+1 by omega,pow_succ]
    have : 0 < 2^(2*L+12) := by positivity
    omega
  have ptr' : n*m+1 ≤ 2^(2*L+13) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by unfold m; omega : n ≤ m)) _) ptr
  have cost : K*L ≤ 20*((D+4)*n) := by
    unfold K allowance
    nlinarith [Nat.div_mul_le_self (D*n) L,Nat.div_mul_le_self n L]
  have km : K ≤ K*L := Nat.le_mul_of_pos_right _ lo
  have limit : 5*m+(m+(m+(n+(m+(m+((2*L+13)*K+(2*L+13)*(2*K))))))) ≤ budget D*n := by
    unfold m budget; nlinarith
  simp only [Menu,Shape,Slot,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_finset]
  change (2^5)^m*(2^m*(2^m*(2^n*(2^m*(2^m*((n*m+1)^K*(m*m+1)^(2*K))))))) ≤ _
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) limit)
  simp only [pow_add (2:ℕ),pow_mul]
  gcongr
  · simpa [pow_add,pow_mul] using ptr'
  · simpa [pow_add,pow_mul] using ptr

theorem eventual_room (n : ℕ) (hn : 2^128 ≤ n) :
    let L := Nat.clog 2 n
    2 ≤ L ∧ 4*L*(4*((L+1)*L)+2)+12*L+5 ≤ n/L := by
  intro L
  let m := Nat.log 2 n
  have lo : 128 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have up : L ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  have big : 2 ≤ L := (show 2 ≤ m by omega).trans (Nat.log_le_clog _ _)
  have lim (i : ℕ) (hi : 128 ≤ i) : 128*(i+2)^4 ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right (i^3) h,Nat.mul_le_mul_right (i^2) h,
        Nat.mul_le_mul_right i h]
  refine ⟨big,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  apply le_trans _ ((lim m lo).trans (Nat.pow_log_le_self 2 (by omega)))
  have step : 128*(L+1)^4 ≤ 128*(m+2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ up) _)
  exact le_trans (by linarith [Nat.zero_le (L^4),Nat.zero_le (L^3),Nat.zero_le (L^2)]) step

def diagonal (D : ℕ) (A : Oracle) (n : ℕ) : Signal n :=
  let L := Nat.clog 2 n
  splitAll before (cell (K := 20*allowance D n L) A) (2^(3*L))

theorem past_three (D : ℕ) :
    ∃ print : Oracle → (n : ℕ) → Signal n, ∀ᶠ n in Filter.atTop,
      ∀ (A : Oracle) (s : ℕ), Pruned A (print A n) s → 3*n+D*n/Nat.clog 2 n < s := by
  refine ⟨diagonal D,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2^128),Filter.eventually_ge_atTop (budget D+2)]
    with n large big A s circuit
  by_contra! cheap
  obtain ⟨t,c,raw,wire,o,run,⟨g⟩,eq,out⟩ := circuit
  let L := Nat.clog 2 n
  have logn : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  obtain ⟨lo,room⟩ := eventual_room n large
  have win := select_past_three (owner t ∘ raw) (fun v => (wire v).image (owner t))
    (fun i => #(wire i)) o g.branches L s D lo logn room cheap g.branch g.output
    (by have := pruned_identity g; have := g.support; omega) g.locations
    (fun _ => card_image_le) (fun i hi =>
      ⟨(card_pos.mp (lt_of_lt_of_le (by decide) (g.branch i hi))).image _,g.closed i hi⟩)
    (by intro i j hj; obtain ⟨v,hv,rfl⟩ := mem_image.mp hj; exact g.ordered i v hv)
  obtain ⟨d,b,many,same⟩ := menu_recovery A t c raw wire g.ordered run eq o _ win
  have enough : Fintype.card (Menu n (20*allowance D n L))*2 < 2^(2^(3*L)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right 2 (menu_bits D n L (by omega) (by omega) logn))
    rw [← pow_succ]
    apply Nat.pow_lt_pow_right (by decide)
    rw [mul_comm 3,pow_mul]
    have h : budget D*n+1 < n^3 := by
      nlinarith [Nat.mul_le_mul_right n big,Nat.mul_le_mul_right (n^2) (show 1 ≤ n by omega)]
    exact h.trans_le (Nat.pow_le_pow_left logn 3)
  apply avoids before (cell A) _ enough d b many
  exact fun x hx => (out x).symm.trans (same x hx)

end RhoFloor.Track118
