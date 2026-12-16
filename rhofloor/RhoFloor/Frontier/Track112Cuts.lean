module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {V J : Type}

inductive Cone (edge : V → V → Prop) (live : J → V → Prop) (root : V) (j : J) : V → Prop where
  | start : live j root → Cone edge live root j root
  | step {v u} : Cone edge live root j v → edge v u → live j u → Cone edge live root j u

def Allowed (edge : V → V → Prop) (live : J → V → Prop) (root : V) (keep : J → V → Prop) :=
  (∀ j, live j root → keep j root) ∧
    ∀ j v u, keep j v → edge v u → live j u → keep j u

def Spans (keep : ℕ → V → Prop) (c : ℕ) (v : V) :=
  (∃ i < c, keep i v) ∧ ∃ j ≥ c, keep j v

theorem cone_minimum (e : V → V → Prop) (l : J → V → Prop) (o : V) :
    Allowed e l o (Cone e l o) ∧
    ∀ K, Allowed e l o K → ∀ j v, Cone e l o j v → K j v := by
  refine ⟨⟨fun _ => .start,fun _ _ _ => Cone.step⟩,?_⟩
  intro K ok j v h
  induction h with
  | start h => exact ok.1 j h
  | step _ edge live ih => exact ok.2 j _ _ ih edge live

theorem simultaneous_minimum [Fintype V] (e : V → V → Prop) (l : ℕ → V → Prop) (o : V)
    (nonlinear : V → Prop) (K : ℕ → V → Prop) (ok : Allowed e l o K) :
    ∀ c, #{v | nonlinear v ∧ Spans (Cone e l o) c v} ≤ #{v | nonlinear v ∧ Spans K c v} := by
  intro c
  apply card_le_card
  intro v hv
  obtain ⟨_,n,⟨i,hi,a⟩,j,hj,b⟩ := mem_filter.mp hv
  have h := (cone_minimum e l o).2 K ok
  exact mem_filter.mpr ⟨mem_univ _,n,⟨i,hi,h _ _ a⟩,j,hj,h _ _ b⟩

def relay (v : Bool) (p : Bool × Bool × Bool) :=
  if v then ((p.1 && p.2.1) ^^ p.2.2) else p.1 && p.2.1

theorem xor_relay (c : ℕ) (pos : 0 < c) :
    Spans (Cone (fun v u => v = true ∧ u = false)
      (fun _ v => ∃ x y, relay v x ≠ relay v y) true) c false ∧
      (∀ x : Bool, (x ^^ false) = x ∧ (x ^^ x) = false) := by
  have h (i : ℕ) : Cone (fun v u => v = true ∧ u = false)
      (fun _ v => ∃ x y, relay v x ≠ relay v y) true i false :=
    .step (.start ⟨(false,false,false),(false,false,true),by decide⟩) ⟨rfl,rfl⟩
      ⟨(false,false,false),(true,true,false),by decide⟩
  exact ⟨⟨⟨0,pos,h 0⟩,c,le_rfl,h c⟩,by decide⟩

theorem masked_copies [Fintype J] (block : J) (f : J → Bit) :
    (∑ j, (if j = block then (1:Bit) else 0)*f j) = f block ∧
    ∀ j ≠ block, (if j = block then (1:Bit) else 0)*f j = 0 := by
  simp
  intros; simp_all

theorem local_crossing (K : ℕ → V → Prop) (shared : Finset V)
    (one : ∀ v ∉ shared, ∀ i j, K i v → K j v → i = j) (c : ℕ) (G : Finset V) :
    #{v ∈ G | Spans K c v} ≤ #shared := by
  apply card_le_card
  intro v hv
  obtain ⟨_,⟨i,hi,a⟩,j,hj,b⟩ := mem_filter.mp hv
  by_contra h
  have := one v h _ _ a b
  omega

theorem relay_cost (S t w P d : ℕ) (nw : w ≤ t) (total : t ≤ S) (pos : 1 ≤ P) :
    S-(t-w)+(P+P+(P-1))*(t-w)+2*P+d = S+(3*P-2)*(t-w)+2*P+d := by
  rw [show P+P+(P-1) = (3*P-2)+1 by omega,add_mul,one_mul]
  omega

theorem lifetime_charge (G : Finset V) (K : ℕ → V → Prop) (P w : ℕ)
    (cuts : ∀ j, 0 < j → j < P → #{v ∈ G | Spans K j v} ≤ w) :
    ∑ j ∈ range P, #{v ∈ G | K j v} ≤ #G + w*(P-1) := by
  have bound (v : V) :
      #{j ∈ range P | K j v} ≤ 1 + #{j ∈ Ico 1 P | Spans K j v} := by
    let S := (range P).filter fun j => K j v
    by_cases h : S.Nonempty
    · let i := S.min' h
      have sub : S.erase i ⊆ (Ico 1 P).filter fun j => Spans K j v := by
        intro j hj
        obtain ⟨ne,m⟩ := mem_erase.mp hj
        have lt : i < j := lt_of_le_of_ne (S.min'_le j m) ne.symm
        obtain ⟨p,k⟩ := mem_filter.mp m
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp p⟩,
          ⟨i,lt,(mem_filter.mp (S.min'_mem h)).2⟩,j,le_rfl,k⟩
      have le := card_le_card sub
      rw [card_erase_of_mem (S.min'_mem h)] at le
      change #S ≤ _
      omega
    change #S ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]
  have h := sum_le_sum (s := G) (fun v _ => bound v)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  simp only [card_filter] at h ⊢
  rw [sum_comm]
  apply h.trans
  gcongr
  rw [sum_comm]
  have le := sum_le_sum (s := Ico 1 P) fun i hi =>
    cuts i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm] at le
  simpa only [card_filter] using le

def lookupCost (A B v L J k : ℕ) := 2*(A+B)+v+J*L*2^L+k*A*(J+1)

def products (A B k : ℕ) := 2*(A+B)+k*A

theorem packet_lookup {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (table : A → B → Bit) (packet : B → J) (x : A) (y : B) :
    (∑ i, (if i = x then (1:Bit) else 0) *
      ∑ j, ∑ z ∈ univ.filter (fun z => packet z = j),
        table i z * if z = y then 1 else 0) = table x y := by
  simp

theorem selector_alignment (first : V → J) (v : V) (j : J) (h : first v ≠ j) (suffix : Bit) :
    (if first v = j then (1:Bit) else 0)*suffix = 0 := by simp [h]

theorem lookup_bills (A B v L J k : ℕ) (p : 0 < J) :
    2*(A+B)+v+J*L*2^L+k*(A*(J-1)+A+(A-1)) ≤ lookupCost A B v L J k ∧
    2*A+2*B+k*A = products A B k := by
  unfold lookupCost products
  have h : A*(J-1)+A+(A-1) ≤ A*(J+1) := by
    have he := Nat.mul_le_mul_left A p
    rw [Nat.mul_sub,mul_one,mul_add,mul_one]; omega
  exact ⟨by rw [mul_assoc k]; gcongr,by ring⟩

def coreLength (s a overhead : ℕ) := (s+1)*a+6*s+overhead

theorem dfs_counts (t d overhead : ℕ)
    (flags : List Bool) (pins : flags.length = 2*t)
    (discovered : 1+flags.count true = t) :
    flags.count false = t+1 ∧
    flags.count false * Nat.clog 2 (t+d+2) + flags.length + 4*t + overhead =
      coreLength t (Nat.clog 2 (t+d+2)) overhead := by
  have tally (l : List Bool) : l.count false + l.count true = l.length := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp <;> omega
  have e : flags.count false = t+1 := by have := tally flags; omega
  exact ⟨e,by rw [e,pins]; unfold coreLength; ring⟩

theorem dfs_gap (t a overhead M : ℕ) (h : coreLength t a overhead < M)
    (decode : Row (coreLength t a overhead) → Row M) :
    ∃ y, ∀ code, decode code ≠ y := by
  by_contra! onto
  have := Fintype.card_le_of_surjective decode onto
  simp only [Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at this
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge this

theorem label_distance (δ e : ℝ) (hd : 0 < δ) (he : 0 < e)
    (mix : e ≤ (e/δ)^2 + e/2) : δ^2/2 ≤ e := by
  rw [div_pow,← sub_le_iff_le_add,le_div_iff₀ (by positivity)] at mix
  apply le_of_mul_le_mul_left _ he
  nlinarith

theorem uniform_projection {V Y : Type} [AddCommGroup V] [AddCommGroup Y] [Fintype V] [Fintype Y]
    (π : V → Y) (lin : ∀ x y, π (x+y) = π x + π y) (full : Function.Surjective π)
    (S : Finset Y) :
    Fintype.card Y * #{v | π v ∈ S} = #S * Fintype.card V := by
  have e : #{v | π v ∈ S} = ∑ y ∈ S, #{v | π v = y} := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [e,mul_sum]
  simp [Track104.uniform_fiber π lin full]

theorem narrow_piece (sizes : J → ℕ) [Fintype J] [Nonempty J] (b : ℕ)
    (splice : ∏ j, sizes j ≤ b^Fintype.card J) : ∃ j, sizes j ≤ b := by
  by_contra! all
  have h : (∏ _ : J, (b+1)) ≤ ∏ j, sizes j := Finset.prod_le_prod fun j _ => all j
  rw [prod_const,card_univ] at h
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self b) Fintype.card_ne_zero).not_ge (h.trans splice)

theorem adaptive_cover [Fintype V] [Nonempty V] [Fintype J]
    (events : J → Finset V) (full : univ ⊆ univ.biUnion events)
    (H T W d : ℕ) (states : Fintype.card J ≤ H*T*2^(2*W))
    (small : ∀ j, #(events j)*2^d ≤ Fintype.card V) :
    2^d ≤ H*T*2^(2*W) := by
  have le : Fintype.card V ≤ ∑ j, #(events j) :=
    (card_univ.symm.le.trans (card_le_card full)).trans card_biUnion_le
  have h := Nat.mul_le_mul_right (2^d) le
  rw [sum_mul] at h
  have b := h.trans (sum_le_sum (fun j _ => small j))
  rw [sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card J)] at b
  exact (Nat.le_of_mul_le_mul_left b Fintype.card_pos).trans states

end RhoFloor.Track112
