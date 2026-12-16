module

public import RhoFloor.Frontier.Track98Leaves
public import RhoFloor.Frontier.Track98Budget
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Equiv Finset Module Submodule
open scoped Classical

variable {n s k d L : ℕ}

theorem all_swap (hn : 2 ≤ n) (P : Perm (Cube n))
    (inv : Function.Involutive P) (free : ∀ x, P x ≠ x) :
    Perm.sign P = 1 ∧ Function.Involutive P := by
  refine ⟨?_,inv⟩
  have sq : P^2 = 1 := by rw [sq]; exact Equiv.ext inv
  have z : IsEmpty (Function.fixedPoints P) := ⟨fun x => free x.val x.property⟩
  rw [Perm.sign_of_pow_two_eq_one sq,cube_card,Fintype.card_eq_zero]
  rw [Nat.sub_zero,show n = (n-2)+2 by omega,pow_succ,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),
    pow_mul]
  simp

theorem history (P : Perm (Cube n)) (hn : 0 < n) (h : Separated P s k) :
    n+s+k ≤ Tclean P ∧ ∀ C : CleanToffoliCircuit n, C.computes P →
    n+1+(n+s+k) ≤ dim C.W := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec P
  exact ⟨(two_end hn h C hc).2.trans ht.le, fun D hd => (two_end hn h D hd).1⟩

/-- A dimension proof of killing the last n-1 products. -/
theorem vector_cost (P : Perm (Cube n)) (hn : 0 < n) (h : Separated P s k) :
    s+n ≤ MC P := by
  obtain ⟨W,hW,ho⟩ := MC_spec P
  obtain ⟨U,hu,j,hj,hp,eu⟩ := hW.flag s
  have common : U ⊓ aff (coords P) ≤ (1 : Space (Cube n)) :=
    fun f hf => h f ⟨j,hj,U,hp,hf.1⟩ ⟨0,by omega,_,.start,hf.2⟩
  have hi : dim (U ⊓ aff (coords P)) ≤ 1 := (finrank_mono common).trans dim_one.le
  have hs : dim (U ⊔ aff (coords P)) ≤ dim W := finrank_mono (sup_le hu ho)
  have hd : dim (U ⊔ aff (coords P)) + dim (U ⊓ aff (coords P)) =
      dim U + dim (aff (coords P)) := finrank_sup_add_finrank_inf_eq _ _
  rw [aff_dim P.surjective,Fintype.card_fin] at hd
  have hw := hW.cost
  rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin] at hw eu
  omega

def LocalHard (P : Perm (Cube n)) (s d : ℕ) : Prop :=
  ∀ f ∈ aff (coords P), f ∉ (1 : Space (Cube n)) →
    ∀ x (K : Submodule B (Cube n)), d ≤ finrank B K →
    ∀ g, Cheap (inputs n) s g → ∃ v ∈ K, f (x+v) ≠ g (x+v)

def Bad (P : Perm (Cube n)) (s d : ℕ) :=
  ¬ Separated P s (n-1-d) ∨ ¬ LocalHard P s d

theorem opposite_flats (P : Perm (Cube n)) (inv : Function.Involutive P)
    (room : d < n) (bad : ¬ Separated P s (n-1-d)) :
    ∃ g, Cheap (inputs n) s g ∧ ∀ c : B, ∃ (x : Cube n) (K : Submodule B (Cube n)),
      d ≤ finrank B K ∧ ∀ v ∈ K, g (P (x+v)) = c := by
  unfold Separated at bad
  push Not at bad
  obtain ⟨g,hg,⟨j,hj,W,p,h⟩,nc⟩ := bad
  have q := p.pull P
  rw [pull_aff,show ⇑P ∘ ⇑P = id from funext inv] at q
  have cheap : Cheap (inputs n) (n-1-d) (g ∘ P) := ⟨j,hj,_,q,_,h,rfl⟩
  refine ⟨g,hg,fun c => ?_⟩
  have ex : ∃ x, g (P x) = c := by
    by_contra! no
    apply nc
    apply Submodule.mem_one.mpr
    refine ⟨c+1,funext fun x => ?_⟩
    obtain ⟨y,rfl⟩ := P.surjective x
    exact (show ∀ a b : B, a ≠ b → b+1 = a by decide) _ _ (no y)
  obtain ⟨x,hx⟩ := ex
  obtain ⟨K,hK,t⟩ := (cheap_flat x cheap).2
  exact ⟨x,K,by omega,fun v hv => (t v hv).trans hx⟩

theorem local_mask (P : Perm (Cube n)) (hard : LocalHard P s d)
    (c : Fin n → B) (nz : c ≠ 0) (x : Cube n) (K : Submodule B (Cube n))
    (dimK : d ≤ finrank B K) (g : Word (Cube n)) (cg : Cheap (inputs n) s g) :
    ∃ v ∈ K, ∑ i, c i * P (x+v) i ≠ g (x+v) := by
  let f := ∑ i, c i • coords P i
  have hf : f ∈ aff (coords P) := sum_mem fun i _ => smul_mem _ _ (aff_mem _ _)
  have nc : f ∉ (1 : Space (Cube n)) := by
    intro h
    obtain ⟨b,hb⟩ := Submodule.mem_one.mp h
    obtain ⟨y,hy⟩ := P.surjective 0
    have z : b = 0 := by simpa [f,sum_apply,coords,hy] using congrFun hb y
    apply nz
    ext i
    obtain ⟨w,hw⟩ := P.surjective (Pi.single i 1)
    simpa [f,sum_apply,coords,hw,z,Pi.single_apply,eq_comm] using congrFun hb w
  simpa [f,sum_apply,coords] using hard f hf nc x K dimK g cg

/-- Raw replay has three families of lengths. Branch and syntax bits are in the headers. -/
def Priced (n a L b : ℕ) :=
  (∃ cap header record raw,
    16*a ≤ cap*n ∧ 4*record+4 ≤ n ∧ header ≤ 2*a ∧ raw+cap*(n/2) = L ∧
    b = header+cap*record+raw) ∨
  (∃ cap lost err extra raw marks,
    4*cap ≤ a ∧ lost ≤ cap ∧ err ≤ a/4 ∧ extra ≤ 6*a ∧
    (marks = 8*a ∨ marks = 16*a) ∧ raw+(marks-lost-err) = L ∧ b = raw+extra)

theorem price_bound {a b : ℕ} (ha : 0 < a) (h : Priced n a L b) : b+a ≤ L := by
  rcases h with ⟨cap,u,r,t,c,v,hdr,e,rfl⟩|⟨cap,l,j,u,t,m,c,v,e,hdr,h,eq,rfl⟩
  · have := heavy_saving c v hdr e
    omega
  rcases h with rfl|rfl <;> omega

abbrev Bits (L : ℕ) := Fin (2^L)

def decoder (read : ℕ → Bits L) (w : Bits (L-1)) := read w.val

def Replay (family : Bits L → Perm (Cube n)) (read : ℕ → Bits L) (a s d : ℕ) :=
  ∀ z, Bad (family z) s d → ∃ b t, Priced n a L b ∧ t < 2^b ∧ read t = z

theorem compression {a : ℕ} (ha : 0 < a) (family : Bits L → Perm (Cube n))
    (read : ℕ → Bits L) (recover : Replay family read a s d) (z : Bits L)
    (bad : Bad (family z) s d) :
    ∃ w : Bits (L-1), w.val < 2^(L-a) ∧ decoder read w = z := by
  obtain ⟨b,t,h,ht,e⟩ := recover z bad
  have := price_bound ha h
  exact ⟨⟨t,ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩,
    ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),e⟩

theorem stretch_hole (hL : 0 < L) (C : Bits (L-1) → Bits L) :
    ∃ z, z ∉ Set.range C := by
  by_contra! h
  have le := Fintype.card_le_of_surjective C (show Function.Surjective C from h)
  simp only [Bits,Fintype.card_fin] at le
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show L-1 < L by omega)).not_ge le

theorem exact_coverage {a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (family : Bits L → Perm (Cube n)) (read : ℕ → Bits L) (recover : Replay family read a s d)
    (z : Bits L) (missing : z ∉ Set.range (decoder read)) :
    s+2*n-1-d ≤ Tclean (family z) ∧ s+n ≤ MC (family z) ∧ LocalHard (family z) s d := by
  have h : ¬ Bad (family z) s d := by
    intro bad
    obtain ⟨w,_,e⟩ := compression ha family read recover z bad
    exact missing ⟨w,e⟩
  have sep := not_not.mp (not_or.mp h).1
  have := (history _ hn sep).1
  exact ⟨by omega,vector_cost _ hn sep,not_not.mp (not_or.mp h).2⟩

end RhoFloor.Track98
