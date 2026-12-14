module

public import RhoFloor.Frontier.Track67Circuit
public import RhoFloor.Frontier.Track67Prescription

/-!
# Two independent prefixes in the common wire span

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X : Type} [Fintype X] {S W : Space X} {t j n r k : ℕ}

theorem Program.compact (p : Program S t W) :
    ∃ q, Program S q W ∧ dim W = dim S + q := by
  induction p with
  | start => exact ⟨0,.start,rfl⟩
  | @gate i P x y _ hx hy ih =>
    obtain ⟨q,hq,hd⟩ := ih
    by_cases hn : x*y ∈ P
    · rw [show plus P (x*y) = P from le_antisymm (plus_le le_rfl hn) le_sup_left]
      exact ⟨q,hq,hd⟩
    exact ⟨q+1,.gate hq hx hy,by rw [dim_new hn,hd,Nat.add_assoc]⟩

/-- Extract the requested number of independent gates, or all of them if fewer. -/
theorem Program.flag (p : Program S t W) (j : ℕ) :
    ∃ P ≤ W, ∃ l ≤ j, Program S l P ∧ dim P = min (dim S + j) (dim W) := by
  induction p with
  | start => exact ⟨_,le_rfl,0,Nat.zero_le _,.start,by omega⟩
  | @gate i T a b _ ha hb ih =>
    obtain ⟨P,hp,l,hl,hg,he⟩ := ih
    have lo : dim T ≤ dim (plus T (a*b)) := finrank_mono (show T ≤ plus T (a*b) from le_sup_left)
    have hi := dim_plus T (a*b)
    by_cases h : dim S + j ≤ dim T
    · exact ⟨P,hp.trans le_sup_left,l,hl,hg,by omega⟩
    have heq : P = T := eq_of_le_of_finrank_le hp (show dim T ≤ dim P by omega)
    subst P
    by_cases h' : a*b ∈ T
    · have e : plus T (a*b) = T := le_antisymm (plus_le le_rfl h') le_sup_left
      rw [e]; exact ⟨_,le_rfl,_,hl,hg,he⟩
    obtain ⟨q,hq,hd⟩ := hg.compact
    exact ⟨_,le_rfl,q+1,by omega,.gate hq ha hb,by omega⟩

def Separated (F : Equiv.Perm (Cube n)) (j k : ℕ) :=
  ∀ f, Cheap (aff (coords (id : Cube n → Cube n))) j f →
    Cheap (aff (coords F)) k f → f ∈ (1 : Space (Cube n))

theorem Layout.Detects.separates {F : Equiv.Perm (Cube n)} (h : Layout.Detects F r k)
    (hr : r+1 < n) : Separated F (n-r-2) k := by
  intro f hx hy
  apply h f hy
  intro s hs
  obtain ⟨l,hl,P,hp,hf⟩ := hx
  exact low_moment (mon_mem _ hs.le) (hp.degree (aff_one _) hf)
    (by rw [Fintype.card_fin]; omega)

theorem common_bound {F : Equiv.Perm (Cube n)} (hn : 0 < n) (h : Separated F j k)
    {W : Space (Cube n)} {a b : ℕ}
    (px : Program (aff (coords id)) a W) (py : Program (aff (coords F)) b W) :
    n+1+(n+j+k) ≤ dim W := by
  obtain ⟨P,hP,l,hl,hp,ep⟩ := px.flag j
  obtain ⟨Q,hQ,m,hm,hq,eq⟩ := py.flag k
  have hi : P ⊓ Q ≤ (1 : Space (Cube n)) := fun f hf =>
    h f ⟨_,hl,_,hp,hf.1⟩ ⟨_,hm,_,hq,hf.2⟩
  have hd := finrank_mono hi
  have hs := finrank_mono (sup_le hP hQ)
  have he := finrank_sup_add_finrank_inf_eq P Q
  rw [aff_dim Function.surjective_id,Fintype.card_fin] at ep
  rw [aff_dim F.surjective,Fintype.card_fin] at eq
  have hw : dim (aff (coords (id : Cube n → Cube n))) ≤ dim W := finrank_mono px.le
  rw [aff_dim Function.surjective_id,Fintype.card_fin] at hw
  have hd' : dim (P ⊓ Q) ≤ 1 := hd.trans dim_one.le
  have hs' : dim (P ⊔ Q) ≤ dim W := hs
  have he' : dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := he
  omega

theorem CleanToffoliCircuit.ends {C : CleanToffoliCircuit n} {F : Cube n → Cube n}
    (hc : C.computes F) :
    (∃ j ≤ C.toffolis, Program (aff (coords id)) j C.W) ∧
    (∃ j ≤ C.toffolis, Program (aff (coords F)) j C.W) := by
  have he := C.trace.program
  have hr := C.trace.reverse.program
  rw [clean_span] at he
  rw [show C.result = _ from hc,clean_span] at hr
  exact ⟨he,hr⟩

theorem CleanToffoliCircuit.size (C : CleanToffoliCircuit n) : dim C.W ≤ n+1+C.toffolis := by
  have h := C.trace.bound
  rwa [clean_span,aff_dim Function.surjective_id,Fintype.card_fin] at h

theorem two_end {F : Equiv.Perm (Cube n)} (hn : 0 < n) (h : Separated F j k)
    (C : CleanToffoliCircuit n) (hc : C.computes F) :
    n+1+(n+j+k) ≤ dim C.W ∧ n+j+k ≤ C.toffolis := by
  obtain ⟨⟨_,_,px⟩,⟨_,_,py⟩⟩ := CleanToffoliCircuit.ends hc
  have hl := common_bound hn h px py
  exact ⟨hl,by have := C.size; omega⟩

theorem moment_bound {F : Equiv.Perm (Cube n)} (hr : r+k+1 < n)
    (h : Layout.Detects F r k) (C : CleanToffoliCircuit n) (hc : C.computes F) :
    n+1+(2*n+k-r-2) ≤ dim C.W ∧ 2*n+k-r-2 ≤ C.toffolis := by
  have he := two_end (by omega) (h.separates (by omega)) C hc
  omega

theorem symmetric_bound {F : Equiv.Perm (Cube n)} (hn : 5 ≤ n)
    (h : Separated F (n-5) (n-5)) (C : CleanToffoliCircuit n) (hc : C.computes F) :
    n+1+(3*n-10) ≤ dim C.W ∧ 3*n-10 ≤ C.toffolis := by
  have he := two_end (by omega) h C hc
  omega

end RhoFloor.Track67
