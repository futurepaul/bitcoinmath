module
public import RhoFloor.Frontier.Track115Bypass

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

open Filter
variable {V : Type} [AddCommGroup V] [Module Bit V]

/-- Each shared tree is consumed once. The continuation may read its affine
value any number of times. Past products remain available to the readout. -/
inductive Blocks (f : V → Bit) :
    Slice V → Set (V → Bit) → ℕ → ℕ → ℕ → ℕ → Prop → Prop where
  | last {S : Slice V} {A B : Set (V → Bit)} {g : V → Bit} {n e c : ℕ} {P : Prop}
      (rest : CutTree S g n e c P B) (out : Read (A ∪ B) f) :
      Blocks f S A n 0 0 0 True
  | clearRoot {S : Slice V} {A B : Set (V → Bit)} {g : V → Bit} {n e s F J H : ℕ} {P Q : Prop}
      (root : CutTree S g n e 1 P B)
      (next : ∀ T : Slice V, pts T ⊆ pts S → small T 1 g → Blocks f T (A ∪ B) s F J H Q) :
      Blocks f S A (n+s) (F+1) (e+J) (n+H) (P ∧ Q)

variable [FiniteDimensional Bit V]
variable {f : V → Bit} {S : Slice V} {A : Set (V → Bit)} {s F J H : ℕ} {P : Prop}

theorem shared_restriction (h : Blocks f S A s F J H P) (K : ℕ)
    (past : ∀ g ∈ A, small S (K+1) g) :
    F ≤ J ∧ J ≤ H ∧ (P → J = F) ∧
      ∃ U : Slice V, ∃ t, pts U ⊆ pts S ∧ small U (K+1) f ∧
        2*dim S ≤ 2*dim U+s+J+t ∧ oddSize K*t ≤ s := by
  induction h with
  | last tree out =>
    obtain ⟨U,i,j,t,p,_,d,wires⟩ := restriction tree K (T := _) Set.Subset.rfl
    unfold ledger at d
    refine ⟨le_rfl,le_rfl,fun _ => rfl,U,t,p,read_small out (by omega) ?_,by omega,by omega⟩
    exact fun g hg => hg.elim (fun e => restrict_small (past g e) p) (wires g)
  | clearRoot tree _ ih =>
    obtain ⟨U,i,j,t,p,R,d,wires⟩ := restriction tree K (T := _) Set.Subset.rfl
    obtain ⟨W,q,aff,cost⟩ := R.2.2 U Set.Subset.rfl
    have sub := q.trans p
    obtain ⟨l,u,width,Y,z,b,smallY,r,m⟩ := ih W sub aff (fun g h =>
      h.elim (fun e => restrict_small (past g e) sub) (fun e => restrict_small (wires g e) q))
    obtain ⟨a,b',w⟩ := tree_size tree
    unfold ledger at d
    exact ⟨by omega,by omega,fun h => by rw [w h.1,width h.2,add_comm],
      Y,t+z,b.trans sub,smallY,by omega,by rw [mul_add]; omega⟩

def Compiled (f : V → Bit) (s F J H : ℕ) (P : Prop) :=
  Blocks f (0,⊤) ∅ s F J H P

theorem finite_structural (h : Compiled f s F J H P) {k : ℕ} (hard : Disperses f k) (K : ℕ) :
    F ≤ J ∧ J ≤ H ∧ (P → J = F) ∧
    2*finrank Bit V ≤ s+J+s/oddSize K+2*flatCost k (K+1) := by
  obtain ⟨l,r,e,S,t,_,⟨g,deg,eq⟩,c,d⟩ := shared_restriction h K (by simp)
  refine ⟨l,r,e,?_⟩
  have le : dim S ≤ flatCost k (K+1) := by
    by_contra! large
    have b := degree_map (degree_shift _ _ deg S.1) S.2.subtype (map_add _)
    obtain ⟨W,u,same⟩ := constant_subflat b k large
    obtain ⟨y,hy,ne⟩ := hard S.1 S.2 W u
    apply ne
    rw [eq _ (by simp [pts]),eq _ (anchor S)]
    simpa using same y hy
  have div := (Nat.le_div_iff_mul_le (show 0 < oddSize K by unfold oddSize; omega)).mpr
    (show t * oddSize K ≤ s by rwa [mul_comm])
  simp [dim] at c le
  omega

theorem operand_width (f : ∀ N, Cube N → Bit) (k : ℕ → ℕ) (C L : ℕ)
    (logarithmic : ∀ᶠ n : ℕ in atTop, k n ≤ C*Nat.log 2 n)
    (hard : ∀ᶠ n : ℕ in atTop, Disperses (f n) (k n)) :
    ∀ᶠ N : ℕ in atTop, ∀ s F J H P, Compiled (f N) s F J H P →
      L*(2*N) ≤ L*(s+J)+N ∧ (P → L*(2*N) ≤ L*(s+F)+N) := by
  filter_upwards [logarithmic,hard,log_growth C (4*L) (4*L)] with N hn h e
  intro s F J H P prog
  obtain ⟨_,_,width,cost⟩ := finite_structural prog h (4*L)
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at cost
  suffices p : L*(2*N) ≤ L*(s+J)+N from ⟨p,fun q => width q ▸ p⟩
  by_cases high : 2*N ≤ s+J
  · exact (Nat.mul_le_mul_left L high).trans (by omega)
  have t := Nat.div_mul_le_self s (oddSize (4*L))
  have step := Nat.mul_le_mul_left (s/oddSize (4*L))
    (show 4*L ≤ oddSize (4*L) by unfold oddSize; omega)
  nlinarith [e _ hn,Nat.mul_le_mul_left L cost]

theorem narrow_example :
    ∃ P : Prop, P ∧ Compiled (fun _ : Cube 1 => (1:Bit)*1) 3 1 1 1 P := by
  refine ⟨_,?_,Blocks.clearRoot (s := 2) (F := 0) (J := 0) (H := 0) (Q := True) (g := fun _ => (1:Bit)*1) (CutTree.mul (.raw (constant_on (f := fun _ => 1) 1 (fun _ _ => rfl)))
    (.raw (constant_on (f := fun _ => 1) 1 (fun _ _ => rfl)))) ?_⟩
  · simp
  intro T _ aff
  exact Blocks.last (.add (.mul (.raw aff) (.raw aff)) (.mul (.raw aff) (.raw aff)))
    (.wire (Or.inl (Or.inr (Set.mem_insert ..))))

end
end RhoFloor.Track115
