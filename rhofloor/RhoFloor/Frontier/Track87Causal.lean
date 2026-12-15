module

public import RhoFloor.Frontier.Track87Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical
variable {V E I M Y : Type} {G : Pairs V E} {D : Pairs V I} {T : ℕ}

/-- One entry per transmission, in chronological order. The source vector ranges
over a Cartesian product. Causality, decoding and capacity accounting use only
transmissions with indices below T. The functions are total on ℕ, and
`physical` constrains the endpoints at every natural index. -/
structure Protocol (G : Pairs V E) (D : Pairs V I) (M Y : Type) (T : ℕ) where
  wire : ℕ → E
  src : ℕ → V
  dst : ℕ → V
  physical : ∀ t, (src t = G.l (wire t) ∧ dst t = G.r (wire t)) ∨
    (src t = G.r (wire t) ∧ dst t = G.l (wire t))
  send : ℕ → (I → M) → Y
  causal : ∀ t < T, ∀ x y, (∀ i, D.l i = src t → x i = y i) →
    (∀ u < t, dst u = src t → send u x = send u y) → send t x = send t y
  decode : ∀ i x y, (∀ a, D.l a = D.r i → x a = y a) →
    (∀ u < T, dst u = D.r i → send u x = send u y) → x i = y i

variable (P : Protocol G D M Y T)

def packets (S : Set V) (t : ℕ) := {u | u < t ∧ (P.src u ∈ S ∨ P.dst u ∈ S)}
def demands (G : Pairs V E) (D : Pairs V I) (S : Set V) :=
  {i | profile G S (D.l i) ≠ profile G S (D.r i)}

theorem rectangle (S : Set V) (x y : I → M) (hx : ∀ t ∈ packets P S T, P.send t x = P.send t y)
    (i : I) (hi : i ∈ demands G D S) : x i = y i := by
  obtain ⟨A,hl,hr,he⟩ := (separated_cut G S _ _).mp hi
  let z (j : I) := if D.l j ∈ A then x j else y j
  let side (v : V) := if v ∈ A then x else y
  have own (j : I) (v : V) (e : D.l j = v) : z j = side v j := by
    subst v; unfold z side; split <;> rfl
  have changeSide (u) (hu : u < T) :
      P.send u (side (P.src u)) = P.send u (side (P.dst u)) := by
    by_cases h : P.src u ∈ S ∨ P.dst u ∈ S
    · have hg := hx u ⟨hu,h⟩
      unfold side; split_ifs <;> simp [hg]
    push Not at h
    have hs : P.src u ∈ A ↔ P.dst u ∈ A := by
      rcases P.physical u with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h ⊢
      · exact he _ h.1 h.2
      exact (he _ h.2 h.1).symm
    simp [side,hs]
  have matchSend (t) (ht : t < T) : P.send t z = P.send t (side (P.dst t)) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      refine Eq.trans (P.causal t ht _ _ (fun j => own j _) ?_) (changeSide t ht)
      intro u hu e
      rw [ih u hu (by omega),e]
  have hd := P.decode i z (side (D.r i)) (fun j => own j _)
    (fun u hu e => by rw [matchSend u hu,e])
  simpa [z,hl,side,hr] using hd

variable [Fintype I]

def mass (S : Set I) : ℝ := ∑ i : I, if i ∈ S then 1 else 0

/-- Shannon laws on sets of source and packet indices, stated in units of one
edge budget. The `dependence` field tests the protocol on arbitrary sets
of packet indices, including indices at least T. -/
structure Information (B : ℝ) where
  H : Set I → Set ℕ → ℝ
  sources : ∀ A, H A ∅ = mass A * B
  dependence : ∀ A U C W, (∀ x y : I → M, (∀ i ∈ A, x i = y i) →
    (∀ t ∈ U, P.send t x = P.send t y) →
    (∀ i ∈ C, x i = y i) ∧ (∀ t ∈ W, P.send t x = P.send t y)) → H C W ≤ H A U
  shannon : ∀ A U C W, H (A ∪ C) (U ∪ W) + H (A ∩ C) (U ∩ W) ≤ H A U + H C W
  capacity : ∀ e, H ∅ {u | u < T ∧ P.wire u = e} ≤ 1

variable {P} {B : ℝ} (H : Information P B)

def entropy (S : Set V) := H.H ∅ (packets P S T)

theorem info_mono {A C : Set I} {U W : Set ℕ} (ha : A ⊆ C) (hu : U ⊆ W) :
    H.H A U ≤ H.H C W :=
  H.dependence C W A U (fun _ _ h k => ⟨fun i hi => h i (ha hi),fun t ht => k t (hu ht)⟩)

theorem determined (S : Set V) (A : Set I) (ha : A ⊆ demands G D S) :
    H.H A (packets P S T) ≤ entropy H S :=
  H.dependence _ _ _ _ (fun x y _ h => ⟨fun i hi => rectangle P S x y h i (ha hi),h⟩)

theorem forced_entropy (S : Set V) : forced G D S * B ≤ entropy H S := by
  have he : forced G D S = mass (demands G D S) := by
    apply sum_congr rfl
    intro i _
    by_cases hh : profile G S (D.l i) = profile G S (D.r i) <;> simp [demands,hh]
  rw [he]
  rw [← H.sources]
  exact (info_mono H (Set.Subset.refl _) (Set.empty_subset _)).trans
    (determined H S _ (Set.Subset.refl _))

theorem total_entropy : entropy H Set.univ = Fintype.card I * B := by
  have he : demands G D Set.univ = Set.univ :=
    Set.eq_univ_of_forall (fun i => ends_forced G _ (D.ne i) (.inl (Set.mem_univ _)))
  have eq : H.H Set.univ ∅ = Fintype.card I * B := by simp [H.sources,mass]
  rw [← eq]
  apply le_antisymm
  · apply H.dependence
    intro x y h _
    have : x = y := funext fun i => h i trivial
    subst y; exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact (info_mono H (Set.Subset.refl _) (Set.empty_subset _)).trans
    (determined H _ _ he.ge)

theorem entropy_shannon (S U : Set V) :
    entropy H (S ∪ U) + entropy H (S ∩ U) ≤ entropy H S + entropy H U ∧
    entropy H (S ∪ U) + mass (demands G D S ∩ demands G D U) * B ≤
      entropy H S + entropy H U := by
  have eq : packets P (S ∪ U) T = packets P S T ∪ packets P U T := by
    ext; simp only [packets,Set.mem_ofPred_eq,Set.mem_union]; tauto
  have sub : packets P (S ∩ U) T ⊆ packets P S T ∩ packets P U T := by
    intro t; simp only [packets,Set.mem_ofPred_eq,Set.mem_inter_iff]; tauto
  have aux (A) (h : A ⊆ demands G D S ∩ demands G D U) :=
    (H.shannon A (packets P S T) A (packets P U T)).trans
      (add_le_add (determined H S _ (h.trans Set.inter_subset_left))
        (determined H U _ (h.trans Set.inter_subset_right)))
  simp only [Set.union_self,Set.inter_self] at aux
  unfold entropy
  rw [eq,← H.sources]
  exact ⟨(add_le_add le_rfl (info_mono H (Set.Subset.refl _) sub)).trans (aux ∅ (Set.empty_subset _)),
    (add_le_add (info_mono H (Set.empty_subset _) (Set.Subset.refl _))
      (info_mono H (Set.Subset.refl _) (Set.empty_subset _))).trans (aux _ (Set.Subset.refl _))⟩

end RhoFloor.Track87
