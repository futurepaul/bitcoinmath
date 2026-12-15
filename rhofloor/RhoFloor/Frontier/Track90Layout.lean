module

public import RhoFloor.Frontier.Track90Rates

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {n k r d m t : ℕ}

def liftedRow (F : Equiv.Perm (Cube n)) (k : ℕ) (w : Word (Cube n)) : RowIndex k → Ext n :=
  Sum.elim (moore (sample F) (k+1) w)
    (fun i => sample F w ^ (2^(k+1+i.val)))

private theorem full_lift (F : Equiv.Perm (Cube n)) (g : Fin m → Word (Cube n))
    (hm : m ≤ 2*k) (hg : ∀ i, g i ∈ lin (coords F)) (hi : LinearIndependent B g) :
    LinearIndependent (Ext n) (liftedRow F k ∘ g) := by
  let slot (i : Fin (2*k)) : RowIndex k :=
    if h : i.val < k+1 then .inl ⟨i,h⟩ else .inr ⟨i.val-(k+1),by omega⟩
  have he : LinearMap.funLeft (Ext n) (Ext n) slot ∘ (liftedRow F k ∘ g) =
      liftF F k ∘ g := by
    ext i j
    change liftedRow F k (g i) (slot j) = sample F (g i) ^ (2^j.val)
    unfold slot
    split
    · rfl
    next h => simp [liftedRow,Nat.add_sub_of_le (not_lt.mp h)]
  apply LinearIndependent.of_comp (LinearMap.funLeft (Ext n) (Ext n) slot)
  rw [he]
  exact moore_preserves _ (sample_faithful F) _ _ hm g hg hi

private theorem early_lift (F : Equiv.Perm (Cube n)) (g : Fin m → Word (Cube n))
    (hg : ∀ i, g i ∈ lin (coords F)) (hi : LinearIndependent B g)
    {e : ℕ} (he : e ≤ k+1) (E : Fin e ↪ Fin m) :
    ∃ U : Submodule (Ext n) (RowIndex k → Ext n),
      Function.Injective (fun x : U => fun i : Fin (k+1) => x.val (.inl i)) ∧
      ∀ i, liftedRow F k (g (E i)) ∈ U := by
  let v := liftedRow F k ∘ (g ∘ E)
  let U := span (Ext n) (Set.range v)
  let L : (RowIndex k → Ext n) →ₗ[Ext n] (Fin (k+1) → Ext n) :=
    LinearMap.funLeft (Ext n) (Ext n) Sum.inl
  have h : LinearIndependent (Ext n) (L ∘ v) :=
    moore_preserves _ (sample_faithful F) _ _ he _ (fun i => hg (E i)) (hi.comp E E.injective)
  refine ⟨U,?_,fun i => subset_span (Set.mem_range_self (f := v) i)⟩
  intro x y eq
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun (Ext n)).mp x.property
  obtain ⟨b,hb⟩ := (mem_span_range_iff_exists_fun (Ext n)).mp y.property
  change L x.val = L y.val at eq
  rw [← ha,← hb,map_sum,map_sum] at eq
  simp only [map_smul] at eq
  have hab : a = b := h.fintypeLinearCombination_injective
    (by simpa [Fintype.linearCombination_apply] using eq)
  exact Subtype.ext (ha.symm.trans (hab.symm ▸ hb))

/-- Only the distinguished product must have unique support. Each product has
at most k+1-d factors outside a common early family in the small binary basis. -/
def FilteredTop (F : Equiv.Perm (Cube n)) (k : ℕ) (f : Word (Cube n)) : Prop :=
  ∃ d m t e : ℕ, 1 ≤ d ∧ d ≤ k+1 ∧ m ≤ 2*k ∧ e ≤ k+1 ∧
    ∃ (g : Fin m → Word (Cube n)) (E : Fin e ↪ Fin m) (p : Fin t → Fin d ↪ Fin m)
      (a : Fin t) (l : Word (Cube n)),
      (∀ i, g i ∈ lin (coords F)) ∧ LinearIndependent B g ∧
      (∀ i, i ≠ a → ∃ j, ∀ b, p i j ≠ p a b) ∧
      (∀ i, ∃ P : Finset (Fin d), d + P.card ≤ k+1 ∧ ∀ j ∉ P, p i j ∈ Set.range E) ∧
      l ∈ aff (coords F)^(d-1) ∧ f = l + ∑ i, ∏ j, g (p i j)

/-- Degree-wise tensor readout on the low and top columns only. -/
def Prescribed (F : Equiv.Perm (Cube n)) (r k : ℕ) : Prop :=
  ∃ read : ∀ d : ℕ, (Fin d → RowIndex k) → Word (Layer (Fin n) r) →+ Ext n,
    ∀ d, 1 ≤ d → d ≤ k+1 → ∀ p : Fin d → RowIndex k, Function.Injective p →
      d + (lateSet p).card ≤ k+1 →
        (∀ l ∈ aff (coords F)^(d-1), read d p (samples r l) = 0) ∧
        (∀ w : Fin d → Word (Cube n), (∀ j, w j ∈ lin (coords F)) →
          read d p (samples r (∏ j, w j)) =
            (Matrix.of fun i j => liftedRow F k (w j) (p i)).det)

theorem physical_realization {F : Equiv.Perm (Cube n)}
    (prescribed : Prescribed F r k)
    (top : ∀ f, Cheap (aff (coords F)) k f → f ∉ (1 : Space (Cube n)) → FilteredTop F k f) :
    Realized F r k := by
  obtain ⟨read,hr⟩ := prescribed
  refine ⟨read,fun f hf hn => ?_⟩
  obtain ⟨d,m,t,e,hd,hk,hm,he,g,E,p,a,l,hg,hi,hp,hw,hl,eq⟩ := top f hf hn
  obtain ⟨U,hU,hE⟩ := early_lift F g hg hi he E
  let v := liftedRow F k ∘ g
  refine ⟨d,t,hd,hk,fun i => v ∘ p i,fun _ => 1,U,hU,?_,
    minor_nonzero v (full_lift F g hm hg hi) p a hp,?_⟩
  · intro i
    obtain ⟨P,hP,h⟩ := hw i
    refine ⟨P,hP,fun j hj => ?_⟩
    obtain ⟨b,eb⟩ := h j hj
    change liftedRow F k (g (p i j)) ∈ U
    rw [← eb]; exact hE b
  intro z hz hwt
  obtain ⟨zero,decode⟩ := hr d hd hk z hz hwt
  let S : Word (Cube n) →ₗ[B] Word (Layer (Fin n) r) := LinearMap.pi fun s => moment (Mono s.val)
  change _ = read d z (S f)
  rw [eq,map_add,map_add,show read d z (S l) = 0 from zero _ hl,zero_add,map_sum,map_sum]
  unfold minorSignal
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul]
  exact (decode (fun j => g (p i j)) (fun j => hg _)).symm

theorem prescribed_rate (F : ∀ n, Equiv.Perm (Cube n)) (N₀ : ℕ)
    (layout : ∀ n ≥ N₀, Prescribed (F n) (73*n/2500) (41*n/400))
    (top : ∀ n ≥ N₀, ∀ f, Cheap (aff (coords (F n))) (41*n/400) f →
      f ∉ (1 : Space (Cube n)) → FilteredTop (F n) (41*n/400) f) :
    ∀ n ≥ max N₀ 3, 2*n+41*n/400-73*n/2500-2 ≤ Tclean (F n) ∧
      20733*n ≤ 10000*(Tclean (F n)+3) := by
  intro n hn
  have ⟨h₁,h₂⟩ := filtered_rate F N₀ (fun j hj =>
    physical_realization (layout j hj) (top j hj)) n hn
  exact ⟨h₁,by omega⟩

end RhoFloor.Track90
