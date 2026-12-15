module

public import RhoFloor.Frontier.Track84Scan

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

variable {m : ℕ} [NeZero m] {I C : Type}

def distance (b j : Fin m) : ℕ := (b-j).val

theorem dist_zero (b j : Fin m) : distance b j = 0 ↔ j = b := by
  rw [distance,← Fin.val_zero (n := m),Fin.val_inj,sub_eq_zero,eq_comm]

theorem dist_inj (b : Fin m) : Function.Injective (distance b) :=
  fun _ _ h => sub_right_inj.mp (Fin.ext h)

theorem dist_next {b j : Fin m} (h : j ≠ b) : distance b (j+1)+1 = distance b j := by
  unfold distance
  rw [← sub_sub,Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mt (dist_zero b j).mp h))

theorem cycle_solve (c : Cube m) {b : Fin m} (hb : c b = 0) :
    Function.Bijective (fun x : Cube m => fun i => x i + c i * x (i+1)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro u v h
  funext i
  generalize e : distance b i = k
  induction k generalizing i with
  | zero =>
    obtain rfl := (dist_zero b i).mp e
    simpa [hb] using congrFun h i
  | succ k ih =>
    have hn : i ≠ b := mt (dist_zero b i).mpr (by omega)
    have he := ih (i+1) (by have := dist_next hn; omega)
    simpa only [he,add_left_inj] using congrFun h i

theorem forced_eq {μ : Word C → Cube m} {G : PairBits C m → PairBits C m}
    (hg : SectionOf (cycleMap μ) G) (z : PairBits C m) (b : Fin m)
    (hb : μ (ctrl z) b = 0) (i : Fin m) :
    dataBit (G z) i = dataBit z i + μ (ctrl z) i * dataBit (G z) (i+1) := by
  obtain ⟨x,hx⟩ := (cycle_solve _ hb).surjective (dataBit z)
  have he : cycleMap μ (Sum.elim (ctrl z) x) = z := by
    funext j
    rcases j with j|j
    · rfl
    exact congrFun hx j
  have h := hg (Sum.elim (ctrl z) x)
  rw [he] at h
  have hc : ctrl (G z) = ctrl z := funext fun j => congrFun h (.inl j)
  have hi : dataBit (G z) i + μ (ctrl (G z)) i * dataBit (G z) (i+1) = dataBit z i :=
    congrFun h (.inr i)
  rw [hc] at hi
  rw [← hi,add_assoc,twice,add_zero]

private theorem path_ones {b : Fin m} {x c : Cube m} {a : B}
    (hb : x b = a) (h : ∀ j, j ≠ b → x j = c j * x (j+1)) (i : Fin m) :
    x i = 1 ↔ a = 1 ∧ ∀ j, j ≠ b → distance b j ≤ distance b i → c j = 1 := by
  generalize e : distance b i = k
  induction k generalizing i with
  | zero =>
    have he := (dist_zero b i).mp e
    subst i
    exact ⟨fun h => ⟨hb.symm.trans h,fun j hj hd =>
      (hj ((dist_zero b j).mp (Nat.eq_zero_of_le_zero hd))).elim⟩,fun h => hb.trans h.1⟩
  | succ k ih =>
    have hn : i ≠ b := mt (dist_zero b i).mpr (by omega)
    rw [h _ hn,show ∀ u v : B, u*v = 1 ↔ u = 1 ∧ v = 1 by decide,
      ih (i+1) (by have := dist_next hn; omega)]
    refine ⟨fun ⟨hi,ha,hc⟩ => ⟨ha,fun j hj hd => ?_⟩,
      fun ⟨ha,hc⟩ => ⟨hc _ hn e.le,ha,fun j hj hd => hc _ hj (by omega)⟩⟩
    rcases Nat.eq_or_lt_of_le hd with he|hl
    · rwa [dist_inj b (he.trans e.symm)]
    exact hc j hj (by omega)

def pin (b i : Fin m) (s : Finset (Fin m)) (z : Word (Option ↥s)) (j : Fin m) : B :=
  if j = b ∨ distance b i < distance b j then 0
  else if hj : j ∈ s then z (some ⟨j,hj⟩) else 1

private theorem parity_row {b i : Fin m} {s : Finset (Fin m)} (hi : i ∈ s)
    (hs : ∀ j ∈ s, j ≠ b ∧ distance b j ≤ distance b i)
    (x : Word (Option ↥s) → Cube m)
    (hx : ∀ z, x z b = z none)
    (he : ∀ z j, j ≠ b → x z j = pin b i s z j * x z (j+1)) (v : Fin m) :
    ∑ z, x z v = if i = v then 1 else 0 := by
  have eq z := path_ones (hx z) (he z) v
  split
  · rename_i h
    subst v
    have h1 (z) : x z i = 1 ↔ z = 1 := by
      rw [eq]
      constructor
      · rintro ⟨hn,hc⟩
        ext (_|⟨j,hj⟩)
        · exact hn
        obtain ⟨ne,le⟩ := hs j hj
        simpa [pin,ne,not_lt.mpr le,hj] using hc j ne le
      rintro rfl
      refine ⟨rfl,fun j hj hd => ?_⟩
      simp [pin,hj,not_lt.mpr hd]
    rw [sum_eq_single_of_mem 1 (mem_univ _) (fun z _ hz =>
      (bit _).resolve_right (mt (h1 z).mp hz))]
    exact (h1 _).mpr rfl
  rename_i hn
  by_cases hv : distance b i < distance b v
  · have ne : v ≠ b := mt (dist_zero b v).mpr (by omega)
    exact sum_eq_zero (fun z _ => by rw [he _ _ ne]; simp [pin,hv])
  let a : Option ↥s := some ⟨i,hi⟩
  let u : Word (Option ↥s) := Pi.single a 1
  apply sum_involution (fun z _ => z + u)
  · intro z _
    have hsame : x (z+u) v = 1 ↔ x z v = 1 := by
      rw [eq,eq]
      have h0 : (z+u) none = z none := by simp [u,a]
      rw [h0]
      apply and_congr_right
      intro _
      refine forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun hd => ?_
      have ne : j ≠ i := by
        rintro rfl
        exact hn (dist_inj b (by omega))
      simp [pin,u,a,ne]
    have hh : x (z+u) v = x z v := by
      rcases bit (x (z+u) v) with h|h
      · exact h.trans ((bit _).resolve_right (mt hsame.mpr (by simp [h]))).symm
      exact h.trans (hsame.mp h).symm
    rw [hh,twice]
  · intro z _ _ h
    have e : u = 0 := add_left_cancel (h.trans (add_zero z).symm)
    simpa [u] using congrFun e a
  · intros; exact mem_univ _
  · intros; simp [add_assoc]

def probes {J : Type} (D : I → Type) [∀ i, Fintype (D i)] (z : ∀ i, D i → J) :
    Word J →ₗ[B] Word I where
  toFun f i := ∑ u, f (z i u)
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem cycle_witness [Fintype C] [Fintype I] [Nonempty I] [DecidableEq I]
    {μ : Word C → Cube m} {G : PairBits C m → PairBits C m}
    {d : ℕ} (hg : SectionOf (cycleMap μ) G)
    (v b : I → Fin m) (hv : Function.Injective v)
    (s : I → Finset (Fin m)) (hi : ∀ i, v i ∈ s i) (hd : ∀ i, d < (s i).card)
    (hs : ∀ i j, j ∈ s i → j ≠ b i ∧ distance (b i) j ≤ distance (b i) (v i))
    (u : ∀ i, Word (Option ↥(s i)) → Word C)
    (ha : ∀ i j, coords (u i) j ∈ vars _)
    (hu : ∀ i z, μ (u i z) = pin (b i) (v i) (s i) z) :
    ∃ D : Word (PairBits C m) →ₗ[B] Word I,
      (∀ f ∈ vars (C ⊕ Fin m) ^ (d+1), D f = 0) ∧
      ∀ i, ∃ f ∈ aff (coords G), ∀ j, D f j = if j = i then 1 else 0 := by
  classical
  let z (i : I) (w : Word (Option ↥(s i))) : PairBits C m :=
    Sum.elim (u i w) (fun j => if j = b i then w none else 0)
  refine ⟨probes _ z,?_,?_⟩
  · intro f hf
    funext i
    have hh : ∀ j, coords id j ∘ z i ∈ vars _ := by
      rintro (j|j)
      · exact ha i j
      by_cases hj : j = b i
      · simp [z,coords,hj,Function.comp_def]
        exact aff_mem (coords (id : Word (Option ↥(s i)) → _)) none
      simp [z,coords,hj,Function.comp_def]
      exact zero_mem _
    exact low_sum (restrict_power _ (aff_one _) hh hf) (by simp; exact hd i)
  intro j
  refine ⟨_,aff_mem _ (Sum.inr (v j)),fun i => ?_⟩
  let x (w) := dataBit (G (z i w))
  have e (w) (a) : x w a = (if a = b i then w none else 0) +
      pin (b i) (v i) (s i) w a * x w (a+1) := by
    have hm : μ (ctrl (z i w)) = _ := hu i w
    have h := forced_eq hg (z i w) (b i) (by rw [hm]; simp [pin]) a
    rw [hm] at h
    exact h
  have hr := parity_row (hi i) (hs i) x (fun w => by rw [e]; simp [pin])
    (fun w a h => by rw [e]; simp [h]) (v j)
  simp only [hv.eq_iff] at hr
  exact hr

theorem cycle_lower [Fintype C] [Fintype I] [Nonempty I] [DecidableEq I]
    {μ : Word C → Cube m} {G : PairBits C m → PairBits C m}
    {d k : ℕ} (hg : SectionOf (cycleMap μ) G) (hk : Computes G k)
    (v b : I → Fin m) (hv : Function.Injective v)
    (s : I → Finset (Fin m)) (hi : ∀ i, v i ∈ s i) (hd : ∀ i, d < (s i).card)
    (hs : ∀ i j, j ∈ s i → j ≠ b i ∧ distance (b i) j ≤ distance (b i) (v i))
    (u : ∀ i, Word (Option ↥(s i)) → Word C)
    (ha : ∀ i j, coords (u i) j ∈ vars _)
    (hu : ∀ i z, μ (u i z) = pin (b i) (v i) (s i) z) :
    Fintype.card I + d ≤ k := by
  classical
  obtain ⟨D,hl,hf⟩ := cycle_witness hg v b hv s hi hd hs u ha hu
  obtain ⟨P,p,hp⟩ := hk
  apply detector (aff_one _) p D hl
  intro i
  obtain ⟨f,h,e⟩ := hf i
  exact ⟨f,hp h,e⟩

end RhoFloor.Track84
