module
public import RhoFloor.Frontier.Track65Filtration

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module Submodule Equiv Equiv.Perm Frontier.Track38
noncomputable section
variable {n a t : ℕ} {A B U : Space n}

lemma shift_eval (E : Perm (Input n)) (d : Dual Bit (BFun n)) (hd : d 1 = 0)
    (x : Input n) (r : Bit) {f : BFun n} (hf : f ∈ coords E) :
    f (E.symm (E x + r • (fun i => d (fun y => E y i)))) = f x + r * d f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with rfl | ⟨i,rfl⟩
    · simp [hd]
    · simp
  | zero => simp
  | add _ _ _ _ h k => simp only [Pi.add_apply,h,k,map_add,mul_add]; abel
  | smul c _ _ h => simp only [Pi.smul_apply,h,map_smul,smul_eq_mul]; ring

lemma shift_step (hn : 4 ≤ n) (E : Perm (Input n)) (R : Space n)
    (z f g : BFun n) (h1 : 1 ∈ R) (hf : f ∈ R) (hg : g ∈ R)
    (he : R ⊔ span Bit {z} = coords E) (hz : z ∉ R) :
    ∃ D : Perm (Input n), sign D = sign E ∧ R ⊔ span Bit {z+f*g} ≤ coords D := by
  obtain ⟨d,hd,hr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  have h0 {u} (hu : u ∈ R) : d u = 0 :=
    (mem_bot ..).mp (hr ▸ (show d u ∈ R.map d from ⟨u,hu,rfl⟩) : d u ∈ (⊥ : Submodule Bit Bit))
  have hr' : R ≤ coords E := he ▸ le_sup_left
  let v : Input n := fun i => d (fun y => E y i)
  let p : BFun n := fun x => (f*g) (E.symm x)
  have hi : ∀ x, p (x + p x • v) = p x := by
    intro y
    obtain ⟨x,rfl⟩ := E.surjective y
    unfold p v
    simp only [Pi.mul_apply,E.symm_apply_apply,shift_eval E d (h0 h1) _ _ (hr' hf),
      shift_eval E d (h0 h1) _ _ (hr' hg),h0 hf,h0 hg,mul_zero,add_zero]
  let D := toggle v p hi * E
  obtain ⟨L,b,hb⟩ := coords_spec (hr' hf)
  obtain ⟨M,c,hc⟩ := coords_spec (hr' hg)
  refine ⟨D,by rw [show D = _ from rfl, map_mul,
    toggle_even hn v p hi L M b c (by simp [p,hb,hc]),one_mul],?_⟩
  have aux {u : BFun n} (hu : u ∈ coords E) : u + d u • (f*g) ∈ coords D := by
    obtain ⟨T,s,hs⟩ := coords_spec hu
    have e : u + d u • (f*g) = fun x => T (D x) + s := by
      funext x
      rw [← E.apply_symm_apply (D x), ← hs]
      change u x + d u * (f*g) x = u (E.symm (E x + p (E x) • v))
      have q : p (E x) = (f*g) x := by simp [p]
      rw [q,mul_comm,shift_eval E d (h0 h1) _ _ hu]
    rw [e]
    exact coords_mem T s
  apply sup_le
  · intro u hu; simpa [h0 hu] using aux (hr' hu)
  · apply (span_singleton_le_iff_mem ..).mpr
    have hx : z ∈ coords E := he ▸ mem_sup_right (subset_span (Set.mem_singleton _))
    simpa [(bit01 _).resolve_left hd] using aux hx

lemma Trace.encode (hn : 4 ≤ n) (h : Trace A B U t)
    (hb : finrank Bit B ≤ n+1) (hu : n+1+t ≤ finrank Bit U)
    (E : Perm (Input n)) (he : A = coords E) :
    ∃ D : Perm (Input n), sign D = sign E ∧ B = coords D := by
  induction h generalizing E with
  | free => exact ⟨E,rfl,he⟩
  | product R z f g h1 hf hg =>
    have hh := (Trace.product R z f g h1 hf hg).rev.rank
    have hz : z ∉ R := by
      intro hz
      have e : R ⊔ span Bit {z} = R := sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr hz)
      have ee : R ⊔ span Bit {z+f*g} = R ⊔ span Bit {f*g} := by
        have hi (p : BFun n) : R ⊔ span Bit {z+p} ≤ R ⊔ span Bit {p} :=
          sup_le le_sup_left ((span_singleton_le_iff_mem ..).mpr
            (add_mem_sup hz (subset_span (Set.mem_singleton p))))
        exact le_antisymm (hi _) (by simpa [← add_assoc,double] using hi (z+f*g))
      rw [e] at hu
      rw [ee] at hb
      omega
    obtain ⟨D,hd,hd'⟩ := shift_step hn E R z f g h1 hf hg he hz
    exact ⟨D,hd,eq_of_le_of_finrank_le hd' (by rw [coords_rank]; omega)⟩
  | @join A B C U V t u h k ih ik =>
    have ha : finrank Bit A = n+1 := he ▸ coords_rank E
    have hB := cleanToffoli_cutHull_finrank_le h k ha.le hb (t+u) hu
    have hs := finrank_mono (le_inf h.rev.left k.left)
    have := U.finrank_sup_add_finrank_inf_eq V
    have := h.rank
    have := k.rev.rank
    have := k.rank
    have := h.rev.rank
    obtain ⟨D,hd,hd'⟩ := ih (by omega) (by omega) E he
    obtain ⟨F,hf,hf'⟩ := ik hb (by omega) D hd'
    exact ⟨F,hf.trans hd,hf'⟩

theorem cleanToffoli_tight_zeroAncilla_even (hn : 4 ≤ n) {F : Perm (Input n)}
    (h : Trace (coords 1) (coords F) U t) (hu : n+1+t ≤ finrank Bit U) : sign F = 1 := by
  obtain ⟨D,hd,he⟩ := h.encode hn (coords_rank F).le hu 1 rfl
  have hx := (hull_le _).mp he.le
  choose L c hc using fun i => coords_spec (hx.2 i)
  have ha := affine_even hn (F*D⁻¹) (LinearMap.pi L) c (by
    intro x; funext i; simp [hc])
  rwa [map_mul,sign_inv,hd,Perm.sign_one,mul_one] at ha

section Physical
variable {W : Type} [DecidableEq W]

def legal : LogicGate W → Prop
  | .flip _ => True
  | .xor i j => j ≠ i
  | .toffoli i j k => j ≠ i ∧ k ≠ i

def live (X : Input n → W → Bit) := hull (fun i x => X x i)
def rest (X : Input n → W → Bit) (i : W) := hull (fun j : {j // j ≠ i} => fun x => X x j)

lemma separate (X : Input n → W → Bit) (i : W) :
    live X = rest X i ⊔ span Bit {fun x => X x i} := by
  have h := (hull_le _).mp (le_refl (live X))
  have k := (hull_le _).mp (le_refl (rest X i))
  refine le_antisymm ((hull_le _).mpr ⟨mem_sup_left k.1,fun j => ?_⟩)
    (sup_le ((hull_le _).mpr ⟨h.1,fun j => h.2 j⟩) ((span_singleton_le_iff_mem ..).mpr (h.2 i)))
  by_cases hj : j = i
  · subst j; exact mem_sup_right (subset_span (Set.mem_singleton _))
  · exact mem_sup_left (k.2 ⟨j,hj⟩)

lemma next_live (X : Input n → W → Bit) (i : W) (p : BFun n) :
    live (fun x j => if j = i then X x i + p x else X x j) =
      rest X i ⊔ span Bit {(fun x => X x i)+p} := by
  rw [separate _ i]
  simp [rest,show (∀ j : {j // j ≠ i}, (j : W) ≠ i) from fun j => j.property,show (fun x => X x i + p x) = (fun x => X x i)+p from rfl]

lemma stable (R : Space n) (z p : BFun n) (hp : p ∈ R) :
    R ⊔ span Bit {z+p} = R ⊔ span Bit {z} := by
  have h := (span_singleton_le_iff_mem ..).mpr hp
  have he (x : BFun n) : R ⊔ span Bit {x} ⊔ span Bit {p} = R ⊔ span Bit {x} :=
    sup_eq_left.mpr (h.trans le_sup_left)
  simpa only [he] using swap_span R z p

lemma gate_trace (X : Input n → W → Bit) (g : LogicGate W) (hg : legal g) :
    ∃ U, Trace (live X) (live (fun x => gateEval g (X x))) U (toffoliCount [g]) := by
  have hr (i : W) := (hull_le _).mp (le_refl (rest X i))
  cases g with
  | flip i =>
    rw [show live (fun x => gateEval (.flip i) (X x)) = live X by
      rw [show (fun x => gateEval (.flip i) (X x)) =
        (fun x j => if j = i then X x i + (1 : BFun n) x else X x j) from rfl,
        next_live,stable _ _ _ (hr i).1,← separate]]
    exact ⟨_,.free _⟩
  | xor i j =>
    have hj : (fun x => X x j) ∈ rest X i := (hr i).2 ⟨j,hg⟩
    rw [show live (fun x => gateEval (.xor i j) (X x)) = live X by
      rw [show (fun x => gateEval (.xor i j) (X x)) =
        (fun x k => if k = i then X x i + X x j else X x k) from rfl,
        next_live X i (fun x => X x j),stable _ _ _ hj,← separate]]
    exact ⟨_,.free _⟩
  | toffoli i j k =>
    let f : BFun n := fun x => X x j
    let g : BFun n := fun x => X x k
    rw [show (fun x => gateEval (.toffoli i j k) (X x)) =
        (fun x l => if l = i then X x i + (f*g) x else X x l) from rfl,
        next_live, separate X i]
    exact ⟨_,.product _ _ f g (hr i).1 ((hr i).2 ⟨j,hg.1⟩) ((hr i).2 ⟨k,hg.2⟩)⟩

lemma run_trace (X : Input n → W → Bit) (gs : List (LogicGate W)) (h : ∀ g ∈ gs, legal g) :
    ∃ U, Trace (live X) (live (fun x => runLogic gs (X x))) U (toffoliCount gs) := by
  induction gs generalizing X with
  | nil => exact ⟨_,.free _⟩
  | cons g gs ih =>
    obtain ⟨U,hu⟩ := gate_trace X g (h g (by simp))
    obtain ⟨V,hv⟩ := ih (fun x => gateEval g (X x)) (fun i hi => h i (by simp [hi]))
    rw [show toffoliCount (g::gs) = toffoliCount [g] + toffoliCount gs by
      cases g <;> simp [toffoliCount,add_comm]]
    exact ⟨_,hu.join hv⟩
end Physical

structure CleanToffoliCircuit (n a : ℕ) where
  gates : List (LogicGate (Fin n ⊕ Fin a))
  valid : ∀ g ∈ gates, legal g

def pad (a : ℕ) (x : Input n) : Fin n ⊕ Fin a → Bit := Sum.elim x 0

def CleanToffoliCircuit.computesClean (T : CleanToffoliCircuit n a) (F : Input n → Input n) :=
  ∀ x, runLogic T.gates (pad a x) = pad a (F x)

def CleanToffoliCircuit.toffoliCount (T : CleanToffoliCircuit n a) := Track59.toffoliCount T.gates

lemma pad_live (a : ℕ) (E : Perm (Input n)) :
    live (fun x => pad a (E x)) = coords E := by
  have h := (hull_le _).mp (le_refl (coords E))
  have k := (hull_le _).mp (le_refl (live (fun x => pad a (E x))))
  apply le_antisymm
  · refine (hull_le _).mpr ⟨h.1,?_⟩
    rintro (i|j)
    · exact h.2 i
    · exact zero_mem _
  · exact (hull_le _).mpr ⟨k.1,fun i => k.2 (.inl i)⟩

theorem oddPerm_cleanToffoli_ge_mc_succ (hn : 4 ≤ n)
    (F : Perm (Input n)) (hodd : sign F = -1)
    (L : ℕ) (hMC : ∀ C : MCCircuit n n, C.computes (onBits F) → L ≤ C.mcSize)
    (T : CleanToffoliCircuit n a) (hT : T.computesClean F) : L+1 ≤ T.toffoliCount := by
  obtain ⟨U,h⟩ := run_trace (pad a) T.gates T.valid
  rw [show (fun x => runLogic T.gates (pad a x)) = (fun x => pad a (F x)) from funext hT,
    pad_live,show live (pad (n := n) a) = coords 1 from pad_live a 1] at h
  have := cleanToffoli_span_finrank_ge_mc h L hMC
  by_contra! hlt
  unfold CleanToffoliCircuit.toffoliCount at hlt
  have he := cleanToffoli_tight_zeroAncilla_even hn h (by omega)
  rw [he] at hodd
  exact absurd hodd (by decide)
end
end RhoFloor.Track65
