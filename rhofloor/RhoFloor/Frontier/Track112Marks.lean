module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {n k H a r : ℕ} {A : Oracle}
abbrev Signal (n : ℕ) := Column (Row n)

def hits (i : Fin n) (f : Signal n) : Bool :=
  decide (∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y)

def Thin (S : Finset (Fin n)) (p : List (Signal n)) :=
  (∀ i ∈ S, p.countP (hits i) ≤ 1) ∧
  ∀ f ∈ p, ∀ i ∈ S, hits i f → ∀ j ∈ S, hits j f → i = j

theorem sensitive (S : Finset (Fin n)) (f : Signal n) (x y : Row n)
    (off : ∀ j, j ∉ S → x j = y j) (diff : f x ≠ f y) :
    ∃ i ∈ S, hits i f := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact (diff (congrArg f (funext fun j => off j (by simp)))).elim
  | @insert i S hi ih =>
    let z := Function.update x i (y i)
    by_cases h : f x = f z
    · obtain ⟨j,hj,l⟩ := ih z (fun j hj => by
        by_cases eq : j = i
        · simp [z,eq]
        simp [z,eq,off j (by simp [eq,hj])]) (h ▸ diff)
      exact ⟨j,mem_insert_of_mem hj,l⟩
    exact ⟨i,mem_insert_self ..,decide_eq_true
      ⟨x,z,fun j hj => by simp [z,hj],h⟩⟩

theorem pin_hit {c : Fin 17} {i : Fin n} {p : List (Signal n)}
    (live : hits i (emit A c p)) : 0 < p.countP (hits i) := by
  obtain ⟨x,y,h,d⟩ := of_decide_eq_true live
  apply List.countP_pos_iff.mpr
  by_contra bad
  apply d
  exact congrArg (fire A c) (List.map_congr_left fun f hf => by
    by_contra neq
    exact bad ⟨f,hf,decide_eq_true ⟨x,y,h,neq⟩⟩)

theorem one_bit_factor {X : Type} (f g : X → Bool)
    (h : ∀ x y, g x = g y → f x = f y) : ∃ u : Bool → Bool, f = u ∘ g := by
  let u := fun b => decide (∃ x, g x = b ∧ f x = true)
  refine ⟨u,funext fun x => Bool.eq_iff_iff.mpr ?_⟩
  simp only [Function.comp_apply,u,decide_eq_true_eq]
  exact ⟨fun hx => ⟨x,rfl,hx⟩,fun ⟨y,hy,hf⟩ => (h x y hy.symm).trans hf⟩

def MuxTests (f : Signal n) :=
  ∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l →
    ∃ g : Bool × Bool → Bool → Row n,
    (∀ p z, f (g p z) = mux p z) ∧
    (∀ p p' z t, t ≠ i → t ≠ j → g p z t = g p' z t) ∧
    (∀ p t, t ≠ l → g p false t = g p true t)

-- The third mark only has to survive the first merger.
theorem first_merger {S : Finset (Fin n)} {p q : List (Signal n)} {out : Signal n}
    {c : Fin 17} (run : Run A out (emit A c p::q) r a)
    (test : MuxTests out) (thin : Thin S (p++q)) (i j : Fin n)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (li : 0 < p.countP (hits i))
    (lj : 0 < p.countP (hits j)) : ∀ l ∈ S, 0 < p.countP (hits l) := by
  intro l hl
  by_contra bad
  obtain ⟨g,h,off,third⟩ := test i j l ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  let B := fun x => emit A c p (g x false)
  have fixed (x z) : emit A c p (g x z) = B x := by
    cases z
    · rfl
    exact (show B x = emit A c p (g x true) from by
      by_contra d
      exact bad (pin_hit (A := A) (c := c) (i := l) (p := p)
        (decide_eq_true ⟨_,_,third x,d⟩))).symm
  have eq (x y) (e : B x = B y) (z) : mux x z = mux y z := by
    rw [← h,← h]
    apply run_congr run
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [fixed,fixed,e]
    by_contra diff
    obtain ⟨u,hu,hf'⟩ := sensitive {i,j} f (g x z) (g y z)
      (fun t ht => off x y z t (by simp_all only [mem_insert,mem_singleton,not_or]; tauto)
        (by simp_all only [mem_insert,mem_singleton,not_or]; tauto)) diff
    have other := List.countP_pos_iff.mpr (show ∃ f ∈ q, hits u f from ⟨f,hf,hf'⟩)
    have lim := thin.1 u (by simp at hu; rcases hu with rfl|rfl <;> assumption)
    rw [List.countP_append] at lim
    simp at hu
    rcases hu with rfl|rfl <;> omega
  have inj : Function.Injective B := fun x y e => Prod.ext (eq x y e false) (eq x y e true)
  have := Fintype.card_le_of_injective B inj
  simp at this

def Fits (S : Finset (Fin n)) (g : Row k → Row n) :=
  ∀ i, (∃ b, ∀ x, g x i = b) ∨ i ∈ S ∧ ∃ j, ∀ x, g x i = x j

theorem thin_restrict {S : Finset (Fin n)} {p : List (Signal n)}
    (thin : Thin S p) {g : Row k → Row n} (fit : Fits S g) :
    (∀ f ∈ p.map (· ∘ g), held (inputs k) f) ∧
    (p.map (· ∘ g)).countP varies ≤ #S := by
  have diff {f : Signal n} (x y : Row k) (h : f (g x) ≠ f (g y)) :
      ∃ i ∈ S, hits i f ∧ g x i ≠ g y i := by
    obtain ⟨i,hi,l⟩ := sensitive (S.filter fun i => g x i ≠ g y i) f (g x) (g y)
      (fun i hi => by
        by_contra e
        apply hi
        rcases fit i with ⟨b,hb⟩|⟨m,_⟩
        · exact (e ((hb x).trans (hb y).symm)).elim
        exact mem_filter.mpr ⟨m,e⟩) h
    exact ⟨i,(mem_filter.mp hi).1,l,(mem_filter.mp hi).2⟩
  have witness {f : Signal n} (l : varies (f ∘ g)) :
      ∃ i ∈ S, hits i f ∧ ∃ j, ∀ x, g x i = x j := by
    simp only [varies,decide_eq_true_eq] at l
    have neq := l
    obtain ⟨x,hx⟩ : ∃ x, f (g x) ≠ f (g (fun _ => false)) := by
      by_contra! no
      exact neq ⟨_,no⟩
    obtain ⟨i,hi,l',d⟩ := diff _ _ hx
    rcases fit i with ⟨b,hb⟩|⟨_,hj⟩
    · exact (d ((hb _).trans (hb _).symm)).elim
    exact ⟨i,hi,l',hj⟩
  constructor
  · intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    by_cases const : ∃ b, ∀ x, (f ∘ g) x = b
    · exact Or.inl const
    obtain ⟨i,hi,l,j,ej⟩ := witness (f := f) (by simpa only [varies,decide_eq_true_eq] using const)
    refine Or.inr ⟨fun x => x j,List.mem_ofFn.mpr ⟨j,rfl⟩,one_bit_factor _ _ ?_⟩
    intro x y e
    by_contra d
    obtain ⟨t,ht,lt,d'⟩ := diff x y d
    rw [← thin.2 _ hf _ hi l _ ht lt,ej,ej] at d'
    exact d' e
  have bound : (p.map (· ∘ g)).countP varies ≤ ∑ i ∈ S, p.countP (hits i) := by
    clear thin
    induction p with
    | nil => simp
    | cons f p ih =>
      simp only [List.map_cons,List.countP_cons,sum_add_distrib]
      apply Nat.add_le_add ih
      split
      · rename_i l
        obtain ⟨i,hi,hit,_⟩ := witness l
        exact le_trans (by simp [hit] : 1 ≤ if hits i f then 1 else 0)
          (single_le_sum (f := fun j => if hits j f then 1 else 0) (fun _ _ => Nat.zero_le _) hi)
      exact Nat.zero_le _
  exact bound.trans (by simpa using sum_le_sum thin.1)

def HardTests (A : Oracle) (k H : ℕ) (f : Signal n) :=
  ∀ S : Finset (Fin n), k ≤ #S → ∃ g : Row k → Row n, Fits S g ∧
    ∀ y ∈ second A n k H, ∀ u : Bool → Bool, f ∘ g ≠ u ∘ y

theorem no_large_merger {S : Finset (Fin n)} {p q : List (Signal n)} {out : Signal n}
    {c : Fin 17} (run : Run A out (emit A c p::q) r a)
    (test : HardTests A k H out) (thin : Thin S (p++q)) (many : k ≤ #S)
    (room : #S ≤ H+1) (arity : p.length ≤ 6*n) (legal : c.val = 16 ∨ p.length = 2)
    (all : ∀ l ∈ S, 0 < p.countP (hits l)) : False := by
  obtain ⟨g,fit,miss⟩ := test S many
  obtain ⟨has,le⟩ := thin_restrict (p := p) (S := S) ⟨fun i hi =>
    by have := thin.1 i hi; rw [List.countP_append] at this; omega,
    fun f hf => thin.2 f (List.mem_append_left _ hf)⟩ fit
  have gate : Run A (emit A c p) p 0 p.length := by
    simpa using (Run.gate (p := p) (q := []) c legal (Run.done (out := emit A c p) (A := A)))
  have hit := tape_member (run_restrict gate g) has (by omega : _ ≤ H+1) arity
  apply (show ¬ ∃ u : Bool → Bool, out ∘ g = u ∘ (emit A c p ∘ g) from
    fun ⟨u,e⟩ => miss _ hit u e)
  apply one_bit_factor
  intro x y e
  apply run_congr run
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hf
  · exact e
  by_contra diff
  obtain ⟨i,hi,live⟩ := sensitive S f (g x) (g y) (fun j hj => by
    rcases fit j with ⟨b,hb⟩|⟨h,_⟩
    · rw [hb,hb]
    contradiction) diff
  have lim := thin.1 i hi
  rw [List.countP_append] at lim
  have := List.countP_pos_iff.mpr (show ∃ f ∈ q, hits i f from ⟨f,hf,live⟩)
  have := all i hi
  omega


theorem thin_mono {S T : Finset (Fin n)} {p : List (Signal n)}
    (h : Thin S p) (sub : T ⊆ S) : Thin T p :=
  ⟨fun i hi => h.1 i (sub hi),fun _ hf _ hi => fun l j hj =>
    h.2 _ hf _ (sub hi) l j (sub hj)⟩

theorem last_k {out : Signal n} {p : List (Signal n)}
    (run : Run A out p r a) (muxes : MuxTests out) (hard : HardTests A k H out)
    (room : k ≤ H) (arity : a ≤ 6*n) (S : Finset (Fin n)) (thin : Thin S p)
    (many : k ≤ #S) (budget : r+2*k ≤ H+1+#S) : False := by
  induction run generalizing S with
  | done =>
    obtain ⟨T,sub,e⟩ := exists_subset_card_eq many
    obtain ⟨g,fit,miss⟩ := hard T e.ge
    obtain ⟨h,l⟩ := thin_restrict (thin_mono thin sub) fit
    exact miss _ (tape_member (run_restrict Run.done g) h (by omega) arity) id rfl
  | @shuffle p q _ _ perm _ ih =>
    refine ih arity S ⟨?_,fun f hf => thin.2 _ (perm.mem_iff.mpr hf)⟩ many budget
    intro i hi
    rw [← perm.countP_eq]
    exact thin.1 _ hi
  | @fork f p r a tail ih =>
    by_cases e : #S = k
    · obtain ⟨g,fit,miss⟩ := hard S many
      obtain ⟨h,l⟩ := thin_restrict thin fit
      exact miss _ (tape_member (run_restrict (.fork tail) g) h (by omega) arity) id rfl
    suffices ∃ T ⊆ S, #S ≤ #T+1 ∧ ∀ i ∈ T, ¬hits i f by
      obtain ⟨T,sub,le,off⟩ := this
      have sm := thin_mono thin sub
      refine ih arity T ⟨?_,by simpa using sm.2⟩ (by omega) (by omega)
      intro i hi
      have h := sm.1 _ hi
      simpa only [List.countP_cons,ite_eq_right (off i hi),add_zero] using h
    by_cases l : ∃ i ∈ S, hits i f
    · obtain ⟨i,hi,v⟩ := l
      refine ⟨S.erase i,erase_subset ..,by rw [card_erase_of_mem hi]; omega,?_⟩
      intro j hj w
      exact (mem_erase.mp hj).1 (thin.2 f (by simp) j (mem_erase.mp hj).2 w i hi v)
    exact ⟨S,Subset.rfl,by omega,fun i hi h => l ⟨i,hi,h⟩⟩
  | @gate p q r a c legal tail ih =>
    refine ih (by omega) S ⟨?_,?_⟩ many budget
    · intro i hi
      have h := thin.1 _ hi
      rw [List.countP_append] at h
      rw [List.countP_cons]
      split
      · rename_i hit; have := pin_hit hit; omega
      omega
    intro f hf i hi li j hj lj
    rcases List.mem_cons.mp hf with rfl|hf
    · by_contra ne
      have all := first_merger tail muxes thin i j hi hj ne (pin_hit li) (pin_hit lj)
      obtain ⟨T,sub,e⟩ := exists_subset_card_eq many
      exact no_large_merger tail hard (thin_mono thin sub) e.ge (by omega)
        (by omega) legal (fun l hl => all l (sub hl))
    exact thin.2 f (List.mem_append_right _ hf) i hi li j hj lj

theorem raw_thin (n : ℕ) (b : List Bool) :
    Thin univ (inputs n ++ b.map fun v => fun _ => v) := by
  have zero (v : Bool) (i : Fin n) : hits i (fun _ => v) = false := by simp [hits]
  have only (j i : Fin n) (h : hits i (fun x => x j)) : j = i := by
    obtain ⟨x,y,h,d⟩ := of_decide_eq_true h
    exact by_contra fun ne => d (h j ne)
  constructor
  · intro i _
    rw [List.countP_append,List.countP_map]
    have c : b.countP (hits i ∘ fun v _ => v) = 0 := by
      rw [List.countP_eq_length_filter]
      simp [Function.comp_def,zero]
    rw [c,add_zero,List.countP_eq_length_filter]
    have h : (inputs n).filter (hits i) ⊆ [fun x => x i] := by
      intro f hf
      obtain ⟨hf,live⟩ := List.mem_filter.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      simp [only j i live]
    have nod : (inputs n).Nodup := by
      apply List.nodup_ofFn_ofInjective
      intro j l e
      by_contra ne
      have := congrFun e (fun t => decide (t = j))
      simp [Ne.symm ne] at this
    exact List.Nodup.length_le_of_subset (nod.filter _) h
  intro f hf i _ li j _ lj
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hf
    exact (only t i li).symm.trans (only t j lj)
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
  simp [zero] at li

-- The price relation is an equality for pruned circuits (including constants).
def Mixed (A : Oracle) (f : Signal n) (s : ℕ) :=
  ∃ (b : List Bool) (r a g : ℕ),
    Run A f (inputs n ++ b.map fun v => fun _ => v) r a ∧
    r+b.length+g+n = s+1 ∧ a ≤ 2*s

theorem mixed_lower {out : Signal n} {s excess : ℕ}
    (muxes : MuxTests out) (hard : HardTests A k H out) (small : excess ≤ n) (width : k ≤ n)
    (budget : excess+2*k ≤ H) (circuit : Mixed A out s) : 2*n+excess < s := by
  obtain ⟨b,r,a,g,run,h,le⟩ := circuit
  by_contra! cheap
  apply last_k run muxes hard (by omega) (by omega) _ (raw_thin n b)
  · simp; omega
  simp; omega

end RhoFloor.Track112
