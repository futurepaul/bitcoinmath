module

public import RhoFloor.Frontier.Track72Network

/-! The table tag is the least significant key bit. At the leaves of the
merge both tags are constants, saving a gate on each of the first comparisons. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

abbrev Entry (n : ℕ) := Cube n × B
def label (a : Entry n) := 2 * code a.1 + a.2.val
def packet (F : Cube n → Cube m) (a : Entry n) : Word (Fin n ⊕ Unit ⊕ Fin m) :=
  Sum.elim a.1 (Sum.elim (fun _ => a.2) (if a.2 = 0 then F a.1 else 0))
def value (F : Cube n → Cube m) (a : Entry n) := F a.1

def table (n : ℕ) : Rows X (Entry n) := fun i _ =>
  ((index n).symm ⟨i % 2^n, Nat.mod_lt _ (by positivity)⟩,0)
def tagged (u : Rows X (Cube n)) : Rows X (Entry n) := fun i x => (u i x,1)
def joined (u : Rows X (Cube n)) := merge label n (table n) (tagged (sortRows code n u))

theorem table_code (i : ℕ) (hi : i < 2^n) (x : X) :
    code ((table n i x).1) = i :=
  (congrArg Fin.val ((index n).apply_symm_apply ⟨i % 2^n,Nat.mod_lt _ (by positivity)⟩)).trans
    (Nat.mod_eq_of_lt hi)

theorem packet_test (F : Cube n → Cube m) : Tester X label (packet F) (n+1) := by
  intro u v S hu hv
  let w (a : Entry n) : Cube (n+1) := Fin.cons a.2 a.1
  have ready (z : X → Entry n) (h : Seen (packet F) z S) : Seen id (w ∘ z) S := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h (.inr (.inl ()))
    simpa [w,packet] using h (.inl j)
  have eq (a : Entry n) : code (w a) = label a := by simp [w,code,label]
  simpa only [Test,Function.comp_apply,eq] using compare_bits _ _ (ready u hu) (ready v hv)

theorem leaf_test (u : Rows X (Cube n)) (i : ℕ) (h : 1 ≤ S) (hu : Seen id (u i) S) :
    Test label (table n i) (tagged u i) S n := by
  have ht : Seen id (fun x : X => (table n i x).1) S := fun _ => constant h _
  obtain ⟨T,p,hp⟩ := compare_bits _ _ ht hu
  refine ⟨_,p,?_⟩
  convert hp using 1
  funext x
  change flag (2*code (u i x) + (1 : B).val < 2*code (table n i x).1 + (0 : B).val) = _
  simp only [flag,ZMod.val_zero,ZMod.val_one]
  split_ifs <;> first | rfl | omega

/-- For each address a, the cuts just below and just above its table
entry differ by exactly one. -/
theorem adjacent_cuts (u : Rows X (Cube n)) (x : X) (a : ℕ) (ha : a < 2^n) :
    ∃ c, Cut label (joined u) x (2*a) (2*2^n) c ∧
      Cut label (joined u) x (2*a+1) (2*2^n) (c+1) := by
  obtain ⟨d,hd,h⟩ := sort_cut code n u x a
  have ht (i : ℕ) (hi : i < 2^n) : label (table n i x) = 2*i := by
    rw [label,table_code i hi]
    rfl
  refine ⟨a+d,merge_cut ha.le hd ?_ ?_,?_⟩
  · intro i hi
    rw [ht i hi]
    omega
  · intro i hi
    rw [← h i hi]
    simp only [tagged,label,ZMod.val_one]
    omega
  rw [show a+d+1 = a+1+d by omega]
  apply merge_cut ha hd
  · intro i hi
    rw [ht i hi]
    omega
  intro i hi
  rw [← h i hi]
  simp only [tagged,label,ZMod.val_one]
  omega

theorem previous (u : Rows X (Cube n)) (x : X) (i : ℕ) (hi : i < 2*2^n)
    (h : (joined u i x).2 = 1) :
    0 < i ∧ (joined u (i-1) x).1 = (joined u i x).1 := by
  let a := code (joined u i x).1
  obtain ⟨c,hc,hd⟩ := adjacent_cuts u x a (code_lt _)
  have eq : label (joined u i x) = 2*a+1 := by rw [label,h,ZMod.val_one]
  have he := hd i hi
  rw [eq] at he
  have pos : 0 < i := by omega
  refine ⟨pos,code_inj ?_⟩
  change code (joined u (i-1) x).1 = a
  have lo := hc (i-1) (by omega)
  have := (joined u (i-1) x).2.val_lt
  by_cases hn : a+1 < 2^n
  · obtain ⟨d,hd',_⟩ := adjacent_cuts u x (a+1) hn
    have hh := hd' i hi
    rw [eq] at hh
    have up := hd' (i-1) (by omega)
    rw [label] at lo up
    omega
  have := code_lt (joined u (i-1) x).1
  rw [label] at lo
  omega

def gates (n m : ℕ) :=
  comparators n * (2*n+m) + debit (2*n+1+m) (2*n+2+m) n +
    (n*2^n+1)*m + (2*2^n-1)*m

theorem scan (F : Cube n → Cube m) (u : Rows X (Cube n))
    (h : Ready (packet F) (2*2^n) (joined u) S) :
    Build S ((2*2^n-1)*m) (Ready (value F) (2*2^n) (joined u)) := by
  suffices ∀ l, l < 2*2^n → Build S (l*m) (Ready (value F) (l+1) (joined u)) by
    have pos : 0 < 2*2^n := by positivity
    simpa only [Nat.sub_add_cancel pos] using this (2*2^n-1) (by omega)
  intro l
  induction l with
  | zero =>
    intro hl
    rw [zero_mul]
    refine ⟨_,.start,fun i hi j => ?_⟩
    have hi' : i < 2*2^n := by omega
    convert h i hi' (.inr (.inr j)) using 1
    funext x
    have hz : (joined u i x).2 = 0 := (bit _).resolve_right fun he => by
      have := (previous u x i hi' he).1
      omega
    simp [packet,value,hz]
  | succ l ih =>
    intro hl
    rw [Nat.succ_mul]
    apply (ih (by omega)).bind
    intro P hp prev
    have tag := hp (h _ hl (.inr (.inl ())))
    obtain ⟨Q,q,hq⟩ := parallel _ _ (fun _ : Fin m => tag) (prev l (by omega))
    rw [Fintype.card_fin] at q
    refine ⟨_,q,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · intro j
      convert add_mem (q.le (hp (h _ hl (.inr (.inr j))))) (hq j) using 1
      funext x
      rcases bit (joined u (l+1) x).2 with he|he
      · simp [packet,value,he]
      have eq := (previous u x _ hl he).2
      simp only [Nat.add_sub_cancel] at eq
      simp [packet,value,he,eq]
    exact (prev _ lt).up q.le

theorem lookup (F : Cube n → Cube m) (u : Rows X (Cube n))
    (ho : 1 ≤ S) (hu : Ready id (2^n) u S) :
    Build S (gates n m) (Ready F (2^n) u) := by
  have test : Tester X code id n := fun _ _ _ => compare_bits _ _
  obtain ⟨P,p,hp,back⟩ := sort_pass test hu F
  have const := ho.trans p.le
  have ht : Ready (packet F) (2^n) (table n) P := fun i _ j =>
    constant const (packet F ((index n).symm ⟨i % 2^n, Nat.mod_lt _ (by positivity)⟩,0) j)
  have hq : Ready (packet F) (2^n) (tagged (sortRows code n u)) P := by
    rintro i hi (j|_|j)
    · exact hp i hi j
    · exact constant const 1
    simpa [packet,tagged] using (constant const 0)
  obtain ⟨Q,q,ready,undo⟩ := merge_pass (packet_test F) (k := n)
    (fun i hi _ le => leaf_test _ i (const.trans le) ((hp i hi).up le)) ht hq (value F)
  obtain ⟨W,w,answers⟩ := scan F u ready
  obtain ⟨T,t,_,res⟩ := undo W w.le answers
  obtain ⟨U,s,hs⟩ := back T (q.le.trans (w.le.trans t.le)) res
  have run := seqProg (seqProg (seqProg (seqProg p q) w) t) s
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,debit_same] at run
  rw [show n+(n+(1+m)) = 2*n+1+m by omega,
    show n+1+(n+(1+m)) = 2*n+2+m by omega] at run
  refine ⟨_,?_,hs⟩
  convert run using 1
  unfold gates
  ring

end RhoFloor.Track72
