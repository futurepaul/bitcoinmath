module

public import RhoFloor.Frontier.Track72Route

/-! Forward and reverse resource recurrences for the two networks. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def debit (base step : ℕ) : ℕ → ℕ
  | 0 => base
  | r+1 => 2 * debit base step r + (2^(r+1)-1)*step

theorem debit_eq (a b r : ℕ) :
    debit a b r + 2^r*b = (r*2^r+1)*b + 2^r*a := by
  induction r with
  | zero => simp [debit,add_comm]
  | succ r ih =>
    have h : 2^(r+1)-1+1 = 2^(r+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    calc
      _ = 2 * (debit a b r + 2^r*b) + (2^(r+1)-1)*b := by rw [debit,pow_succ]; ring
      _ = _ := by
        rw [ih]
        have he := congrArg (· * b) h
        rw [add_mul,one_mul,pow_succ] at he
        rw [pow_succ]
        calc
          _ = 2*(r*2^r*b + 2^r*a) + b + ((2^r*2-1)*b + b) := by ring
          _ = _ := by rw [he]; ring

theorem debit_same (a r : ℕ) : debit a a r = (r*2^r+1)*a :=
  Nat.add_right_cancel (debit_eq a a r)

variable {key : A → ℕ} {e : A → Word I} {u v : Rows X A} {r : ℕ}
  [Fintype I] [Fintype J]

theorem merge_pass (test : Tester X key e j)
    (base : ∀ i < 2^r, ∀ P, S ≤ P → Test key (u i) (v i) P k)
    (hu : Ready e (2^r) u S) (hv : Ready e (2^r) v S) (f : A → Word J) :
    Pass S (debit (k+Fintype.card I) (j+Fintype.card I) r)
      (debit (Fintype.card J) (Fintype.card J) r)
      (Ready e (2*2^r) (merge key r u v)) (Ready f (2*2^r) (merge key r u v))
      (fun T => Ready f (2^r) u T ∧ Ready f (2^r) v T) := by
  induction r generalizing u v S with
  | zero =>
    obtain ⟨P,p,hp,g⟩ := cas (base 0 (by decide) S le_rfl) (hu _ (by decide))
      (hv _ (by decide)) f
    refine ⟨_,p,?_,fun T ht ans => ?_⟩
    · intro i _
      simp only [merge]
      split
      · exact hp.1
      · exact hp.2
    obtain ⟨Q,q,hq⟩ := g T ht ⟨ans 0 (by decide),ans 1 (by decide)⟩
    refine ⟨_,q,fun i hi => ?_,fun i hi => ?_⟩ <;> have : i = 0 := by simpa using hi
    · subst i; exact hq.1
    · subst i; exact hq.2
  | succ r ih =>
    rw [pow_succ'] at hu hv base
    obtain ⟨P,p,hp,g⟩ := ih (u := fun i => u (2*i)) (v := fun i => v (2*i))
      (S := S) (fun i hi => base _ (by omega)) (fun i hi => hu _ (by omega))
      (fun i hi => hv _ (by omega))
    obtain ⟨Q,q,hq,h⟩ := ih (u := fun i => u (2*i+1)) (v := fun i => v (2*i+1))
      (S := P) (fun i hi _ l => base _ (by omega) _ (p.le.trans l))
      (fun i hi => (hu _ (by omega)).up p.le) (fun i hi => (hv _ (by omega)).up p.le)
    obtain ⟨W,w,hw,l⟩ := finish_pass test (by positivity) (hp.up q.le) hq f
    rw [debit,debit, two_mul (debit _ _ _),two_mul (debit _ _ _), merge, pow_succ']
    refine ⟨_,seqProg (seqProg p q) w,hw,fun T ht ans => ?_⟩
    obtain ⟨U,s,ha,hb⟩ := l T ht ans
    obtain ⟨V,t,hv₁,hv₂⟩ := h U (w.le.trans (ht.trans s.le)) hb
    obtain ⟨Z,z,hz₁,hz₂⟩ := g V (q.le.trans (w.le.trans (ht.trans (s.le.trans t.le))))
      (ha.up t.le)
    rw [Nat.add_comm (_+_)]
    refine ⟨_,seqProg s (seqProg t z),fun i hi => ?_,fun i hi => ?_⟩
    · rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with he|he
      · simpa only [← he] using hz₁ (i/2) (by omega)
      · simpa only [← he] using (hv₁ (i/2) (by omega)).up z.le
    · rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with he|he
      · simpa only [← he] using hz₂ (i/2) (by omega)
      · simpa only [← he] using (hv₂ (i/2) (by omega)).up z.le

theorem sort_pass (test : Tester X key e j) (hu : Ready e (2^r) u S) (f : A → Word J) :
    Pass S (comparators r*(j+Fintype.card I)) (comparators r*Fintype.card J)
      (Ready e (2^r) (sortRows key r u)) (Ready f (2^r) (sortRows key r u))
      (Ready f (2^r) u) := by
  induction r generalizing u S with
  | zero =>
    rw [comparators, zero_mul,zero_mul,sortRows]
    exact ⟨_,.start,hu,fun _ _ h => ⟨_,.start,h⟩⟩
  | succ r ih =>
    rw [pow_succ'] at hu
    obtain ⟨P,p,hp,g⟩ := ih (u := u) (S := S) (fun i hi => hu _ (by omega))
    obtain ⟨Q,q,hq,h⟩ := ih (u := fun i => u (2^r+i)) (S := P)
      (fun i hi => (hu _ (by omega)).up p.le)
    obtain ⟨W,w,hw,l⟩ := merge_pass test (k := j) (fun i hi _ le =>
      test _ _ _ ((hp i hi).up (q.le.trans le)) ((hq i hi).up le)) (hp.up q.le) hq f
    rw [debit_same] at w
    rw [comparators, two_mul, add_mul,add_mul,add_mul _ _ (Fintype.card J),
      add_mul _ _ (Fintype.card J), sortRows,pow_succ']
    refine ⟨_,seqProg (seqProg p q) w,hw,fun T ht ans => ?_⟩
    obtain ⟨U,s,ha,hb⟩ := l T ht ans
    rw [debit_same] at s
    obtain ⟨V,t,hv⟩ := h U (w.le.trans (ht.trans s.le)) hb
    obtain ⟨Z,z,hz⟩ := g V (q.le.trans (w.le.trans (ht.trans (s.le.trans t.le))))
      (ha.up t.le)
    rw [Nat.add_comm (_+_) ((r*2^r+1)*_)]
    refine ⟨_,seqProg s (seqProg t z),fun i hi => ?_⟩
    by_cases hi' : i < 2^r
    · exact hz i hi'
    simpa only [Nat.add_sub_of_le (le_of_not_gt hi')] using (hv (i-2^r) (by omega)).up z.le

end RhoFloor.Track72
