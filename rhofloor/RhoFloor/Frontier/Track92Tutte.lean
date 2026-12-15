module
public import RhoFloor.Frontier.Track92Pairs

@[expose] public section
noncomputable section
namespace RhoFloor.Track92

variable {B M : ℝ} {h : Table tutte}

def sumR (h : Table tutte) (q : Quartet) := R h q.a + R h q.b + R h q.c + R h q.d

def sumW (h : Table tutte) (q : Quartet) :=
  W h q.a q.b + W h q.a q.c + W h q.a q.d + W h q.b q.a + W h q.b q.c + W h q.b q.d +
  W h q.c q.a + W h q.c q.b + W h q.c q.d + W h q.d q.a + W h q.d q.b + W h q.d q.c

theorem quartet_estimates (H : History tutte B M h) (q : Quartet) (ok : Good q) :
    sumR h q ≤ 4*(9*M - 72*B) ∧
    ledger h (inner q) ≤ sumW h q ∧
    4*B - cost h q.core q.z ≤ sumR h q - ledger h (inner q) ∧
    6*(4*B + cost h q.core q.z) + sumW h q ≤ 6*sumR h q ∧
    4*B ≤ sumR h q := by
  obtain ⟨pur,a,b,c,d,ab,ac,ad,bc,bd,cd,recov,_⟩ := ok
  have hz := pure_count H _ _ pur
  have ht : val h (q.z ||| q.allY) = (120 : ℕ)*B := stars_total H _ _ recov
  norm_num at ht hz
  have A := member_bounds H a
  have C := member_bounds H c
  have D := member_bounds H d
  have E := member_bounds H b
  have eq : ledger h (inner q) =
      L h q.core q.a + L h q.core q.b + L h q.core q.c + L h q.core q.d := by
    simp [ledger,inner,triples,Quartet.members,L,add_assoc]
  rw [eq]
  unfold sumR sumW
  refine ⟨by linarith only [A.1,E.1,C.1,D.1],
    by linarith only [A.2.2,E.2.2,C.2.2,D.2.2],?_,?_,?_⟩
  · have lower : 4*B - cost h q.core q.z ≤ cost h q.allY (q.z ||| q.core) := by
      have sub : bag tutte (q.z ||| q.allY) ⊆ bag tutte (q.z ||| q.core ||| q.allY) := by
        simp only [bag_join]; grind
      have le : val h (q.z ||| q.allY) ≤ val h (q.z ||| q.core ||| q.allY) := H.mono sub
      unfold cost
      linarith only [hz,ht,le]
    unfold Quartet.allY at lower
    linarith only [lower,cost_four H q.a.y q.b.y q.c.y q.d.y (q.z ||| q.core),
      A.2.1,E.2.1,C.2.1,D.2.1]
  · have u := pair_bounds H ab
    have v := pair_bounds H ac
    have w := pair_bounds H ad
    have x := pair_bounds H bc
    have y := pair_bounds H bd
    have z := pair_bounds H cd
    have f := pair_floor H u.2 z.2 ht hz
    have g := pair_floor H v.2 y.2 (by convert ht using 2; unfold Quartet.allY; ac_rfl) hz
    have i := pair_floor H w.2 x.2 (by convert ht using 2; unfold Quartet.allY; ac_rfl) hz
    linarith only [f,g,i,u.1,v.1,w.1,x.1,y.1,z.1]
  · have lower : cost h q.allY q.z = 4*B := by unfold cost; linarith only [ht,hz]
    unfold Quartet.allY at lower
    unfold R
    linarith only [lower,cost_four H q.a.y q.b.y q.c.y q.d.y q.z,
      cost_antitone H q.a.y _ _ a.2.2.2.2.2,cost_antitone H q.b.y _ _ b.2.2.2.2.2,
      cost_antitone H q.c.y _ _ c.2.2.2.2.2,cost_antitone H q.d.y _ _ d.2.2.2.2.2]

theorem tutte_first (H : History tutte B M h) : 73 * B ≤ 9 * M := by
  obtain ⟨q,hq⟩ : ∃ q, q ∈ quartets := ⟨_,List.mem_cons_self⟩
  have t := quartet_estimates H q (of_decide_eq_true (List.all_eq_true.mp board_replay _ hq))
  linarith only [t.1,t.2.2.2.2]

theorem ledger_flat (h : Table tutte) (f : Quartet → List (ℕ × ℕ)) (l : List Quartet) :
    (l.map fun q => ledger h (f q)).sum = ledger h (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons]
    unfold ledger; rw [List.map_append,List.sum_append]

theorem triple_lower (H : History tutte B M h) : 120*B ≤ ledger h (quartets.flatMap inner) := by
  have t := List.sum_le_sum (l := quartets) (f := fun _ => 8*B)
    (g := fun q => ledger h (outer q)) fun q hq =>
      both_stars H q (of_decide_eq_true (List.all_eq_true.mp board_replay _ hq))
  rw [ledger_flat] at t
  have e : ledger h (quartets.flatMap outer) = ledger h (quartets.flatMap inner ++
      quartets.flatMap inner) := (double_cover.map _).sum_eq
  rw [e,List.map_const',List.sum_replicate,show quartets.length = 30 from rfl,nsmul_eq_mul] at t
  unfold ledger at *
  rw [List.map_append,List.sum_append] at t
  norm_num at t
  linarith

theorem tutte_ceiling (H : History tutte B M h) : 883*B ≤ 108*M := by
  have t := List.sum_le_sum (l := quartets) (f := fun q => 7 * ledger h (inner q))
    (g := fun _ => 432*M - 3504*B) (by
      intro q hq
      obtain ⟨u,v,w,x,_⟩ := quartet_estimates H q
        (of_decide_eq_true (List.all_eq_true.mp board_replay _ hq))
      linarith)
  rw [List.sum_map_mul_left,ledger_flat,List.map_const',List.sum_replicate,
    show quartets.length = 30 from rfl,nsmul_eq_mul] at t
  norm_num at t
  linarith [triple_lower H]

theorem tutte_rate (H : History tutte B M h) (pos : 0 < M) :
    B/M ≤ 108/883 ∧ (108/883 : ℝ) < 11/89 := by
  exact ⟨(div_le_div_iff₀ pos (by norm_num)).mpr (by linarith [tutte_ceiling H]),by norm_num⟩

end RhoFloor.Track92
