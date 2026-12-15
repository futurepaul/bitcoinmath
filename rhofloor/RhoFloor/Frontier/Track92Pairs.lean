module
import all Mathlib.Data.List.Sort
public import RhoFloor.Frontier.Track92Quartets

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85

def ledger (h : Table tutte) (l : List (ℕ × ℕ)) :=
  (l.map fun p => cost h p.2 p.1).sum

theorem double_cover : (quartets.flatMap outer).Perm
    (quartets.flatMap inner ++ quartets.flatMap inner) := by
  have sorted : sortedTriples (quartets.flatMap outer) =
      sortedTriples (quartets.flatMap inner ++ quartets.flatMap inner) := by
    apply eq_of_beq
    decide +kernel
  unfold sortedTriples at sorted
  exact (List.perm_insertionSort _ _).symm.trans
    (sorted.symm ▸ List.perm_insertionSort _ _)

variable {B M : ℝ} {h : Table tutte}

def R (h : Table tutte) (a : Chart) := cost h a.y a.f

def W (h : Table tutte) (a b : Chart) := cost h (shared a b) a.f

def L (h : Table tutte) (k : ℕ) (a : Chart) := cost h (a.y &&& k) a.f

def pairCost (h : Table tutte) (z : ℕ) (a b : Chart) := val h (z ||| a.y ||| b.y) - val h z

theorem member_bounds (H : History tutte B M h) {z k : ℕ} {a b c d : Chart}
    (m : MemberCheck z k a b c d) : R h a ≤ 9*M - 72*B ∧
    cost h a.y (z ||| k) ≤ R h a - L h k a ∧
    L h k a ≤ W h a b + W h a c + W h a d := by
  obtain ⟨cut,pureF,ok,inc,eq,_⟩ := m
  refine ⟨by simpa [R] using cut_price H _ _ _ _ _ cut pureF,
    cost_weaken H _ _ _ _ ok inc,?_⟩
  unfold L
  rw [eq]
  exact cost_three H _ _ _ _

theorem pair_bounds (H : History tutte B M h) {z k s : ℕ} {a b : Chart}
    (p : PairCheck z k a b s) :
    2 * pairCost h z a b + W h a b + W h b a ≤ 2 * (R h a + R h b) ∧
    val h (z ||| a.y ||| b.y ||| k) ≤ val h (z ||| a.y ||| b.y) := by
  obtain ⟨isle,x1,x2,y1,y2,h1,h2⟩ := p
  refine ⟨?_,island_replay H _ _ _ isle⟩
  have u := cost_weaken H _ _ _ _ x1 x2
  have v := cost_weaken H _ _ _ _ y1 y2
  have j := cost_antitone H a.y _ _ h1
  have l := cost_antitone H b.y _ _ h2
  unfold pairCost W R cost at *
  rw [Nat.or_assoc,Nat.or_comm b.y a.y,← Nat.or_assoc] at u
  linarith

theorem pair_floor (H : History tutte B M h) {z k : ℕ} {a b c d : Chart}
    (px : val h (z ||| a.y ||| b.y ||| k) ≤ val h (z ||| a.y ||| b.y))
    (py : val h (z ||| c.y ||| d.y ||| k) ≤ val h (z ||| c.y ||| d.y))
    (all : val h (z ||| (a.y ||| b.y ||| c.y ||| d.y)) = 120*B)
    (hz : val h z = 116*B) :
    4*B + cost h k z ≤ pairCost h z a b + pairCost h z c d := by
  have t : val h (z ||| (a.y ||| b.y ||| c.y ||| d.y)) + val h (z ||| k) ≤
      val h (z ||| a.y ||| b.y ||| k) + val h (z ||| c.y ||| d.y ||| k) := by
    unfold val
    simp only [bag_join]
    apply H.toPoly.merge <;> grind
  unfold pairCost cost
  linarith

theorem star_charge (H : History tutte B M h) (q : Quartet) (w u : ℕ)
    (ok : Good q) (star : Stars tutte u (q.z ||| (q.a.y &&& w ||| q.b.y &&& w |||
      q.c.y &&& w ||| q.d.y &&& w))) :
    4 * B ≤ ledger h (triples q w) := by
  obtain ⟨pur,a,b,c,d,_⟩ := ok
  have ht : val h (q.z ||| (q.a.y &&& w ||| q.b.y &&& w ||| q.c.y &&& w ||| q.d.y &&& w)) =
      (120 : ℕ) * B := stars_total H _ _ star
  have hz := pure_count H _ _ pur
  norm_num at ht hz
  have lo : 4 * B ≤ cost h (q.a.y &&& w ||| q.b.y &&& w |||
      q.c.y &&& w ||| q.d.y &&& w) q.z := by unfold cost; linarith only [ht,hz]
  have hi := cost_four H (q.a.y &&& w) (q.b.y &&& w) (q.c.y &&& w) (q.d.y &&& w) q.z
  simp only [ledger,triples,Quartet.members,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  linarith only [lo,hi,cost_antitone H (q.a.y &&& w) _ _ a.2.2.2.2.2,
    cost_antitone H (q.b.y &&& w) _ _ b.2.2.2.2.2,
    cost_antitone H (q.c.y &&& w) _ _ c.2.2.2.2.2,
    cost_antitone H (q.d.y &&& w) _ _ d.2.2.2.2.2]

theorem both_stars (H : History tutte B M h) (q : Quartet) (ok : Good q) :
    8 * B ≤ ledger h (outer q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,left,right⟩ := id ok
  have a := star_charge H q q.left q.u ok left
  have b := star_charge H q q.right q.v ok right
  unfold outer ledger
  rw [List.map_append,List.sum_append]
  unfold ledger at a b
  linarith

end RhoFloor.Track92
