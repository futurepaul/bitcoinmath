module

public import RhoFloor.Frontier.Track86Offsets
public import RhoFloor.Frontier.Track81Gram

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track73.Atlas Track81

structure Face where
  p : Fin 4
  q : Fin 4
  a : Fin 4
  d : Fin 4
  flip : Bool

def face : ℕ → Face
  | 0x1683 => ⟨0,3,1,2,true⟩
  | 0x1687 => ⟨1,3,0,2,true⟩
  | 0x18e7 | 0x19e6 | 0x1be4 => ⟨1,2,0,3,true⟩
  | 0x19e3 => ⟨0,2,1,3,true⟩
  | 0x1ee1 => ⟨0,1,2,3,false⟩
  | _ => ⟨2,3,0,1,true⟩

def place (f : Face) (s u v w : Bool) : Four :=
  fun i => if i = f.p then u else if i = f.q then v else if i = f.a then s else w

def restricted (t : ℕ) (s u w : Bool) :=
  table t (place (face t) s u (u ^^ (face t).flip) w)

def planeOK (r : Record) :=
  let f := face r.t
  decide ([f.p,f.q,f.a,f.d].Nodup) && r.sample.length == 8 &&
  (r.sample == points.filter (fun x => (x.testBit f.p.val ^^ x.testBit f.q.val) == f.flip)) &&
  decide (∀ s u w : Bool, restricted r.t s u w = (restricted r.t false false false ^^ s ^^ u ^^ w))

def tenOK (r : Record) :=
  let z := r.sample.map fun x => x ^^^ (if r.t == 0x1681 then 8 else 4)
  z.length == 12 && z.eraseDups.length == 10 && moment z 0x6996 == -4 &&
    (quadratic.drop 5).all fun c => moment z c == 4

def hasPlane (t : ℕ) := (quadratic.drop 5).any fun c =>
  parityFace t c || parityFace t (c ^^^ 65535)

theorem planes_census :
    zeroCore.length = 18 ∧ (zeroCore.filter planeOK).length = 16 ∧
    (zeroCore.filter fun r => !planeOK r).map Record.t = [0x1681,0x19e1] ∧
    zeroCore.all (fun r => dualOK r && (planeOK r || (tenOK r && !hasPlane r.t))) = true ∧
    (zeroCore.filter planeOK).map Record.t =
      [0x0693,0x0697,0x069f,0x1683,0x1687,0x1697,0x1698,0x1699,
       0x169a,0x169b,0x169e,0x18e7,0x19e3,0x19e6,0x1be4,0x1ee1] := by decide +kernel

theorem plane_xor (r : Record) (hr : r ∈ zeroCore.filter planeOK) (s u w : Bool) :
    restricted r.t s u w = (restricted r.t false false false ^^ s ^^ u ^^ w) := by
  have h := (List.mem_filter.mp hr).2
  simp only [planeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2 s u w

theorem mux_table : ∀ s u v w : Bool,
    table 0x1be4 ![s,u,v,w] = ((if s then v else u) ^^ w) ∧
    table 0x1be4 ![s,u,v,w] = table 0x1ee1 ![!s,!(u ^^ v),u,w] := by decide +kernel

def shear {K : Type} (u v : Cube K) : Cube K := fun k => u k ^^ v k

theorem matched_bijection {K : Type} (s u v : Cube K) :
    shear u (shear u v) = v ∧ ∀ a k d : K,
    table 0x1be4 ![s a,u k,v k,u d] = table 0x1ee1 ![!(s a),!(shear u v k),u k,u d] :=
  ⟨by funext i; simp [shear],fun _ _ _ => (mux_table ..).2⟩

theorem truth_tables : ∀ a b c d : Bool,
    table 0x03fc ![a,!b,!c,d] = !((b && c) ^^ d) ∧
    table 0x01fe ![!a,!b,!c,d] = !((a && b && c) ^^ d) ∧
    table 0x3cc3 ![a,b,c,d] = !(b ^^ c ^^ d) ∧
    table 0x1ee1 ![!a,!b,c,d] = ((a && b) ^^ c ^^ d) ∧
    table 0x06f9 ![a,b,!c,d] = !(((a ^^ b) && c) ^^ d) ∧
    ∀ p : Bool, (((a && b) ^^ p) ^^ ((c && d) ^^ p)) = table 0x7888 ![a,b,c,d] :=
  by decide +kernel

theorem ejection :
    (core.filter (fun r => [0x06f9,0x1ee1].contains r.t)).map (fun r => (r.t,r.tier)) =
      [(0x06f9,1),(0x1ee1,0)] ∧ bent 0x7888 = true ∧
    points.all (fun m => ((moment points (0x7888 ^^^ character m)).natAbs == 4)) = true := by
  decide +kernel

theorem hard_substitution (t : ℕ) (h : t = 0x06f9 ∨ t = 0x1ee1) :
    ¬ DegreeTwo (table t) := by
  have he : survivors.any (fun r => r.rep == t) = true := by
    rcases h with rfl|rfl <;> decide +kernel
  obtain ⟨r,hr,ht⟩ := List.any_eq_true.mp he
  rw [← eq_of_beq ht]
  obtain ⟨hm,hh⟩ := List.mem_filter.mp hr
  exact ((exact_class r hm (g := table r.rep) ⟨1,fun _ => false,false,by intro x; simp; congr 1; funext i; simp [rewire]⟩).2.2 hh).2.1
