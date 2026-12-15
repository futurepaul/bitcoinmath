module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

theorem core_identities (x : Four) :
    let z i := sign (x i)
    2 * sign (table 0x1be4 x) = z 1*z 3+z 2*z 3+z 0*z 1*z 3-z 0*z 2*z 3 ∧
    sign (table 0x1be4 x)*(z 1*z 3+z 2*z 3)-z 1*z 2 = 1 ∧
    sign (table 0x1ee1 x)*(2*z 2*z 3)+(z 0+z 1+z 0*z 1) = 1 := by
  revert x; decide +kernel

theorem core_boolean (x : Four) :
    table 0x1ee1 x = ((!x 0 && !x 1) ^^ x 2 ^^ x 3) ∧
    table 0x1be4 x = (x 1 ^^ (x 0 && (x 1 ^^ x 2)) ^^ x 3) := by
  revert x; decide +kernel

theorem subspace_xor (a b c : Bool) :
    table 0x1be4 ![a,b,!b,c] = (a ^^ b ^^ c) ∧
    table 0x1ee1 ![a,a,b,c] = (!(a ^^ b ^^ c)) := by
  revert a b c; decide +kernel

def bentTwo (x : Four) := (x 0 && x 1) ^^ (x 2 && x 3)

def bentQ : Poly (Fin 4) :=
  [(1/2,none,some 0),(1/2,none,some 1),(1/2,none,some 2),(1/2,none,some 3),(-1/2,some 0,some 1),(-1/2,some 2,some 3),
   (1,some 0,some 2),(1,some 0,some 3),(1,some 1,some 2),(1,some 1,some 3)]

theorem bent_certificate : cost bentQ = 7 ∧ ∀ x, 1 ≤ sign (bentTwo x) * evalQ bentQ x :=
  by decide +kernel

def twist (x : Cube (Fin 5)) :=
  (x 1 && (x 0 ^^ x 2)) ^^ (x 3 && (x 0 ^^ x 4))

theorem two_cycles (x : Cube (Fin 5)) (u v : Bool) :
    (table 0x1ee1 ![!x 1,!x 2,u,v] ^^ table 0x1ee1 ![!x 3,!x 4,u,v]) =
      bentTwo ![x 1,x 2,x 3,x 4] ∧
    (table 0x1be4 ![x 1,x 0,x 2,v] ^^ table 0x1be4 ![x 3,x 0,x 4,v]) = twist x := by
  revert x u v; decide +kernel

def twistQ (x : Cube (Fin 5)) :=
  let z i := sign (x i)
  1+z 1+z 3+z 1*z 3+
    (z 0*z 2 + z 0*z 4 + z 0*z 1*z 4 + z 0*z 2*z 3 - z 1*z 2*z 4 - z 2*z 3*z 4)/2

def eight : List (Cube (Fin 5)) :=
  ([6,7,12,13,18,19,24,25] : List ℕ).map fun n i => n.testBit i.val

private theorem twist_zero :
    ∀ i j : Option (Fin 5),
    (eight.map fun x => sign (twist x) * prodSpin i j x).sum = 0 := by decide +kernel

theorem twist_degree :
    (∀ x, 1 ≤ sign (twist x) * twistQ x) ∧ ¬DegreeTwo twist := by
  refine ⟨by decide +kernel,?_⟩
  have hz (q : Poly (Fin 5)) : (eight.map fun x => sign (twist x) * evalQ q x).sum = 0 := by
    induction q with
    | nil => simp [evalQ,value]
    | cons z q ih =>
      have e (x) : sign (twist x) * evalQ (z::q) x =
          z.1*(sign (twist x)*prodSpin z.2.1 z.2.2 x) + sign (twist x)*evalQ q x := by
        simp only [evalQ,value,List.map_cons,List.sum_cons,prodSpin]; ring
      simp_rw [e]
      rw [List.sum_map_add,List.sum_map_mul_left,twist_zero,ih,mul_zero,add_zero]
  rintro ⟨q,hq⟩
  have h := List.sum_le_sum (l := eight) fun x _ => hq x
  rw [hz] at h
  exact (show ¬(eight.map fun _ => (1:ℚ)).sum ≤ 0 by decide +kernel) h

theorem bent_avoid {I J : Type} [Fintype I] [Fintype J]
    (G H : Cube I → Cube J) (w : J → Fin 4 → I)
    (hc : ∀ x j, (G x j ^^ H x j) = bentTwo (x ∘ w j))
    (hn : 2646*(Fintype.card I+1) ≤ Fintype.card J) :
    Avoid (fun x => (G x,H x)) := by
  classical
  have ht : PTF 7 bentTwo := ⟨bentQ,by rw [bent_certificate.1]; norm_num,bent_certificate.2⟩
  obtain ⟨y,hy⟩ := gershgorin_avoid (L := 7) (by decide) (fun _ => bentTwo) w
    (fun _ => ht) hn
  refine ⟨(fun _ => false,y),fun x hx => hy x ?_⟩
  obtain ⟨hg,hh⟩ := Prod.mk.inj hx
  funext i
  simp [← hc,hg,hh]
