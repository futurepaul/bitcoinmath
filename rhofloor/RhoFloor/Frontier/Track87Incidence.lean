module

public import RhoFloor.Frontier.Track87Average
public import RhoFloor.Frontier.Track87Heawood

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Equiv Finset
variable {M Y : Type} {T n : ℕ} {B : ℝ}

/-- Fixed length tables, five bits per entry. -/
def tab (a : ℕ) (i : Fin n) : Fin 14 := ⟨((a >>> (5*i.val))%32)%14,by omega⟩

def cage : Pairs (Fin 14) (Fin 21) :=
  ⟨tab 7851215395677441125401448448000,tab 15659221257387169537481062461768,by decide +kernel⟩

def farPairs : Pairs (Fin 14) (Fin 28) :=
  ⟨tab 269767036136120007785511814403140170547200,tab 580191210474748955199926559589259849149735,by decide +kernel⟩

theorem incidence_tables :
    (List.finRange 21).map (fun i => ((cage.l i).val,(cage.r i).val-7)) = heawoodPairs true ∧
    (List.finRange 28).map (fun i => ((farPairs.l i).val,(farPairs.r i).val-7)) = heawoodPairs false ∧
    (∀ i, (cage.r i).val ≥ 7) ∧ (∀ i, (farPairs.r i).val ≥ 7) := by decide +kernel

def cluster (m : ℕ) := {v : Fin 14 | m.testBit v.val = true}

def entry (n a : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((a >>> (5*i.val))%32)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def relabel (n a b : ℕ) (h : ∀ i, entry n b (entry n a i) = i) : Perm (Fin (n+1)) :=
  Equiv.ofBijective (entry n a)
    (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (g := entry n b) h))

abbrev aligned {k : ℕ} (G : Pairs (Fin 14) (Fin (k+1))) (a e : ℕ) (i : Fin (k+1)) :=
  (entry 13 a (G.l i) = G.l (entry k e i) ∧ entry 13 a (G.r i) = G.r (entry k e i)) ∨
  (entry 13 a (G.l i) = G.r (entry k e i) ∧ entry 13 a (G.r i) = G.l (entry k e i))

variable {P : Protocol cage farPairs M Y T} (H : Information P B)

theorem relabel_sym (m u a b e f d c : ℕ)
    (hv : ∀ i, entry 13 b (entry 13 a i) = i)
    (he : ∀ i, entry 20 f (entry 20 e i) = i)
    (hd : ∀ i, entry 27 c (entry 27 d i) = i)
    (hg : ∀ i, aligned cage a e i) (hj : ∀ i, aligned farPairs a d i)
    (hs : ∀ i : Fin 14, m.testBit i.val = u.testBit (entry 13 a i).val) :
    sym H (cluster u) = sym H (cluster m) := by
  let g := relabel 13 a b hv
  have h : g ∈ autos cage farPairs := ⟨⟨relabel 20 e f he,hg⟩,⟨relabel 27 d c hd,hj⟩⟩
  have eq : cluster u = g '' cluster m := by
    ext v
    obtain ⟨v,rfl⟩ := g.surjective v
    rw [g.injective.mem_set_image]
    change u.testBit (entry 13 a v).val = true ↔ m.testBit v.val = true
    rw [hs]
  rw [eq,sym_invariant H h]

end RhoFloor.Track87
