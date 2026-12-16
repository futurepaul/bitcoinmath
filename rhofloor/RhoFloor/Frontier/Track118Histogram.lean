module
public import RhoFloor.Frontier.Track118Support
public import RhoFloor.Frontier.Track116Memo

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

variable {X : Type} [Fintype X]

-- The counter is remaining credit. A failed guard drops the entire branch.
def rawCount (z t : X → Bool) (op : Fin 16 → (X → Bool) → (X → Bool) → X → Bool)
    (out : ℕ) : List ℕ → Bank X → ℕ → ℕ
  | [],p,_ => hist (p++List.replicate out z) t
  | e::es,p,H =>
    let q := p++List.replicate e z
    sumPool q fun x => sumPool q fun y =>
      if charge false x y ≤ H then
        ∑ c, rawCount z t op out es (p++[op c x y]) (H-charge false x y)
      else 0

def histCount (z t : X → Bool) (op : Fin 16 → (X → Bool) → (X → Bool) → X → Bool)
    (out : ℕ) : List ℕ → ((X → Bool) → ℕ) → ℕ → ℕ
  | [],h,_ => Track112.weight z out h t
  | e::es,h,H =>
    let w := Track112.weight z e h
    ∑ x, w x * ∑ y, w y *
      if charge false x y ≤ H then
        ∑ c, histCount z t op out es (bump h (op c x y)) (H-charge false x y)
      else 0

theorem charged_dp (z t : X → Bool) (op : Fin 16 → (X → Bool) → (X → Bool) → X → Bool)
    (out H : ℕ) (es : List ℕ) (p : Bank X) :
    rawCount z t op out es p H = histCount z t op out es (hist p) H := by
  induction es generalizing p H with
  | nil => simp [rawCount,histCount,pointer_multiplicity]
  | cons e es ih =>
    simp only [rawCount,histCount,histogram_sum,pointer_multiplicity,ih,update_hist]

theorem fallback_histogram (z t : X → Bool)
    (op : Fin 16 → (X → Bool) → (X → Bool) → X → Bool)
    (d s a H : ℕ) (p : Bank X) (length : p.length = d+2) (names : s+d+2 ≤ 2^a) :
    let extra := (List.range s).map (fun i => 2^a-(p.length+i))
    let out := 2^a-(p.length+s)
    (∀ i ≤ s, p.length+i+(2^a-(p.length+i)) = 2^a) ∧
      rawCount z t op out extra p H = histCount z t op out extra (hist p) H :=
  ⟨fun _ _ => by omega,charged_dp ..⟩

theorem cone_sum {s D : ℕ} (need : Parents s D) (start : Finset (Fin s))
    (test : Records s D → Bool) (pos : 0 < D)
    (localTest : ∀ seen x y, y ∈ cylinder seen x →
      nextSlot need start seen x = none → test y = test x)
    (H : ℕ) (x : Records s D) :
    estimate need start test H ∅ x = ∑ y, finish need start test H ∅ y := by
  simpa [cylinder] using estimate_exact need start test pos localTest H ∅ x

end RhoFloor.Track118
