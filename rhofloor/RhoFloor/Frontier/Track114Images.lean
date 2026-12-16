module
public import RhoFloor.Frontier.Track114Return
public import RhoFloor.Frontier.Track114Walsh

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def correction (j : ℤ) (a b c d e : Bit) : ℤ :=
  let p := a+b+c+d+e
  let Q := a*(b+c+d+e+p)+b*(c+d+e+p)+c*(d+e+p)+d*(e+p)+e*p
  unaryWeight j (1+p) * ((j^3+j)/2 + (j-j^3)/2*signBit Q) +
    (if a = b ∧ b = c ∧ c = d ∧ d = e then (j^4-1)*signBit a*unaryWeight j a else 0)

theorem merged_exceptions (j : ℤ) (hj : j = 2 ∨ j = 3) :
    ∀ a b c d e : Bit, unaryWeight j a * unaryWeight j b * unaryWeight j c *
      unaryWeight j d * unaryWeight j e = correction j a b c d e := by
  rcases hj with rfl|rfl <;> unfold Bit <;> decide +kernel

theorem graph_table : ∀ t : Port,
    (∑ a : Bit, ∑ b : Bit, signBit (t.1*(a*b)+t.2.1*a+t.2.2*b)) = 2*coeff t := by
  unfold Port Bit
  decide +kernel

/-- Low bit is the output. A coordinate projection separating all points
is a chart on an affine plane. -/
def chart (xs : List ℕ) (i j : ℕ) : Bool :=
  (xs.map (fun x => (x.testBit i,x.testBit j))).eraseDups.length == xs.length

def reductions (mask : ℕ) : Bool :=
  let xs := (List.range 8).filter fun i => mask.testBit i
  let yes := xs.filter fun i => i.testBit 0 == (i.testBit 1 && i.testBit 2)
  let ones := xs.filter fun i => i.testBit 0
  (xs.length == 8 ||
    ((yes.length ≤ 2 || yes.length == xs.length ||
      (xs.length == 4 && yes.length == 3 &&
        (chart xs 0 1 || chart xs 0 2 || chart xs 1 2))) &&
    (ones.isEmpty || ones.length == xs.length || !mask.testBit 0 ||
      (xs.length == 2 && ones.length == 1) ||
      (xs.length == 4 && ones.length == 2 && (chart xs 0 1 || chart xs 0 2)))))

theorem all_images :
    let flats := (List.range 256).filter affineMask
    flats.length = 51 ∧ flats.all reductions = true := by decide +kernel

theorem line_return : ∀ a b l : Bit,
    coeff (l,a*l,b*l) = unaryWeight 2 l * signBit (a*b*l) := by
  unfold Bit; decide +kernel

theorem plane_return : ∀ a b l c : Bit,
    coeff (l,c,a*l+b*c) = binaryWeight l c * signBit ((a+b)*c) ∧
    coeff (l,a*l+b*c,c) = binaryWeight l c * signBit ((a+b)*c) := by
  unfold Bit; decide +kernel

theorem fixed_return : ∀ a b : Bit, coeff (1,a,b) = signBit (a*b) ∧
    coeff (0,a,b) = if (a,b) = (0,0) then 2 else 0 := by
  unfold Bit; decide +kernel

end
end RhoFloor.Track114
