module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem outside4 :
    ¬ HasCycle (outsideMask 0x5996) ∧ ¬ HasCycle (fun a b d c => outsideMask 0x5996 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0x5996 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

theorem outside5 :
    ¬ HasCycle (outsideMask 0xa996) ∧ ¬ HasCycle (fun a b d c => outsideMask 0xa996 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0xa996 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

end RhoFloor.Track117
