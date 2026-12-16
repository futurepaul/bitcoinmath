module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem outside6 :
    ¬ HasCycle (outsideMask 0x5669) ∧ ¬ HasCycle (fun a b d c => outsideMask 0x5669 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0x5669 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

theorem outside7 :
    ¬ HasCycle (outsideMask 0xa669) ∧ ¬ HasCycle (fun a b d c => outsideMask 0xa669 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0xa669 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

end RhoFloor.Track117
