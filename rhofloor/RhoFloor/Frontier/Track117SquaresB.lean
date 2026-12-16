module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem outside2 :
    ¬ HasCycle (outsideMask 0x3669) ∧ ¬ HasCycle (fun a b d c => outsideMask 0x3669 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0x3669 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

theorem outside3 :
    ¬ HasCycle (outsideMask 0xc669) ∧ ¬ HasCycle (fun a b d c => outsideMask 0xc669 a b c d) ∧
    ¬ HasCycle (fun a c b d => outsideMask 0xc669 a b c d) :=
  ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

end RhoFloor.Track117
