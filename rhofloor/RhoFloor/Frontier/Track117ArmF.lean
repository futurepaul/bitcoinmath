module
public import RhoFloor.Frontier.Track117ArmE

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm28 : candidates5 (3, 1, 4, 0, 2) = 0 := by decide +kernel
theorem arm29 : candidates5 (3, 2, 4, 0, 1) &&& (full 24 ^^^ classified (3, 2, 4, 0, 1)) = 0 := by decide +kernel

end RhoFloor.Track117
