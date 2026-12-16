module
public import RhoFloor.Frontier.Track117ArmD

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm26 : candidates5 (2, 4, 3, 0, 1) &&& (full 24 ^^^ classified (2, 4, 3, 0, 1)) = 0 := by decide +kernel
theorem arm27 : candidates5 (3, 0, 4, 1, 2) = 0 := by decide +kernel

end RhoFloor.Track117
