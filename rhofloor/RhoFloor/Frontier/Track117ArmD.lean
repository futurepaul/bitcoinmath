module
public import RhoFloor.Frontier.Track117ArmC

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm24 : candidates5 (2, 1, 4, 0, 3) = 0 := by decide +kernel
theorem arm25 : candidates5 (2, 3, 4, 0, 1) &&& (full 24 ^^^ classified (2, 3, 4, 0, 1)) = 0 := by decide +kernel

end RhoFloor.Track117
