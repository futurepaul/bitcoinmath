module
public import RhoFloor.Frontier.Track117ArmA

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm8 : candidates5 (0, 3, 4, 1, 2) = 0 := by decide +kernel
theorem arm9 : candidates5 (0, 4, 1, 2, 3) = 0 := by decide +kernel
theorem arm10 : candidates5 (0, 4, 2, 1, 3) = 0 := by decide +kernel
theorem arm11 : candidates5 (0, 4, 3, 1, 2) = 0 := by decide +kernel
theorem arm12 : candidates5 (1, 0, 2, 3, 4) = 0 := by decide +kernel
theorem arm13 : candidates5 (1, 0, 3, 2, 4) = 0 := by decide +kernel
theorem arm14 : candidates5 (1, 0, 4, 2, 3) = 0 := by decide +kernel
theorem arm15 : candidates5 (1, 2, 3, 0, 4) = 0 := by decide +kernel
end RhoFloor.Track117
