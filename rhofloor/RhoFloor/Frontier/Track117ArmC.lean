module
public import RhoFloor.Frontier.Track117ArmB

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm16 : candidates5 (1, 2, 4, 0, 3) = 0 := by decide +kernel
theorem arm17 : candidates5 (1, 3, 2, 0, 4) = 0 := by decide +kernel
theorem arm18 : candidates5 (1, 3, 4, 0, 2) = 0 := by decide +kernel
theorem arm19 : candidates5 (1, 4, 2, 0, 3) = 0 := by decide +kernel
theorem arm20 : candidates5 (1, 4, 3, 0, 2) = 0 := by decide +kernel
theorem arm21 : candidates5 (2, 0, 3, 1, 4) = 0 := by decide +kernel
theorem arm22 : candidates5 (2, 0, 4, 1, 3) = 0 := by decide +kernel
theorem arm23 : candidates5 (2, 1, 3, 0, 4) = 0 := by decide +kernel
end RhoFloor.Track117
