module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem arm0 : candidates5 (0, 1, 2, 3, 4) = 0 := by decide +kernel
theorem arm1 : candidates5 (0, 1, 3, 2, 4) = 0 := by decide +kernel
theorem arm2 : candidates5 (0, 1, 4, 2, 3) = 0 := by decide +kernel
theorem arm3 : candidates5 (0, 2, 1, 3, 4) = 0 := by decide +kernel
theorem arm4 : candidates5 (0, 2, 3, 1, 4) = 0 := by decide +kernel
theorem arm5 : candidates5 (0, 2, 4, 1, 3) = 0 := by decide +kernel
theorem arm6 : candidates5 (0, 3, 1, 2, 4) = 0 := by decide +kernel
theorem arm7 : candidates5 (0, 3, 2, 1, 4) = 0 := by decide +kernel
end RhoFloor.Track117
