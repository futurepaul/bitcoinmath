module
public import RhoFloor.Frontier.Track117Theta

@[expose] public section
namespace RhoFloor.Track117

theorem theta0 : excluded (1, 2, 3, 4, 0) := by unfold excluded; decide +kernel
theorem theta1 : excluded (1, 2, 4, 3, 0) := by unfold excluded; decide +kernel
theorem theta2 : excluded (1, 3, 2, 4, 0) := by unfold excluded; decide +kernel

end RhoFloor.Track117
