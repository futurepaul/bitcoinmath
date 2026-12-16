module
public import RhoFloor.Frontier.Track117ThetaA

@[expose] public section
namespace RhoFloor.Track117

theorem theta3 : excluded (1, 3, 4, 2, 0) := by unfold excluded; decide +kernel
theorem theta4 : excluded (1, 4, 2, 3, 0) := by unfold excluded; decide +kernel
theorem theta5 : excluded (1, 4, 3, 2, 0) := by unfold excluded; decide +kernel

end RhoFloor.Track117
