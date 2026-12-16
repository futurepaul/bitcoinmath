module
public import RhoFloor.Frontier.Track117ThetaB

@[expose] public section
namespace RhoFloor.Track117

theorem theta6 : excluded (0, 2, 3, 4, 1) := by unfold excluded; decide +kernel
theorem theta7 : excluded (0, 2, 4, 3, 1) := by unfold excluded; decide +kernel
theorem theta8 : excluded (0, 3, 2, 4, 1) := by unfold excluded; decide +kernel

end RhoFloor.Track117
