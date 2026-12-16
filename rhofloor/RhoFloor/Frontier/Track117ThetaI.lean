module
public import RhoFloor.Frontier.Track117ThetaH

@[expose] public section
namespace RhoFloor.Track117

theorem theta24 : excluded (0, 1, 2, 3, 4) := by unfold excluded; decide +kernel
theorem theta25 : excluded (0, 1, 3, 2, 4) := by unfold excluded; decide +kernel
theorem theta26 : excluded (0, 2, 1, 3, 4) := by unfold excluded; decide +kernel

end RhoFloor.Track117
