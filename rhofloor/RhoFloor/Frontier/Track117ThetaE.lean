module
public import RhoFloor.Frontier.Track117ThetaD

@[expose] public section
namespace RhoFloor.Track117

theorem theta12 : excluded (0, 1, 3, 4, 2) := by unfold excluded; decide +kernel
theorem theta13 : excluded (0, 1, 4, 3, 2) := by unfold excluded; decide +kernel
theorem theta14 : excluded (0, 3, 1, 4, 2) := by unfold excluded; decide +kernel

end RhoFloor.Track117
