module
public import RhoFloor.Frontier.Track117ThetaI

@[expose] public section
namespace RhoFloor.Track117

theorem theta27 : excluded (0, 2, 3, 1, 4) := by unfold excluded; decide +kernel
theorem theta28 : excluded (0, 3, 1, 2, 4) := by unfold excluded; decide +kernel
theorem theta29 : excluded (0, 3, 2, 1, 4) := by unfold excluded; decide +kernel

end RhoFloor.Track117
