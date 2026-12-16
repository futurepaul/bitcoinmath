module
public import RhoFloor.Frontier.Track117ThetaE

@[expose] public section
namespace RhoFloor.Track117

theorem theta15 : excluded (0, 3, 4, 1, 2) := by unfold excluded; decide +kernel
theorem theta16 : excluded (0, 4, 1, 3, 2) := by unfold excluded; decide +kernel
theorem theta17 : excluded (0, 4, 3, 1, 2) := by unfold excluded; decide +kernel

end RhoFloor.Track117
