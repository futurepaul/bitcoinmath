module
public import RhoFloor.Frontier.Track117ThetaF

@[expose] public section
namespace RhoFloor.Track117

theorem theta18 : excluded (0, 1, 2, 4, 3) := by unfold excluded; decide +kernel
theorem theta19 : excluded (0, 1, 4, 2, 3) := by unfold excluded; decide +kernel
theorem theta20 : excluded (0, 2, 1, 4, 3) := by unfold excluded; decide +kernel

end RhoFloor.Track117
