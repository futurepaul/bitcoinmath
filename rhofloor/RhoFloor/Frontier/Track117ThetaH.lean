module
public import RhoFloor.Frontier.Track117ThetaG

@[expose] public section
namespace RhoFloor.Track117

theorem theta21 : excluded (0, 2, 4, 1, 3) := by unfold excluded; decide +kernel
theorem theta22 : excluded (0, 4, 1, 2, 3) := by unfold excluded; decide +kernel
theorem theta23 : excluded (0, 4, 2, 1, 3) := by unfold excluded; decide +kernel

end RhoFloor.Track117
