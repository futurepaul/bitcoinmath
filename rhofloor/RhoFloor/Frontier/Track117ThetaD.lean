module
public import RhoFloor.Frontier.Track117ThetaC

@[expose] public section
namespace RhoFloor.Track117

theorem theta9 : excluded (0, 3, 4, 2, 1) := by unfold excluded; decide +kernel
theorem theta10 : excluded (0, 4, 2, 3, 1) := by unfold excluded; decide +kernel
theorem theta11 : excluded (0, 4, 3, 2, 1) := by unfold excluded; decide +kernel

end RhoFloor.Track117
