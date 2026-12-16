module
public import RhoFloor.Frontier.Track120Arms

@[expose] public section
namespace RhoFloor.Track120

theorem chain10 : chains false (0, 4, 2, 1, 3) = 0 := by decide +kernel
theorem chain21 : chains false (2, 0, 3, 1, 4) = 0 := by decide +kernel
theorem chain22 : chains false (2, 0, 4, 1, 3) = 0 := by decide +kernel
theorem chain25 : chains false (2, 3, 4, 0, 1) = 0 := by decide +kernel

end RhoFloor.Track120
