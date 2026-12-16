module
public import RhoFloor.Frontier.Track120Arms

@[expose] public section
namespace RhoFloor.Track120

theorem chain0 : chains false (0, 1, 2, 3, 4) = 0 := by decide +kernel
theorem chain2 : chains false (0, 1, 4, 2, 3) = 0 := by decide +kernel
theorem chain3 : chains false (0, 2, 1, 3, 4) = 0 := by decide +kernel
theorem chain4 : chains false (0, 2, 3, 1, 4) = 0 := by decide +kernel
theorem chain5 : chains false (0, 2, 4, 1, 3) = 0 := by decide +kernel

end RhoFloor.Track120
