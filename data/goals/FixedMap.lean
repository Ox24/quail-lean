import Census.MapCost
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ∃ w, MapCost.Best [1, 1, 2, 3] true w :=
  ⟨[0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0], MapCost.verify_map (xs := [0, 2, 3]) (by decide)⟩
#print axioms censusProof
