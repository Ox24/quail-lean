import Census.MapCost
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ∃ w, MapCost.Best [2, 1, 2] false w :=
  ⟨[2, 1, 0, 2, 1, 0], MapCost.verify_map (xs := [1, 2]) (by decide)⟩
#print axioms censusProof
