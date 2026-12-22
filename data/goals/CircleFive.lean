import Census.TourReceipt
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ∃ w, Tournament.Routes [4, 1, 1, 4, 4] w :=
  ⟨[(4, 0), (3, 0), (2, 4), (0, 2), (4, 1), (2, 4)], Tournament.verify_route (by decide)⟩
#print axioms censusProof
