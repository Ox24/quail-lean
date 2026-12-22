import Census.Receipt
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ∃ w, Optimal 4 2 1 1 w :=
  ⟨[0, 1, 3, 2, 0, 3], verify_optimal (by decide) (by decide)⟩
#print axioms censusProof
