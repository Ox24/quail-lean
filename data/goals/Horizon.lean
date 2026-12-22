import Census.Continuation
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : Tournament.Continuation.SharpHorizon :=
  Tournament.Continuation.sharp (Tournament.of_routes [(1, 2), (0, 1), (1, 3), (2, 0)]
    [(1, 2), (0, 1), (2, 3), (1, 2)]
    [(1, 2), (0, 1), (1, 3), (2, 4)] (by decide) (by decide) (by decide))
#print axioms censusProof
