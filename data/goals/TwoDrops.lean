import Census.MapReject
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ¬ (∃ w, MapCost.Best [0, 2, 1, 1] false w) :=
  MapCost.disprove (i := 1) (j := 3) (by decide)
#print axioms censusProof
