import Census.Directed
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem censusProof : ¬ (∃ w k, Directed.Optimum [(0,1),(1,2),(2,3)] [3,0,3,3] w k) :=
  Directed.exclude (by decide) [[1, 0, 0, 4], [1, 0, 4, 4], [1, 4, 4, 4]] (by decide +kernel)
#print axioms censusProof
