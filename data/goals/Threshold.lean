import Census.Questions
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof : ¬ (UniversalLength 17 12 203) :=
  fun h => (by decide : ¬ 17 * 12 ≤ 203) ((p5 (n := 17) (r := 12) (m := 203) (by decide) (by decide)).mp h)
#print axioms censusProof
