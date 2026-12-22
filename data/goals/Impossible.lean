import Std
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ¬ (∃ x y : Nat, 17 * x + 23 * y = 123) := by
  intro h
  omega
#print axioms censusProof
