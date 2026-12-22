import Std
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ∃ x y : Nat, 17 * x + 23 * y = 125 :=
  ⟨6, 1, by decide⟩
#print axioms censusProof
