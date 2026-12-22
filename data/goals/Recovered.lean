import Std
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ∃ x : Nat, x * x = 2401 :=
  ⟨49, by decide⟩
#print axioms censusProof
