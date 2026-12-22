import Std
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ¬ (∀ n : Nat, n * n = n) := by
  intro h
  have bad := h 2
  exact (by decide : ¬ ((2 * 2) = 2)) bad
#print axioms censusProof
