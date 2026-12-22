import Std
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ∀ x : Nat, ∃ y : Nat, y = 2 * x ∧ x ≤ y := by
  intros
  simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] <;> omega
#print axioms censusProof
