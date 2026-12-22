import Census.Residues
open Census
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ∀ n : Nat, n ^ 3 % 3 = n % 3 := by
  intro n
  rw [Census.power_mod n 3 3]
  have case0 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have h := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases case0 with h0 | h0 | h0 <;> rw [h0] <;> decide
#print axioms censusProof
