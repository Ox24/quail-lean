import Census.Residues
open Census
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem censusProof : ∀ n : Nat, n * (n + 1) * (n + 2) % 6 = 0 := by
  intro n
  rw [Nat.mul_mod (n * (n + 1)) (n + 2) 6, Nat.mul_mod n (n + 1) 6, Nat.add_mod n 1 6, Nat.add_mod n 2 6]
  have case0 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    have h := Nat.mod_lt n (by decide : 0 < 6)
    omega
  rcases case0 with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
#print axioms censusProof
