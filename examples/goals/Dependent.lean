import Std

def Target : Prop := ∀ x : Nat, ∃ y : Nat, y = 2 * x ∧ x ≤ y
