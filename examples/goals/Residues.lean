import Std

def Target : Prop := ∀ n : Nat, n * (n + 1) * (n + 2) % 6 = 0
