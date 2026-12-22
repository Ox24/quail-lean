import Std

/-! Used by the small residue-plan generator. -/
namespace Census

theorem power_mod (x k m : Nat) :
    x ^ k % m = (x % m) ^ k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod,ih,
      Nat.mul_mod ((x%m)^k) (x%m) m,Nat.mod_mod]

end Census
