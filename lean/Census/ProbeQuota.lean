import Census.Probes

namespace Census.Probe

theorem quota_shape {n r m : Nat} (hr : r < n) :
    Rich r (quota n r m) ∨ Sparse r (quota n r m) := by
  by_cases budget : (n-r) + 2*r ≤ m
  · left
    intro k high le
    have hk : 0 < k := by omega
    have div : r/k = 1 := Nat.div_eq_of_lt_le (by simpa) high
    have split := Nat.div_add_mod r k
    rw [div, Nat.mul_one] at split
    apply (quota_iff hr (by decide : 0 < 1) hk).mpr
    refine ⟨by simpa, ?_⟩
    simp only [optimum, div, Nat.one_mul, Nat.mul_one]
    omega
  · right
    intro k hk low
    have div : 2 ≤ r/k := (Nat.le_div_iff_mul_le hk).mpr low
    -- Both group sizes are at least two, so the sum of squares is at least 2*r.
    have total : (k-r%k)*(r/k) + r%k*(r/k+1) = r := by
      rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_mul,
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt r hk)), Nat.div_add_mod]
    have first := Nat.mul_le_mul_left ((k-r%k)*(r/k)) div
    have second := Nat.mul_le_mul_left (r%k*(r/k+1)) (show 2 ≤ r/k+1 by omega)
    have impossible : ¬ 1 ≤ quota n r m k := by
      intro h
      have cost := ((quota_iff hr (by decide : 0 < 1) hk).mp h).2
      rw [optimum, Nat.one_mul] at cost
      omega
    omega

end Census.Probe
