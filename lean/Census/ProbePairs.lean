import Census.Probes

namespace Census.Probe

/-- Every period through one third of the rank has consecutive multiples
among the required probes, even after removing a safe probe. -/
theorem pair_probes {r q h : Nat} {cap : Nat → Nat} (rich : Rich r cap)
    (safe : Safe r h) (hq : 0 < q) (small : 3*q ≤ r) :
    ∃ k, k ∈ (required r cap).erase h ∧ k+q ∈ (required r cap).erase h ∧ q ∣ k := by
  have keep : ∀ k, r < 2*k → k ≤ r → k ≠ h → k ∈ (required r cap).erase h := by
    intro k lo hi ne
    exact (List.mem_erase_of_ne ne).mpr
      (mem_required.mpr ⟨hi, .inl ⟨lo, rich k lo hi⟩⟩)
  suffices pair : ∃ k, r < 2*k ∧ k+q ≤ r ∧ k ≠ h ∧ k+q ≠ h ∧ q ∣ k by
    obtain ⟨k, lo, hi, ne, ne', dvd⟩ := pair
    exact ⟨k, keep k lo (by omega) ne, keep (k+q) (by omega) hi ne', dvd⟩
  obtain ⟨_, _, h₂, h₃, h₅⟩ := safe
  by_cases lt4 : r < 4*q
  · exact ⟨2*q, by omega, by omega, by omega, by omega, Nat.dvd_mul_left q 2⟩
  by_cases lt6 : r < 6*q
  · exact ⟨3*q, by omega, by omega, by omega, by omega, Nat.dvd_mul_left q 3⟩
  by_cases lt7 : r < 7*q
  · exact ⟨4*q, by omega, by omega, by omega, by omega, Nat.dvd_mul_left q 4⟩
  -- The last four multiples all lie in the upper half. One of the two
  -- disjoint pairs avoids the erased probe, whatever its value.
  have hm : 7 ≤ r/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hm
  have decomp := Nat.div_add_mod r q
  rw [hj, Nat.mul_add, Nat.mul_comm q 7] at decomp
  have rem := Nat.mod_lt r hq
  by_cases low : h < 6*q + q*j
  · exact ⟨6*q + q*j, by omega, by omega, by omega, by omega,
      Nat.dvd_add (Nat.dvd_mul_left q 6) (Nat.dvd_mul_right q j)⟩
  · exact ⟨4*q + q*j, by omega, by omega, by omega, by omega,
      Nat.dvd_add (Nat.dvd_mul_left q 4) (Nat.dvd_mul_right q j)⟩

end Census.Probe
