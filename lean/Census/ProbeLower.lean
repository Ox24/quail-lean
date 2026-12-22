import Census.Probes

/-! A separating list can omit at most one required period. -/
namespace Census.Probe

private theorem only_double {i k : Nat} (hi : 0 < i) (hu : i < 3*k)
    (hne : i ≠ k) (hd : k ∣ i) : i = 2*k := by
  obtain ⟨d, he⟩ := hd
  have lt : d < 3 := by
    by_cases h : 3 ≤ d
    · have hmul := Nat.mul_le_mul_left k h
      rw [Nat.mul_comm k 3] at hmul
      omega
    · omega
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with h | h | h <;> rw [h] at he <;> omega

/- In the middle range, (2,k) and (1,2k) agree away from k. In the high
range, missing k leaves the profile (1,k) with all responses zero. -/
private theorem missed_zero {r k : Nat} {cap : Nat → Nat} {ks : List Nat}
    (regime : Rich r cap ∨ Sparse r cap) (splits : Separates r cap ks)
    (hk : k ∈ required r cap) (miss : k ∉ ks) :
    Admissible r cap 1 k ∧ ∀ i ∈ ks, returns 1 k i = 0 := by
  obtain ⟨hkr, high | middle⟩ := mem_required.mp hk
  · refine ⟨⟨by omega, by decide, by omega, high.2⟩, ?_⟩
    intro i hi
    obtain ⟨hp, hu⟩ := splits.1 i hi
    have hne : i ≠ k := fun he => miss (he ▸ hi)
    have hnd : ¬ k ∣ i := by
      intro hd
      have := only_double hp (by omega) hne hd
      omega
    exact if_neg hnd
  · obtain ⟨h2, h3, hc⟩ := middle
    have hp : 0 < k := by omega
    have hc' : 1 ≤ cap (2*k) := by
      rcases regime with rich | sparse
      · exact rich _ (by omega) h2
      · have := sparse k hp h2
        omega
    have a : Admissible r cap 2 k := ⟨hp, by decide, h2, hc⟩
    have b : Admissible r cap 1 (2*k) := ⟨by omega, by decide, by omega, hc'⟩
    have eq : ∀ i ∈ ks, returns 2 k i = returns 1 (2*k) i := by
      intro i hi
      obtain ⟨hip, hir⟩ := splits.1 i hi
      have hne : i ≠ k := fun he => miss (he ▸ hi)
      unfold returns
      by_cases hd : k ∣ i
      · have hd' : 2*k ∣ i := (only_double hip (by omega) hne hd) ▸ Nat.dvd_refl _
        rw [if_pos hd, if_pos hd', Nat.one_mul]
      · have hd' : ¬ 2*k ∣ i := fun h => hd (Nat.dvd_trans (Nat.dvd_mul_left k 2) h)
        rw [if_neg hd, if_neg hd']
    have := (splits.2 _ _ _ _ a b eq).1
    omega

theorem probe_lower {r : Nat} {cap : Nat → Nat} {ks : List Nat}
    (rich_or_sparse : Rich r cap ∨ Sparse r cap) (splits : Separates r cap ks) :
    (required r cap).length - 1 ≤ ks.length := by
  by_cases hm : ∃ k ∈ required r cap, k ∉ ks
  · obtain ⟨k, hk, miss⟩ := hm
    obtain ⟨ak, zk⟩ := missed_zero rich_or_sparse splits hk miss
    have sub (j : Nat) (hj : j ∈ required r cap) : j ∈ k :: ks := by
      by_cases hmj : j ∈ ks
      · exact List.mem_cons_of_mem k hmj
      obtain ⟨aj, zj⟩ := missed_zero rich_or_sparse splits hj hmj
      have he := (splits.2 _ _ _ _ aj ak (fun i hi => (zj i hi).trans (zk i hi).symm)).2
      exact List.mem_cons.mpr (Or.inl he)
    have hlen := size_mono (required_nodup r cap) sub
    rw [List.length_cons] at hlen
    omega
  · have sub (j : Nat) (hj : j ∈ required r cap) : j ∈ ks := by
      by_cases h : j ∈ ks
      · exact h
      · exact False.elim (hm ⟨j, hj, h⟩)
    have hlen := size_mono (required_nodup r cap) sub
    omega

end Census.Probe
