import Census.Basic

/-! Repeating an existing letter preserves the action of the word. This
allows independent increases in the counts of letters in its support. -/
namespace Census.MapCost

private theorem repeat_step {n i : Nat} (hn : 1 < n) (hi : i < n) (k x : Nat) :
    run n (List.replicate (k+1) i) x = step n i x := by
  have moved : (i+1) % n ≠ i := by
    by_cases h : i+1 < n
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show i+1 = n by omega, Nat.mod_self]
      omega
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change run n (List.replicate (k+1) i) (step n i x) = _
    rw [ih]
    by_cases e : x = i
    · subst x
      simp [step, moved]
    · simp [step, e]

-- Insert the extra copies at the last occurrence of each letter.
private theorem add_copies {n : Nat} {u : List Nat} (hn : 1 < n)
    (valid : ∀ i ∈ u, i < n) (extra : Nat → Nat) :
    ∃ v : List Nat, (∀ i, i ∈ v ↔ i ∈ u) ∧ (∀ x, run n v x = run n u x) ∧
      ∀ i, v.count i = u.count i + (if i ∈ u then extra i else 0) := by
  induction u with
  | nil => exact ⟨[], fun _ => Iff.rfl, fun _ => rfl, by simp⟩
  | cons i u ih =>
    have hi := valid i (by simp)
    obtain ⟨v,mem,act,cnt⟩ := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))
    let d := if i ∈ u then 0 else extra i
    refine ⟨List.replicate (d+1) i ++ v, ?_, ?_, ?_⟩
    · intro j
      simp [List.mem_replicate, mem]
    · intro x
      rw [run, List.foldl_append]
      change run n v (run n (List.replicate (d+1) i) x) = run n u (step n i x)
      rw [repeat_step hn hi, act]
    · intro j
      rw [List.count_append, List.count_replicate, cnt, List.count_cons]
      by_cases h : i = j
      · subst j
        by_cases present : i ∈ u <;> simp [d, present] <;> omega
      · simp [h, Ne.symm h]

theorem inflate {n : Nat} {u : List Nat} (hn : 1 < n) (valid : ∀ i ∈ u, i < n)
    (wanted : Nat → Nat) (larger : ∀ i, i < n → u.count i ≤ wanted i)
    (support : ∀ i, i < n → (0 < wanted i ↔ i ∈ u)) :
    ∃ v : List Nat, (∀ i ∈ v, i < n) ∧ (∀ i, i ∈ v ↔ i ∈ u) ∧
      (∀ x, run n v x = run n u x) ∧ ∀ i, i < n → v.count i = wanted i := by
  obtain ⟨v,mem,act,cnt⟩ := add_copies hn valid (fun i => wanted i - u.count i)
  refine ⟨v, fun i h => valid i ((mem i).mp h), mem, act, ?_⟩
  intro i hi
  rw [cnt]
  split
  · exact Nat.add_sub_of_le (larger i hi)
  next absent =>
    have := mt (support i hi).mp absent
    rw [List.count_eq_zero_of_not_mem absent]
    omega

private theorem perm_sum {u v : List Nat} (p : u.Perm v) : u.sum = v.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem weight_mono {u v : List Nat} (le : ∀ i, u.count i ≤ v.count i)
    (price : Nat → Nat) : (u.map price).sum ≤ (v.map price).sum := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons i u ih =>
    have pos := le i
    rw [List.count_cons_self] at pos
    have mem : i ∈ v := List.count_pos_iff.mp (by omega)
    have rem : ∀ j, u.count j ≤ (v.erase i).count j := by
      intro j
      by_cases h : i = j
      · subst j
        rw [List.count_erase_self]
        omega
      · rw [List.count_erase_of_ne (Ne.symm h)]
        simpa only [List.count_cons_of_ne h] using le j
    rw [perm_sum ((List.perm_cons_erase mem).map price)]
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih rem) _

theorem length_mono {u v : List Nat} (le : ∀ i, u.count i ≤ v.count i) :
    u.length ≤ v.length := by
  simpa only [List.map_const, List.sum_replicate_nat, Nat.mul_one] using
    weight_mono le (Function.const Nat 1)

end Census.MapCost
