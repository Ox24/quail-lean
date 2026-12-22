import Census.Orbits

/-!
In one observation class, a block already known to contain at least two
source labels is mixed. A pure block has one label. The list records one
entry for each pure block, including repeated labels.

`Real m xs d r` describes a possible coarsening of `m` mixed blocks and
the pure blocks in `xs` to `d` blocks, of which exactly `r` are mixed.
-/
namespace Census

inductive Real : Nat → List Nat → Nat → Nat → Prop where
  | done {m : Nat} {xs : List Nat} : Real m xs (m + xs.length) m
  | reorder {m d r : Nat} {xs ys : List Nat} :
      xs.Perm ys → Real m ys d r → Real m xs d r
  | mix {m d r a b : Nat} {xs : List Nat} :
      a ≠ b → Real (m+1) xs d r → Real m (a :: b :: xs) d r
  | same {m d r a : Nat} {xs : List Nat} :
      Real m (a :: xs) d r → Real m (a :: a :: xs) d r
  | eat {m d r a : Nat} {xs : List Nat} :
      Real (m+1) xs d r → Real (m+1) (a :: xs) d r
  | join {m d r : Nat} {xs : List Nat} :
      Real (m+1) xs d r → Real (m+2) xs d r

def CellBounds (m : Nat) (xs : List Nat) (d r : Nat) : Prop :=
  (r = 0 ∧ m = 0 ∧ d ≤ xs.length ∧
    ∃ ys : List Nat, ys.length ≤ d ∧ ∀ x, x ∈ xs → x ∈ ys) ∨
  (0 < r ∧ r ≤ d ∧ d ≤ r + xs.length ∧ d+r ≤ 2*m + xs.length ∧
    ∀ a, r + xs.count a ≤ m + xs.length)

variable {m d r : Nat} {xs : List Nat}

/-- Every allowed merger preserves the constraints on the final counts. -/
theorem Real.bounds (h : Real m xs d r) : CellBounds m xs d r := by
  induction h with
  | @done m xs =>
    by_cases hz : m = 0
    · exact .inl ⟨hz, hz, by omega, xs, by omega, fun _ h => h⟩
    · refine .inr ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro a
      exact Nat.add_le_add_left List.count_le_length m
  | @reorder m d r xs ys hp _ ih =>
    rw [CellBounds, hp.length_eq]
    rcases ih with ⟨hr, hm, hd, zs, hl, hs⟩ | ⟨hr, hd, hu, ht, hc⟩
    · exact .inl ⟨hr, hm, hd, zs, hl, fun x hx => hs x (hp.mem_iff.mp hx)⟩
    · exact .inr ⟨hr, hd, hu, ht, fun a => by rw [hp.count_eq]; exact hc a⟩
  | @mix m d r a b xs hab _ ih =>
    rcases ih with ⟨_, hm, _⟩ | ⟨hr, hd, hu, ht, hc⟩
    · omega
    right
    simp only [List.length_cons]
    refine ⟨hr, hd, by omega, by omega, ?_⟩
    intro i
    have := hc i
    simp only [List.count_cons, beq_iff_eq]
    split <;> split <;> omega
  | @same m d r a xs _ ih =>
    rcases ih with ⟨hr, hm, hd, ys, hl, hs⟩ | ⟨hr, hd, hu, ht, hc⟩
    · refine .inl ⟨hr, hm, Nat.le_succ_of_le hd, ys, hl, ?_⟩
      intro x hx
      exact hs x (by simpa [or_assoc] using hx)
    · right
      rw [List.length_cons]
      refine ⟨hr, hd, by omega, by omega, ?_⟩
      intro i
      have := hc i
      rw [List.count_cons]
      split <;> omega
  | @eat m d r a xs _ ih =>
    rcases ih with ⟨_, hm, _⟩ | ⟨hr, hd, hu, ht, hc⟩
    · omega
    right
    rw [List.length_cons]
    refine ⟨hr, hd, by omega, by omega, ?_⟩
    intro i
    have := hc i
    rw [List.count_cons]
    split <;> omega
  | @join m d r xs _ ih =>
    rcases ih with ⟨_, hm, _⟩ | ⟨hr, hd, hu, ht, hc⟩
    · omega
    refine .inr ⟨hr, hd, hu, by omega, ?_⟩
    intro i
    have := hc i
    omega

private theorem find_duplicate (h : ¬xs.Nodup) :
    ∃ a ys, xs.Perm (a :: a :: ys) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · exact ⟨a, xs.erase a, (List.perm_cons_erase ha).cons a⟩
    obtain ⟨b, ys, hp⟩ := ih (fun hx => h (List.nodup_cons.mpr ⟨ha, hx⟩))
    exact ⟨b, a :: ys, (hp.cons a).trans
      ((List.Perm.swap b a (b :: ys)).trans ((List.Perm.swap b a ys).cons b))⟩

/-- Without a mixed block, remove repeated labels until the desired size. -/
private theorem pure_build {xs : List Nat} (hd : d ≤ xs.length) (ys : List Nat) (hl : ys.length ≤ d)
    (hs : ∀ x, x ∈ xs → x ∈ ys) : Real 0 xs d 0 := by
  by_cases e : d = xs.length
  · rw [e, ← Nat.zero_add xs.length]
    exact .done
  have dup : ¬xs.Nodup := by
    intro hn
    have := size_mono hn hs
    omega
  obtain ⟨a, zs, hp⟩ := find_duplicate dup
  have hpLen := hp.length_eq
  simp only [List.length_cons] at hpLen
  refine .reorder hp (.same (pure_build (xs := a :: zs) ?_ ys hl ?_))
  · rw [List.length_cons]
    omega
  · intro x hx
    exact hs x (hp.mem_iff.mpr (List.mem_cons_of_mem _ hx))
termination_by xs.length
decreasing_by simp only [List.length_cons] at *; omega

/-- If enough mixed blocks exist already, merge excess mixed blocks and
absorb as many pure blocks as necessary into one remaining mixed block. -/
private theorem enough_mixed (hr : 0 < r) (hm : r ≤ m) (hd : r ≤ d)
    (hu : d ≤ r + xs.length) : Real m xs d r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    induction xs with
    | nil =>
      rw [show d = r+1 + ([] : List Nat).length by simp at hu ⊢; omega]
      exact .done
    | cons a xs ih =>
      by_cases e : d = r+1 + (a :: xs).length
      · rw [e]
        exact .done
      · simp only [List.length_cons] at e hu
        exact .eat (ih (by omega))
  | succ k ih =>
    rw [← Nat.add_assoc]
    cases he : r+k with
    | zero => omega
    | succ m =>
      rw [he] at ih
      exact .join ih

private theorem triple_count {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (xs : List Nat) : xs.count a + xs.count b + xs.count c ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    split <;> split <;> split <;> omega

private theorem prefer {P Q : Nat → Prop} (hp : ∃ a, P a) :
    ∃ a, P a ∧ ∀ i, P i → Q i → Q a := by
  by_cases h : ∃ a, P a ∧ Q a
  · obtain ⟨a, ha, hq⟩ := h
    exact ⟨a, ha, fun _ _ _ => hq⟩
  · obtain ⟨a, ha⟩ := hp
    exact ⟨a, ha, fun i hi hq => False.elim (h ⟨i, hi, hq⟩)⟩

/-- Making one new mixed block reduces the upper bound on the count of
each label by one. Choose a pair that includes every label at that bound.
Three distinct such labels would have total count greater than the list size. -/
private theorem choose_pair (hm : m < r) (ht : 2*r ≤ 2*m + xs.length)
    (hc : ∀ i, r + xs.count i ≤ m + xs.length) :
    ∃ a b ys, a ≠ b ∧ xs.Perm (a :: b :: ys) ∧
      ∀ i, r + xs.count i = m + xs.length → i = a ∨ i = b := by
  let sat := fun i => r + xs.count i = m + xs.length
  have hex : ∃ i, i ∈ xs := List.length_pos_iff_exists_mem.mp (by omega)
  obtain ⟨a, ha, haSat⟩ := prefer (Q := sat) hex
  have other : ∃ b, b ∈ xs ∧ a ≠ b := by
    apply Classical.byContradiction
    intro h
    have he : xs.count a = xs.length := List.count_eq_length.mpr (by
      intro b hb
      exact Classical.byContradiction (fun hne => h ⟨b, hb, hne⟩))
    have := hc a
    omega
  obtain ⟨b, ⟨hb, hab⟩, hbSat⟩ := prefer (Q := sat) other
  have hb' : b ∈ xs.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  refine ⟨a, b, _, hab, hp, ?_⟩
  intro i hi
  by_cases hai : a = i
  · exact .inl hai.symm
  by_cases hbi : b = i
  · exact .inr hbi.symm
  have him : i ∈ xs := List.count_pos_iff.mp (by omega)
  have hs₁ := haSat i him hi
  have hs₂ := hbSat i ⟨him, hai⟩ hi
  unfold sat at hs₁ hs₂
  have := triple_count hab hai hbi xs
  omega

private theorem mixed_build {m : Nat} {xs : List Nat} (hr : 0 < r)
    (hd : r ≤ d) (hu : d ≤ r + xs.length) (ht : d+r ≤ 2*m + xs.length)
    (hc : ∀ i, r + xs.count i ≤ m + xs.length) : Real m xs d r := by
  by_cases hm : r ≤ m
  · exact enough_mixed hr hm hd hu
  obtain ⟨a, b, ys, hab, hp, covered⟩ :=
    choose_pair (m := m) (r := r) (by omega) (by omega) hc
  have hpLen := hp.length_eq
  simp only [List.length_cons] at hpLen
  refine .reorder hp (.mix hab (mixed_build (m := m+1) (xs := ys) hr hd
    (by omega) (by omega) ?_))
  intro i
  have h := hc i
  by_cases hs : r + xs.count i = m + xs.length
  · rcases covered i hs with rfl | rfl
    · rw [hp.count_eq, List.count_cons_self, List.count_cons_of_ne hab.symm] at h
      omega
    · rw [hp.count_eq, List.count_cons_of_ne hab, List.count_cons_self] at h
      omega
  · have le : ys.count i ≤ xs.count i := by
      rw [hp.count_eq, List.count_cons, List.count_cons]
      omega
    omega
termination_by xs.length
decreasing_by simp only [List.length_cons] at *; omega

theorem CellBounds.real (h : CellBounds m xs d r) : Real m xs d r := by
  rcases h with ⟨rfl, rfl, hd, ys, hl, hs⟩ | ⟨hr, hd, hu, ht, hc⟩
  · exact pure_build hd ys hl hs
  · exact mixed_build hr hd hu ht hc

/-- The feasible pairs of total and mixed answer counts in a single cell. -/
theorem real_iff : Real m xs d r ↔ CellBounds m xs d r :=
  ⟨Real.bounds, CellBounds.real⟩

end Census
