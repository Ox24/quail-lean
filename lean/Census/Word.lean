import Census.Basic

/-! A descending prefix and an ascending suffix realize a cut on the first
`r` states. Repeating the full block then rotates these states. -/
namespace Census

private theorem run_append (n : Nat) (u v : List Nat) (x : Nat) :
    run n (u ++ v) x = run n v (run n u x) := by
  simp [run, List.foldl_append]

private theorem descend {n h : Nat} (hh : h < n) (x : Nat) :
    run n (List.range h).reverse x = if x < h then x + 1 else x := by
  induction h generalizing x with
  | zero => simp [run]
  | succ h ih =>
    rw [List.range_succ, List.reverse_append]
    change run n (List.range h).reverse (step n h x) = _
    rw [ih (by omega)]
    by_cases e : x = h
    · subst x
      simp [step, Nat.mod_eq_of_lt hh]
    · simp only [step, if_neg e]
      split <;> split <;> omega

private theorem ascend {n r k x : Nat} (he : r + k = n) (hx : x < n) :
    run n (List.range' r k) x = if x < r then x else 0 := by
  induction k generalizing r x with
  | zero =>
    rw [if_pos (show x < r by omega)]
    rfl
  | succ k ih =>
    rw [List.range'_succ]
    change run n (List.range' (r+1) k) (step n r x) = _
    rw [ih (r := r+1) (x := step n r x) (by omega) (run_lt [r] hx)]
    by_cases e : x = r
    · subst x
      simp only [step, if_pos rfl, Nat.lt_irrefl, if_false]
      by_cases h : r+1 < n
      · simp [Nat.mod_eq_of_lt h]
      · rw [show r+1 = n by omega, Nat.mod_self]
        simp
    · simp only [step, if_neg e]
      split <;> split <;> omega

def block (n r h : Nat) : List Nat :=
  (List.range h).reverse ++ List.range' r (n-r)

private theorem block_mem {n r h i : Nat} (hn : r < n) :
    i ∈ block n r h ↔ i < h ∨ r ≤ i ∧ i < n := by
  simp only [block, List.mem_append, List.mem_reverse, List.mem_range,
    List.mem_range', Nat.one_mul]
  constructor
  · rintro (hi | ⟨j, hj, he⟩) <;> omega
  · rintro (hi | ⟨hl, hu⟩)
    · exact .inl hi
    · exact .inr ⟨i-r, by omega, by omega⟩

private theorem block_length (n r h : Nat) :
    (block n r h).length = h + (n-r) := by
  simp [block]

private theorem block_run {n r h x : Nat} (hn : r < n) (hle : h ≤ r) (hx : x < n) :
    run n (block n r h) x = if x < r then (x + (if x < h then 1 else 0)) % r else 0 := by
  unfold block
  rw [run_append, ascend (by omega) (run_lt _ hx), descend (by omega)]
  by_cases hh : x < h
  · rw [if_pos hh, if_pos (show x < r by omega), if_pos hh]
    by_cases hs : x+1 < r
    · rw [if_pos hs, Nat.mod_eq_of_lt hs]
    · rw [if_neg hs, show x+1 = r by omega, Nat.mod_self]
  · rw [if_neg hh, if_neg hh, Nat.add_zero]
    split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · rfl

private theorem block_onto {n r h : Nat} (hn : r < n) (hle : h ≤ r)
    {y : Nat} (hy : y < r) : ∃ x, x < n ∧ run n (block n r h) x = y := by
  by_cases hz : y = 0
  · exact ⟨r, hn, by simp [block_run hn hle hn, hz]⟩
  by_cases hh : y ≤ h
  · have hx : y-1 < n := by omega
    refine ⟨y-1, hx, ?_⟩
    rw [block_run hn hle hx, if_pos (show y-1 < r by omega),
      if_pos (show y-1 < h by omega), show y-1+1 = y by omega, Nat.mod_eq_of_lt hy]
  · have hx : y < n := by omega
    exact ⟨y, hx, by simp [block_run hn hle hx, hy, show ¬ y < h by omega, Nat.mod_eq_of_lt hy]⟩

def turns (n r : Nat) : Nat → List Nat
  | 0 => []
  | c+1 => turns n r c ++ block n r r

private theorem turns_mem {n r c i : Nat} (hn : r < n) :
    i ∈ turns n r c ↔ 0 < c ∧ i < n := by
  induction c with
  | zero => simp [turns]
  | succ c ih =>
    rw [turns, List.mem_append, ih, block_mem hn]
    omega

private theorem turns_length {n r : Nat} (hn : r < n) (c : Nat) :
    (turns n r c).length = n*c := by
  induction c with
  | zero => simp [turns]
  | succ c ih =>
    rw [turns, List.length_append, ih, block_length, Nat.mul_succ]
    omega

private theorem turns_run {n r x : Nat} (hn : r < n) (hx : x < r) (c : Nat) :
    run n (turns n r c) x = (x+c) % r := by
  induction c with
  | zero => simp [turns, run, Nat.mod_eq_of_lt hx]
  | succ c ih =>
    have hb : (x+c) % r < r := Nat.mod_lt _ (by omega)
    rw [turns, run_append, ih, block_run hn (Nat.le_refl r) (Nat.lt_trans hb hn),
      if_pos hb, if_pos hb, Nat.mod_add_mod, Nat.add_assoc]

private theorem turns_onto {n r c y : Nat} (hn : r < n) (hc : c < r) (hy : y < r) :
    ∃ z, z < r ∧ run n (turns n r c) z = y := by
  by_cases h : c ≤ y
  · have hz : y-c < r := by omega
    refine ⟨y-c, hz, ?_⟩
    rw [turns_run hn hz, Nat.sub_add_cancel h, Nat.mod_eq_of_lt hy]
  · have hz : y+r-c < r := by omega
    refine ⟨y+r-c, hz, ?_⟩
    rw [turns_run hn hz, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hy]

def word (n r c h : Nat) := block n r h ++ turns n r c

/-- The first block has length `h + (n-r)`. Each subsequent rotation costs `n` letters. -/
theorem word_spec {n r c h : Nat} (hr : 0 < r) (hn : r < n) (hc : c < r)
    (hle : h ≤ r) (hfull : 0 < c ∨ h = r) :
    let w := word n r c h
    Full n w ∧ w.length = h + (n-r) + n*c ∧ Rank n (run n w) r ∧
      (∀ x, x < n → run n w x < r) ∧ ∀ x, x < r → run n w x = cut r c h x := by
  dsimp only [word]
  have bound : ∀ x, x < n → run n (block n r h ++ turns n r c) x < r := by
    intro x hx
    have hb : run n (block n r h) x < r := by
      rw [block_run hn hle hx]
      split
      · exact Nat.mod_lt _ hr
      · exact hr
    rw [run_append, turns_run hn hb]
    exact Nat.mod_lt _ hr
  refine ⟨?_, ?_, ?_, bound, ?_⟩
  · intro i
    rw [List.mem_append, block_mem hn, turns_mem hn]
    omega
  · rw [List.length_append, block_length, turns_length hn]
  · refine ⟨List.range r, List.nodup_range, List.length_range, ?_⟩
    intro y
    rw [List.mem_range]
    constructor
    · intro hy
      obtain ⟨z, hz, hz'⟩ := turns_onto hn hc hy
      obtain ⟨x, hx, hx'⟩ := block_onto hn hle hz
      exact ⟨x, hx, by rw [run_append, hx', hz']⟩
    · rintro ⟨x, hx, rfl⟩
      exact bound x hx
  · intro x hx
    have hb := Nat.mod_lt (x + (if x < h then 1 else 0)) hr
    rw [run_append, block_run hn hle (Nat.lt_trans hx hn), if_pos hx, turns_run hn hb,
      Nat.mod_add_mod, Nat.add_right_comm]
    rfl

private theorem step_twice (n i x : Nat) : step n i (step n i x) = step n i x := by
  by_cases e : x = i
  · subst x
    by_cases h : (i+1) % n = i <;> simp [step, h]
  · simp [step, e]

/-- Any full word over a nonempty alphabet can be extended one letter at a time
by duplicating its first letter, preserving the transformation. -/
theorem pad {n t : Nat} {w : List Nat} (hn : 0 < n) (hw : Full n w) (ht : w.length ≤ t) :
    ∃ v, Full n v ∧ v.length = t ∧ run n v = run n w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact ⟨w, hw, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, hl, he⟩ := ih
    cases v with
    | nil => exact False.elim (List.not_mem_nil ((hv 0).mpr hn))
    | cons i u =>
      refine ⟨i :: i :: u, ?_, ?_, ?_⟩
      · intro j
        rw [← hv j]
        simp [or_assoc]
      · simp only [List.length_cons] at hl ⊢
        omega
      · rw [← he]
        funext x
        change run n u (step n i (step n i x)) = run n u (step n i x)
        rw [step_twice]

end Census
