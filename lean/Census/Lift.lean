import Census.Lower

/-! Equivalent words with a nonconstant action differ by a common number of laps.
Two inputs with different outputs determine the same relative displacement in
either word. A third input resolves the case of two equal outputs. -/
namespace Census.MapCost

def lift (n : Nat) (w : List Nat) (x : Nat) := x + moves n w (x%n)

def Same (n : Nat) (u v : List Nat) : Prop :=
  ∀ i, i < n → run n u i = run n v i

def Varied (n : Nat) (u : List Nat) : Prop :=
  ∃ i j, i < n ∧ j < n ∧ run n u i ≠ run n u j

theorem moves_pos_iff {n i : Nat} {w : List Nat} : 0 < moves n w i ↔ i ∈ w := by
  refine ⟨?_, moves_pos⟩
  induction w with
  | nil => simp [moves]
  | cons j w ih =>
    by_cases h : i = j
    · simp [h]
    · simp only [moves, step, if_neg h, Nat.zero_add]
      exact fun hp => List.mem_cons_of_mem _ (ih hp)

theorem lift_cons (n a x : Nat) (w : List Nat) :
    lift n (a :: w) x = lift n w (if x%n = a then x+1 else x) := by
  by_cases h : x%n = a
  · simp only [lift, moves, step, if_pos h, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [lift, moves, step, if_neg h, Nat.zero_add]

theorem lift_mono (n : Nat) (w : List Nat) {i j : Nat} (h : i ≤ j) :
    lift n w i ≤ lift n w j := by
  induction w generalizing i j with
  | nil => simpa [lift, moves] using h
  | cons a w ih =>
    rw [lift_cons, lift_cons]
    apply ih
    by_cases he : i = j
    · subst j
      exact Nat.le_refl _
    · split <;> split <;> omega

theorem lift_period (n : Nat) (w : List Nat) (i : Nat) :
    lift n w (i+n) = lift n w i + n := by
  simp only [lift, Nat.add_mod_right]
  omega

variable {n : Nat} {u v : List Nat}

theorem lift_mod (hn : 0 < n) (w : List Nat) {i : Nat} (hi : i < n) :
    lift n w i % n = run n w i := by
  rw [lift, Nat.mod_eq_of_lt hi, run_eq_mod hn w hi]

private theorem near_le {x y : Nat} (h : x%n = y%n) (near : x < y+n) : x ≤ y := by
  have hx := Nat.mod_add_div x n
  have hy := Nat.mod_add_div y n
  by_cases le : x/n ≤ y/n
  · have := Nat.mul_le_mul_left n le
    omega
  · have := Nat.mul_le_mul_left n (show y/n + 1 ≤ x/n by omega)
    rw [Nat.mul_succ] at this
    omega

private theorem lift_gap (hn : 0 < n) (w : List Nat) {i j : Nat} (hi : i < n) (hj : j < n)
    (diff : run n w i ≠ run n w j) : lift n w j < lift n w i + n := by
  have bound := lift_mono n w (i := j) (j := i+n) (by omega)
  rw [lift_period] at bound
  apply Nat.lt_of_le_of_ne bound
  intro he
  apply diff
  rw [← lift_mod hn w hi, ← lift_mod hn w hj, he, Nat.add_mod_right]

private theorem ordered_shift (hn : 0 < n) (same : Same n u v) {i j : Nat}
    (hi : i < n) (hj : j < n) (le : i ≤ j) (diff : run n u i ≠ run n u j) :
    moves n u i + moves n v j = moves n v i + moves n u j := by
  have diff' : run n v i ≠ run n v j := by rw [← same i hi, ← same j hj]; exact diff
  have gu := lift_gap hn u hi hj diff
  have gv := lift_gap hn v hi hj diff'
  have mu := lift_mono n u le
  have mv := lift_mono n v le
  have hm : (lift n u i + lift n v j) % n = (lift n v i + lift n u j) % n := by
    rw [Nat.add_mod, Nat.add_mod (lift n v i), lift_mod hn u hi, lift_mod hn v hj,
      lift_mod hn v hi, lift_mod hn u hj, same i hi, same j hj]
  have eq := Nat.le_antisymm (near_le hm (by omega)) (near_le hm.symm (by omega))
  simp only [lift, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  omega

private theorem different_shift (hn : 0 < n) (same : Same n u v) {i j : Nat}
    (hi : i < n) (hj : j < n) (diff : run n u i ≠ run n u j) :
    moves n u i + moves n v j = moves n v i + moves n u j := by
  rcases Nat.le_total i j with le | le
  · exact ordered_shift hn same hi hj le diff
  · have := ordered_shift hn same hj hi le diff.symm
    omega

/-- The change in move count is independent of the chosen input. -/
theorem moves_shift (hn : 0 < n) (hu : Varied n u) (same : Same n u v)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    moves n u i + moves n v j = moves n v i + moves n u j := by
  by_cases he : run n u i = run n u j
  · obtain ⟨a, b, ha, hb, hab⟩ := hu
    have other : ∃ k, k < n ∧ run n u i ≠ run n u k := by
      by_cases h : run n u i = run n u a
      · exact ⟨b, hb, by rw [h]; exact hab⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨k, hk, diff⟩ := other
    have first := different_shift hn same hi hk diff
    have second := different_shift hn same hj hk (by rw [← he]; exact diff)
    omega
  · exact different_shift hn same hi hj he

private theorem lap_count {x y : Nat} (h : x%n = y%n) (le : x ≤ y) :
    ∃ k : Nat, x + n*k = y := by
  have hx := Nat.mod_add_div x n
  have hy := Nat.mod_add_div y n
  refine ⟨y/n - x/n, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- In one of the two directions, every trajectory gains the same whole laps. -/
theorem common_laps (hn : 0 < n) (hu : Varied n u) (same : Same n u v) :
    (∃ k : Nat, ∀ i, i < n → moves n u i + n*k = moves n v i) ∨
    (∃ k : Nat, ∀ i, i < n → moves n v i + n*k = moves n u i) := by
  have h := same 0 hn
  rw [run_eq_mod hn u hn, run_eq_mod hn v hn, Nat.zero_add, Nat.zero_add] at h
  rcases Nat.le_total (moves n u 0) (moves n v 0) with le | le
  · obtain ⟨k, hk⟩ := lap_count h le
    refine .inl ⟨k, ?_⟩
    intro i hi
    have := moves_shift hn hu same hi hn
    omega
  · obtain ⟨k, hk⟩ := lap_count h.symm le
    refine .inr ⟨k, ?_⟩
    intro i hi
    have := moves_shift hn hu same hi hn
    omega

theorem lift_laps (hn : 0 < n) (hu : Varied n u) (same : Same n u v) :
    (∃ k : Nat, ∀ x, lift n u x + n*k = lift n v x) ∨
    (∃ k : Nat, ∀ x, lift n v x + n*k = lift n u x) := by
  rcases common_laps hn hu same with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl ⟨k, fun x => by rw [lift, lift, Nat.add_assoc, hk _ (Nat.mod_lt x hn)]⟩
  · exact .inr ⟨k, fun x => by rw [lift, lift, Nat.add_assoc, hk _ (Nat.mod_lt x hn)]⟩

theorem moves_le_of_seed (hn : 0 < n) (hu : Varied n u) (same : Same n u v)
    (seed : ∃ x, x < n ∧ moves n u x < n + moves n v x) :
    ∀ i, i < n → moves n u i ≤ moves n v i := by
  obtain ⟨x, hx, lt⟩ := seed
  have h := same x hx
  rw [run_eq_mod hn u hx, run_eq_mod hn v hx] at h
  have le := near_le h (by omega)
  intro i hi
  have := moves_shift hn hu same hi hx
  omega

theorem full_lap (hn : 0 < n) (hu : Varied n u) (same : Same n u v)
    (absent : ∃ x, x < n ∧ moves n u x = 0) (full : Full n v) :
    ∀ i, i < n → moves n u i + n ≤ moves n v i := by
  obtain ⟨x, hx, hz⟩ := absent
  have pos : 0 < moves n v x := moves_pos ((full x).mpr hx)
  rcases common_laps hn hu same with ⟨k, hk⟩ | ⟨k, hk⟩
  · have shift := hk x hx
    have kp : 0 < k := by
      cases k with
      | zero => rw [Nat.mul_zero] at shift; omega
      | succ k => exact Nat.succ_pos _
    intro i hi
    rw [← hk i hi]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right n kp) _
  · have := hk x hx
    omega

end Census.MapCost
