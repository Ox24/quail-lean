import Census.MapCost

namespace Census.MapCost

variable {n : Nat} {w table : List Nat} {all : Bool}

private theorem div_mono (hn : 0 < n) {x y : Nat} (le : x ≤ y) : x/n ≤ y/n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_div_le x n) le

private theorem turns (hn : 0 < n) {x y : Nat} (le : x ≤ y) (fall : y%n < x%n) :
    x/n < y/n := by
  have cmp := div_mono hn le
  have distinct : x/n ≠ y/n := by
    intro eq
    have left := Nat.div_add_mod x n
    rw [eq] at left
    have := Nat.div_add_mod y n
    omega
  omega

theorem at_most_one_drop (hn : 0 < n) {i j : Nat} (ij : i < j) (hj : j < n)
    (first : lift n w (i+1)%n < lift n w i%n)
    (second : lift n w (j+1)%n < lift n w j%n) : False := by
  have rise := turns hn (lift_mono n w (show i ≤ i+1 by omega)) first
  have rise' := turns hn (lift_mono n w (show j ≤ j+1 by omega)) second
  have middle := div_mono hn (lift_mono n w (show i+1 ≤ j from ij))
  have top := div_mono hn (lift_mono n w (show j+1 ≤ i+n by omega))
  rw [lift_period, Nat.add_div_right _ hn] at top
  omega

def rejectMap (t : List Nat) (i j : Nat) : Bool :=
  let n := t.length
  let look := fun x => t.getD (x%n) 0
  decide (1 < n ∧ ((∀ x ∈ List.range n, look x ≠ look (x+1)) ∨
    (i < j ∧ j < n ∧ look (i+1) < look i ∧ look (j+1) < look j)))

private theorem reads (ok : Matches table all w) (i : Nat) (hi : i < table.length) :
    table.getD i 0 = run table.length w i := by
  have h := congrArg (fun l : List Nat => l[i]?) ok.2.2.1
  simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some] at h
  rw [List.getD_eq_getElem?_getD, ← h]
  rfl

theorem no_match {i j : Nat} (h : rejectMap table i j = true) :
    ¬ Matches table all w := by
  intro valid
  unfold rejectMap at h
  obtain ⟨hn,bad⟩ := of_decide_eq_true h
  let n := table.length
  have pos : 0 < n := Nat.lt_trans (by decide : 0 < 1) hn
  have eval (x : Nat) : table.getD (x%n) 0 = lift n w x%n := by
    rw [reads valid _ (Nat.mod_lt x pos),run_eq_mod pos _ (Nat.mod_lt x pos)]
    simp [lift, Nat.mod_add_mod]
  rcases bad with splitAll | two
  · cases w with
    | nil => exact valid.1 rfl
    | cons x w =>
      have hx : x < n := valid.2.1 x (by simp)
      have different : (x+1)%n ≠ x := by
        by_cases H : x+1 < n
        · rw [Nat.mod_eq_of_lt H]; omega
        rw [show x+1 = n by omega,Nat.mod_self]
        change 1 < n at hn
        omega
      apply splitAll x (List.mem_range.mpr hx)
      change table.getD (x%n) 0 = table.getD ((x+1)%n) 0
      rw [eval,eval]
      simp [lift_cons,Nat.mod_eq_of_lt hx,different]
  obtain ⟨ij,hj,f,g⟩ := two
  apply at_most_one_drop (w:=w) pos ij (show j < n from hj)
  · rw [← eval,← eval]; exact f
  · rw [← eval,← eval]; exact g

theorem disprove {i j : Nat} (h : rejectMap table i j = true) :
    ¬ ∃ w, Best table all w := by
  rintro ⟨w,ok⟩
  exact no_match h ok.1

end Census.MapCost
