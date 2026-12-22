import Census.Lower

/-!
For one representative per output, a letter advances at most one chosen
trajectory. Track the number of advances at each site separately. Equality
of the total number of advances with the word length forces equality at
every site, including those with zero advances.
-/

namespace Census.MapCost

variable {n x j r d : Nat} {xs u v : List Nat}

/-- How often the first d consecutive advances from x use the letter j. -/
def charge (n j x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => charge n j x k + if (x+k)%n = j then 1 else 0

theorem charge_mono (n j x : Nat) {a b : Nat} (h : a ≤ b) :
    charge n j x a ≤ charge n j x b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [charge]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem charge_add (n j x a b : Nat) :
    charge n j x (a+b) = charge n j x a + charge n j ((x+a)%n) b := by
  induction b with
  | zero => simp [charge]
  | succ b ih =>
    rw [← Nat.add_assoc,charge,ih,charge,Nat.mod_add_mod]
    simp only [Nat.add_assoc]

private theorem charge_short (hx : x < n) (hj : j < n) (hd : d ≤ n) :
    charge n j x d = if (if x ≤ j then j-x else j+n-x) < d then 1 else 0 := by
  induction d with
  | zero => simp [charge]
  | succ d ih =>
    rw [charge,ih (by omega)]
    have hit : (x+d)%n = j ↔ (if x ≤ j then j-x else j+n-x) = d := by
      by_cases h : x+d < n
      · rw [Nat.mod_eq_of_lt h]; split <;> omega
      · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt (by omega : x+d-n < n)]
        split <;> omega
    simp only [hit]
    generalize (if x ≤ j then j-x else j+n-x) = gap
    split <;> split <;> split <;> omega

theorem charge_lap (x d : Nat) (hj : j < n) :
    charge n j x (d+n) = charge n j x d + 1 := by
  rw [charge_add,charge_short (Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) hj (Nat.le_refl _)]
  have := Nat.mod_lt (x+d) (Nat.zero_lt_of_lt hj)
  split <;> split <;> omega

def paid (n : Nat) (u xs : List Nat) (j : Nat) : Nat :=
  (xs.map (fun x => charge n j x (moves n u x))).sum

private theorem next (hn : 0 < n) (i : Nat) {x : Nat} (hx : x < n) : step n i x < n := by
  unfold step
  split
  · exact Nat.mod_lt _ hn
  · exact hx

theorem count_bound (i : Nat) (h : xs.Nodup) : xs.count i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    by_cases e : x = i
    · subst x; simp [List.count_cons,List.count_eq_zero.mpr ne]
    · simpa [List.count_cons,e] using ih nd

private theorem advance (n i : Nat) (u xs : List Nat) :
    (xs.map (moves n (i::u))).sum =
      xs.count i + ((xs.map (step n i)).map (moves n u)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.count_cons,beq_iff_eq,List.map_cons,List.sum_cons,moves]
    omega

private theorem paid_step (i j : Nat) (u : List Nat) (small : ∀ x ∈ xs, x < n) :
    paid n (i::u) xs j =
    paid n u (xs.map (step n i)) j + if i = j then xs.count i else 0 := by
  induction xs with
  | nil => simp [paid]
  | cons x xs ih =>
    have hx := small x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    simp only [paid] at *
    rw [List.map_cons,List.sum_cons,ih']
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    by_cases e : x = i
    · subst x
      simp only [moves,step,if_true,charge_add,charge,Nat.add_zero,Nat.mod_eq_of_lt hx]
      split <;> omega
    · simp only [moves,step,if_neg e,Nat.zero_add]
      split <;> omega

theorem charges (hn : 0 < n) (small : ∀ x ∈ xs, x < n)
    (distinct : (xs.map (run n u)).Nodup) (j : Nat) :
    paid n u xs j ≤ u.count j ∧
    ((xs.map (moves n u)).sum = u.length → paid n u xs j = u.count j) := by
  induction u generalizing xs with
  | nil =>
    clear small distinct
    have zero : paid n [] xs j = 0 := by
      induction xs <;> simp_all [paid,moves,charge]
    simp [zero]
  | cons i u ih =>
    have nd : xs.Nodup := (List.pairwise_map.mp distinct).imp (fun h e => h (congrArg _ e))
    have no : ((xs.map (step n i)).map (run n u)).Nodup := by
      rw [List.map_map]; exact distinct
    have sm : ∀ y ∈ xs.map (step n i), y < n := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact next hn i (small x hx)
    have tick := count_bound i nd
    have tail := total_le_length _ _ _ no
    obtain ⟨le,eq⟩ := ih sm no
    rw [paid_step i j u small,advance,List.length_cons,List.count_cons]
    simp only [beq_iff_eq]
    by_cases h : i = j
    · simp only [if_pos h]
      exact ⟨by omega,fun he => by rw [eq (by omega)]; omega⟩
    · simp only [if_neg h,Nat.add_zero]
      exact ⟨le,fun he => eq (by omega)⟩

theorem paid_mono (h : ∀ x ∈ xs, moves n u x ≤ moves n v x) (j : Nat) :
    paid n u xs j ≤ paid n v xs j := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (charge_mono _ _ _ (h _ (List.mem_cons_self ..)))
      (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

theorem paid_lap (h : ∀ x ∈ xs, moves n v x = moves n u x + n) (hj : j < n) :
    paid n v xs j = paid n u xs j + xs.length := by
  induction xs with
  | nil => simp [paid]
  | cons x xs ih =>
    have tail := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    simp only [paid] at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,tail,
        h x (List.mem_cons_self ..),charge_lap x _ hj,List.length_cons]
    omega

end Census.MapCost
