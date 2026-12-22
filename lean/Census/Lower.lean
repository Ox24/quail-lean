import Census.Basic

namespace Census

/- Count advances before reduction modulo n, including the wrap from n-1 to 0. -/
private def moves (n : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | i :: w, x => (if x = i then 1 else 0) + moves n w (step n i x)

private theorem run_eq_mod {n x : Nat} (hn : 0 < n) (w : List Nat) (hx : x < n) :
    run n w x = (x + moves n w x) % n := by
  induction w generalizing x with
  | nil => exact (Nat.mod_eq_of_lt hx).symm
  | cons i w ih =>
    change run n w (step n i x) = _
    by_cases h : x = i
    · simp only [moves, step, if_pos h]
      rw [ih (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.add_assoc]
    · simp only [moves, step, if_neg h, Nat.zero_add]
      exact ih hx

private theorem moves_pos {n x : Nat} {w : List Nat} (h : x ∈ w) :
    0 < moves n w x := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases he : x = i
    · simp only [moves, if_pos he]
      omega
    · simp only [moves, step, if_neg he, Nat.zero_add]
      exact ih ((List.mem_cons.mp h).resolve_left he)

private theorem fixed_moves {n x : Nat} {w : List Nat} (hn : 0 < n) (hw : Full n w)
    (hx : x < n) (hf : run n w x = x) : n ≤ moves n w x := by
  apply Nat.le_of_dvd (moves_pos ((hw x).mpr hx))
  refine ⟨(x + moves n w x) / n, ?_⟩
  have h := Nat.mod_add_div (x + moves n w x) n
  rw [← run_eq_mod hn w hx, hf] at h
  omega

private theorem count_le_one (i : Nat) {xs : List Nat} (hd : xs.Nodup) :
    xs.count i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    simp only [List.count_cons, beq_iff_eq]
    by_cases h : x = i
    · subst x
      simp [List.count_eq_zero.mpr hx]
    · simpa [h] using ih ht

private theorem total_cons (n i : Nat) (w xs : List Nat) :
    (xs.map (moves n (i :: w))).sum =
      xs.count i + ((xs.map (step n i)).map (moves n w)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, moves, List.count_cons, beq_iff_eq]
    omega

/- Distinct endpoints imply distinct positions at each earlier time. Thus each
letter advances at most one of the trajectories being counted. -/
private theorem total_le_length (n : Nat) (w xs : List Nat)
    (hd : (xs.map (run n w)).Nodup) :
    (xs.map (moves n w)).sum ≤ w.length := by
  induction w generalizing xs with
  | nil =>
    clear hd
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih => simpa only [List.map_cons, List.sum_cons, moves, Nat.zero_add] using ih
  | cons i w ih =>
    have hxs : xs.Nodup :=
      (List.pairwise_map.mp hd).imp (fun h e => h (congrArg _ e))
    have ht : ((xs.map (step n i)).map (run n w)).Nodup := by
      rw [List.map_map]
      exact hd
    rw [total_cons, List.length_cons, Nat.add_comm w.length]
    exact Nat.add_le_add (count_le_one i hxs) (ih _ ht)

private theorem total_ge_laps {n : Nat} {w : List Nat} (hn : 0 < n) (hw : Full n w)
    (xs : List Nat) (hf : ∀ x ∈ xs, x < n ∧ run n w x = x) :
    n * xs.length ≤ (xs.map (moves n w)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, he⟩ := hf x (by simp)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (fixed_moves hn hw hx he) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

theorem lower_bound {n : Nat} {w : List Nat} (hn : 0 < n) (hw : Full n w) :
    n * sig n (run n w) 1 ≤ w.length := by
  let xs := fixed n (run n w) 1
  have hf : ∀ x ∈ xs, x < n ∧ run n w x = x := by
    intro x hx
    simpa [xs, fixed, it] using hx
  have he : xs.map (run n w) = xs := by
    exact (List.map_congr_left (g := id) (fun x hx => (hf x hx).2)).trans (List.map_id xs)
  have hd : (xs.map (run n w)).Nodup := by
    rw [he]
    exact List.Pairwise.filter _ List.nodup_range
  exact Nat.le_trans (total_ge_laps hn hw xs hf) (total_le_length n w xs hd)

end Census
