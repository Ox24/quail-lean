import Census.Basic

/-! Small finite-set and orbit arguments using only the Lean standard library. -/
namespace Census

variable {n x q k : Nat} {f : Nat → Nat}

theorem size_mono {xs ys : List Nat} (hd : xs.Nodup)
    (hs : ∀ i, i ∈ xs → i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.nodup_cons.mp hd
    have hm := hs a (by simp)
    have h := ih (ys := ys.erase a) hx (by
      intro i hi
      have hia : i ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne hia).mpr (hs i (by simp [hi])))
    have hp := List.length_pos_iff.mpr (show ys ≠ [] by intro e; simp [e] at hm)
    rw [List.length_erase_of_mem hm] at h
    simp only [List.length_cons]; omega

theorem size_eq {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (he : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (size_mono hx (fun i => (he i).mp)) (size_mono hy (fun i => (he i).mpr))

theorem mem_fixed : x ∈ fixed n f k ↔ x < n ∧ it f k x = x := by
  simp [fixed]

theorem fixed_nodup (n : Nat) (f : Nat → Nat) (k : Nat) : (fixed n f k).Nodup :=
  List.nodup_range.sublist List.filter_sublist

def Closed (n : Nat) (f : Nat → Nat) := ∀ x, x < n → f x < n

theorem iter_lt (hc : Closed n f) (hx : x < n) (k : Nat) : it f k x < n := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hc _ ih

theorem it_comm (f : Nat → Nat) (a b x : Nat) :
    it f a (it f b x) = it f b (it f a x) := by
  rw [← it_add, ← it_add, Nat.add_comm]

theorem iter_mod (ret : it f q x = x) (k : Nat) :
    it f k x = it f (k % q) x := by
  calc
    it f k x = it f (q * (k/q) + k%q) x := by rw [Nat.div_add_mod]
    _ = _ := by rw [it_add, it_repeats ret]

theorem min_return (hx : Periodic f x) :
    ∃ p, 0 < p ∧ it f p x = x ∧ ∀ i, 0 < i → i < p → it f i x ≠ x := by
  obtain ⟨p,hp,h⟩ := hx
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : ∃ i, 0 < i ∧ i < p ∧ it f i x = x
    · obtain ⟨i,hi,lt,ret⟩ := sm
      exact ih i lt hi ret
    · exact ⟨p,hp,h,fun i hi lt ret => sm ⟨i,hi,lt,ret⟩⟩

theorem divides_return (hq : 0 < q) (ret : it f q x = x)
    (early : ∀ i, 0 < i → i < q → it f i x ≠ x) (hk : it f k x = x) : q ∣ k := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [iter_mod ret] at hk
  by_cases e : k % q = 0
  · exact e
  · exact False.elim (early _ (by omega) (Nat.mod_lt k hq) hk)

def orbit (f : Nat → Nat) (q x : Nat) : List Nat :=
  (List.range q).map (fun i => it f i x)

theorem mem_orbit {y : Nat} : y ∈ orbit f q x ↔ ∃ i, i < q ∧ it f i x = y := by
  simp [orbit]

@[simp] theorem orbit_size : (orbit f q x).length = q := by simp [orbit]

private theorem map_unique {xs : List Nat} {g : Nat → Nat} (hd : xs.Nodup)
    (hi : ∀ i, i ∈ xs → ∀ j, j ∈ xs → g i = g j → i = j) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih hx (fun i h j k => hi i (by simp [h]) j (by simp [k]))⟩
    intro he
    obtain ⟨b,hb,h⟩ := List.mem_map.mp he
    have := hi b (by simp [hb]) a (by simp) h
    subst b; contradiction

theorem orbit_unique (ret : it f q x = x)
    (early : ∀ i, 0 < i → i < q → it f i x ≠ x) : (orbit f q x).Nodup := by
  have strict : ∀ i j, i < j → j < q → it f i x ≠ it f j x := by
    intro i j ij jq eq
    apply early (j-i) (by omega) (by omega)
    have h := congrArg (it f (q-i)) eq
    rw [← it_add, ← it_add, show i + (q-i) = q by omega,
        show j + (q-i) = q + (j-i) by omega, it_add, ret] at h
    exact h.symm
  apply map_unique List.nodup_range
  intro i hi j hj eq
  have a : ¬ i < j := fun lt => strict i j lt (List.mem_range.mp hj) eq
  have b : ¬ j < i := fun lt => strict j i lt (List.mem_range.mp hi) eq.symm
  omega

theorem orbit_stable {y : Nat} (hq : 0 < q) (ret : it f q x = x)
    (hy : y ∈ orbit f q x) (i : Nat) : it f i y ∈ orbit f q x := by
  obtain ⟨j,_,rfl⟩ := mem_orbit.mp hy
  exact mem_orbit.mpr ⟨(j+i)%q,Nat.mod_lt _ hq,by rw [← it_add, ← iter_mod ret]⟩

theorem finite_periodic (hn : 0 < n) (hc : Closed n f) : ∃ x, x < n ∧ Periodic f x := by
  by_cases h : ∃ x, x < n ∧ Periodic f x
  · exact h
  · have hd : (orbit f (n+1) 0).Nodup := by
      apply map_unique List.nodup_range
      intro i _ j _ eq
      have no : ∀ a b, a < b → it f a 0 ≠ it f b 0 := by
        intro a b lt e
        apply h
        exact ⟨_,iter_lt hc hn a,b-a,by omega,by rw [← it_add,Nat.add_sub_of_le (by omega)]; exact e.symm⟩
      have h₁ : ¬ i < j := fun lt => no i j lt eq
      have h₂ : ¬ j < i := fun lt => no j i lt eq.symm
      omega
    have le := size_mono (ys := List.range n) hd (by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_orbit.mp hy
      exact List.mem_range.mpr (iter_lt hc hn _))
    simp at le
    omega

end Census
