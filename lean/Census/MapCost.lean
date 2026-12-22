import Census.Lift
import Census.Charge
import Census.Inflate

/-! Simultaneous lower bounds for every letter count and a finite
certificate for the exact transformation requested by the caller. -/

namespace Census.MapCost

variable {n : Nat} {xs u v : List Nat}

structure Efficient (n : Nat) (u xs : List Nat) : Prop where
  small : ∀ i ∈ xs, i < n
  distinct : (xs.map (run n u)).Nodup
  tight : (xs.map (moves n u)).sum = u.length

theorem Efficient.le (hn : 0 < n) (hu : Efficient n u xs)
    (same : Same n u v) (le : ∀ i, i < n → moves n u i ≤ moves n v i) :
    ∀ j, u.count j ≤ v.count j := by
  have ne : (xs.map (run n v)).Nodup := by
    rw [← List.map_congr_left (fun i hi => same i (hu.small i hi))]
    exact hu.distinct
  intro j
  rw [← (charges hn hu.small hu.distinct j).2 hu.tight]
  exact Nat.le_trans (paid_mono (fun x hx => le x (hu.small x hx)) j)
    (charges hn hu.small ne j).1

theorem Efficient.extra (hn : 0 < n) (hu : Efficient n u xs)
    (hv : Efficient n v xs) (lap : ∀ x, x < n → moves n v x = moves n u x + n)
    (j : Nat) (hj : j < n) : v.count j = u.count j + xs.length := by
  rw [← (charges hn hu.small hu.distinct j).2 hu.tight,
    ← (charges hn hv.small hv.distinct j).2 hv.tight]
  exact paid_lap (fun x hx => lap x (hu.small x hx)) hj

def Matches (table : List Nat) (all : Bool) (w : List Nat) : Prop :=
  w ≠ [] ∧ (∀ i ∈ w, i < table.length) ∧
  (List.range table.length).map (run table.length w) = table ∧
  (all = true → Full table.length w)

/-- The same word minimizes length and every nonnegative integral cost.
The per-site comparisons remain visible to callers. -/
def Best (table : List Nat) (all : Bool) (w : List Nat) : Prop :=
  Matches table all w ∧ ∀ v, Matches table all v →
    w.length ≤ v.length ∧ (∀ j, w.count j ≤ v.count j) ∧
    ∀ price : Nat → Nat, (w.map price).sum ≤ (v.map price).sum

def checkMap (table : List Nat) (all : Bool) (xs w : List Nat) : Bool :=
  let n := table.length
  let D := List.range n
  decide (1 < n ∧ w ≠ [] ∧ (∀ i ∈ w, i < n) ∧ D.map (run n w) = table ∧
    (all = true → ∀ i ∈ D, i ∈ w) ∧
    (((∃ i ∈ D, ∃ j ∈ D, run n w i ≠ run n w j) ∧
       (∀ i ∈ xs, i < n) ∧ (xs.map (run n w)).Nodup ∧
       (xs.map (moves n w)).sum = w.length ∧
       ∃ x ∈ D, moves n w x < n + (if all then 1 else 0)) ∨
      (w.Nodup ∧ ∀ i ∈ w, all = true ∨ run n w i ≠ i)))

theorem forced (hu : u.Nodup) (used : ∀ i ∈ u, i ∈ v) : ∀ i, u.count i ≤ v.count i := by
  intro i
  by_cases present : i ∈ u
  · exact Nat.le_trans (count_bound i hu) (List.count_pos_iff.mpr (used i present))
  simp [List.count_eq_zero.mpr present]

theorem must_use {i : Nat} (diff : run n v i ≠ i) : i ∈ v := by
  induction v with
  | nil => exact False.elim (diff rfl)
  | cons j v ih =>
    by_cases ij : i = j
    · simp [ij]
    change run n v (step n j i) ≠ i at diff
    simp [step,ij] at diff
    exact List.mem_cons_of_mem _ (ih diff)

theorem verify_map {table xs w : List Nat} {all : Bool}
    (h : checkMap table all xs w = true) : Best table all w := by
  unfold checkMap at h
  obtain ⟨hn,nonempty,valid,image,cover,proof⟩ := of_decide_eq_true h
  let n := table.length
  refine ⟨⟨nonempty,valid,image,fun req i =>
    ⟨valid i,fun hi => cover req i (List.mem_range.mpr hi)⟩⟩,?_⟩
  intro v hv
  have same : Same n w v := fun i hi =>
    List.map_inj_left.mp (image.trans hv.2.2.1.symm) i (List.mem_range.mpr hi)
  have le : ∀ i, w.count i ≤ v.count i := by
    rcases proof with main | simple
    · obtain ⟨⟨i,hi,j,hj,diff⟩,small,nd,tight,x,hx,seed⟩ := main
      have varied : Varied n w := ⟨i,j,List.mem_range.mp hi,List.mem_range.mp hj,diff⟩
      have eff : Efficient n w xs := ⟨small,nd,tight⟩
      have hx' : x < n := List.mem_range.mp hx
      have pos : 0 < n := Nat.lt_trans (by decide : 0 < 1) hn
      refine eff.le pos same (moves_le_of_seed pos varied same ⟨x,hx',?_⟩)
      change moves n w x < n + (if all then 1 else 0) at seed
      split at seed
      next req =>
        have : 0 < moves n v x := moves_pos ((hv.2.2.2 req x).mpr hx')
        omega
      next => omega
    · apply forced simple.1
      intro i hi
      rcases simple.2 i hi with req | diff
      · exact (hv.2.2.2 req i).mpr (valid i hi)
      exact must_use (n:=n) (i:=i) (by rw [← same i (valid i hi)]; exact diff)
  exact ⟨length_mono le,le,weight_mono le⟩

end Census.MapCost
