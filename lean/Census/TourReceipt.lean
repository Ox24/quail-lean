import Census.TourCore
import Census.TourCircle

namespace Census.Tournament

/-- A concrete bounded route in the circulant on the input domain. -/
def Routes (table : List Nat) (w : Word) : Prop :=
  let n := table.length
  5 ≤ n ∧ n = order (n/2) ∧ Legal (circle (n/2)) w ∧
  (List.range n).map (play w) = table ∧ Two n (play w) ∧ w.length ≤ n+1

def goodRoute (table : List Nat) (w : Word) : Bool :=
  let n := table.length
  let m := n/2
  let D := List.range n
  decide (5 ≤ n ∧ n = order m ∧
    (∀ e ∈ w, e.1 < order m ∧ e.2 < order m ∧
      ((e.1 < e.2 ∧ e.2 ≤ e.1+m) ∨ e.2+m < e.1)) ∧ D.map (play w) = table ∧
    (∃ i ∈ D, ∃ j ∈ D, play w i < n ∧ play w j < n ∧ play w i ≠ play w j ∧
      ∀ k ∈ D, play w k = play w i ∨ play w k = play w j) ∧ w.length ≤ n+1)

theorem verify_route {table : List Nat} {w : Word} (ok : goodRoute table w = true) :
    Routes table w := by
  unfold goodRoute at ok
  obtain ⟨hn,odd,edges,tableEq,⟨i,hi,j,hj,pi,pj,ne,cover⟩,le⟩ := of_decide_eq_true ok
  exact ⟨hn,odd,edges,tableEq,⟨_,_,pi,pj,ne,⟨i,List.mem_range.mp hi,rfl⟩,
    ⟨j,List.mem_range.mp hj,rfl⟩,fun k hk => cover k (List.mem_range.mpr hk)⟩,le⟩

end Census.Tournament
