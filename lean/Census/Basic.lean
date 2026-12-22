import Std

/-! States and letters use zero-based labels. Words act from left to right. -/
namespace Census

def step (n i x : Nat) : Nat := if x = i then (x+1) % n else x

def run (n : Nat) (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun y i => step n i y) x

def Full (n : Nat) (w : List Nat) : Prop :=
  ∀ i, i ∈ w ↔ i < n

def Rank (n : Nat) (f : Nat → Nat) (r : Nat) : Prop :=
  ∃ ys : List Nat, ys.Nodup ∧ ys.length = r ∧ ∀ y, y ∈ ys ↔ ∃ i, i < n ∧ f i = y

def it (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => f (it f k x)

def Periodic (f : Nat → Nat) (x : Nat) : Prop :=
  ∃ k, 0 < k ∧ it f k x = x

def fixed (n : Nat) (f : Nat → Nat) (k : Nat) : List Nat :=
  (List.range n).filter (fun x => it f k x == x)

def sig (n : Nat) (f : Nat → Nat) (k : Nat) := (fixed n f k).length

def cut (r c h x : Nat) : Nat :=
  (x + c + (if x < h then 1 else 0)) % r

theorem run_lt {n x : Nat} (w : List Nat) (hx : x < n) : run n w x < n := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih =>
    change run n w (step n i x) < n
    apply ih
    unfold step
    split
    · exact Nat.mod_lt _ (by omega)
    · exact hx

theorem it_add (f : Nat → Nat) (j k x : Nat) :
    it f (j+k) x = it f k (it f j x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem it_step (f : Nat → Nat) (k x : Nat) :
    it f (k+1) x = it f k (f x) := by
  rw [Nat.add_comm k 1, it_add]
  rfl

theorem it_repeats {f : Nat → Nat} {p x : Nat} (hp : it f p x = x) (t : Nat) :
    it f (p*t) x = x := by
  induction t with
  | zero => simp [it]
  | succ t ih => rw [Nat.mul_succ, it_add, ih, hp]

end Census
