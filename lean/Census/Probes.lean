import Census.Quota

/-! A nonadaptive probe set is fixed before any return counts are observed.
One probe asks for the return count at one positive iterate through the rank. -/
namespace Census.Probe

def Admissible (r : Nat) (cap : Nat → Nat) (a q : Nat) : Prop :=
  0 < q ∧ 0 < a ∧ a*q ≤ r ∧ a ≤ cap q

def Separates (r : Nat) (cap : Nat → Nat) (ks : List Nat) : Prop :=
  (∀ k ∈ ks, 0 < k ∧ k ≤ r) ∧
  ∀ a q b d, Admissible r cap a q → Admissible r cap b d →
    (∀ k ∈ ks, returns a q k = returns b d k) → a = b ∧ q = d

def required (r : Nat) (cap : Nat → Nat) : List Nat :=
  (List.range (r+1)).filter fun k =>
    decide ((r < 2*k ∧ 1 ≤ cap k) ∨ (2*k ≤ r ∧ r < 3*k ∧ 2 ≤ cap k))

theorem mem_required {r k : Nat} {cap : Nat → Nat} :
    k ∈ required r cap ↔ k ≤ r ∧
      ((r < 2*k ∧ 1 ≤ cap k) ∨ (2*k ≤ r ∧ r < 3*k ∧ 2 ≤ cap k)) := by
  simp only [required,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem required_nodup (r : Nat) (cap : Nat → Nat) :
    (required r cap).Nodup := List.nodup_range.sublist List.filter_sublist

def Rich (r : Nat) (cap : Nat → Nat) : Prop :=
  ∀ k, r < 2*k → k ≤ r → 1 ≤ cap k

def Sparse (r : Nat) (cap : Nat → Nat) : Prop :=
  ∀ k, 0 < k → 2*k ≤ r → cap k = 0

def Safe (r h : Nat) : Prop :=
  r < 2*h ∧ h ≤ r ∧ h % 2 ≠ 0 ∧ h % 3 ≠ 0 ∧ h % 5 ≠ 0

end Census.Probe
