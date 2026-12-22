import Census.Questions

/-! A small typed interface. A proposal is data, never a proof script.
The verifier checks sufficient arithmetic conditions, not every possible word. -/
namespace Census

structure Ticket where
  n : Nat
  r : Nat
  a : Nat
  q : Nat
  c : Nat
  h : Nat
  deriving Repr, DecidableEq

namespace Ticket

def ok (t : Ticket) : Bool :=
  let u := t.r - 1 - t.q*t.c
  decide (t.r < t.n ∧ 0 < t.a ∧ u < t.q ∧ t.r = t.q*t.c + u + 1 ∧
    t.a ≤ t.c + 1 ∧ (t.a = t.c + 1 → t.q = u+1) ∧ t.h = threshold t.c u t.a)

def Good (t : Ticket) : Prop :=
  let w := word t.n t.r t.c t.h
  Full t.n w ∧ Rank t.n (run t.n w) t.r ∧ w.length = t.h + (t.n-t.r) + t.n*t.c ∧
    w.length ≤ t.n*t.r ∧ Profile t.n (run t.n w) t.a t.q

theorem sound (t : Ticket) (checked : t.ok = true) : t.Good := by
  obtain ⟨n,r,a,q,c,h⟩ := t
  simp only [ok,decide_eq_true_eq] at checked
  obtain ⟨hr,ha,hq,eq,cap,edge,rfl⟩ := checked
  exact construction hr (show Params r a q c (r-1-q*c) from ⟨ha,hq,eq,cap,edge⟩)

theorem batch (ts : List Ticket) (checked : ts.all ok = true) :
    ∀ t ∈ ts, t.Good := fun t h => sound t (List.all_eq_true.mp checked t h)

end Ticket
end Census
