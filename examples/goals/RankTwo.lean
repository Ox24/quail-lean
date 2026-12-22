import Census
open Census

def Target : Prop :=
  ∀ m : Nat, 2 ≤ m →
  Tournament.Strong (Tournament.order m) (Tournament.circle m) ∧
  (∀ f, Tournament.Two (Tournament.order m) f →
    Tournament.Short (Tournament.order m) (Tournament.circle m) f) ∧
  ∀ E, Tournament.Strong (Tournament.order m) E →
    ∃ f, Tournament.Two (Tournament.order m) f ∧
      Tournament.Exact (Tournament.order m) E f (Tournament.order m + 1)
