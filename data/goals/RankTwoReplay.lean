import Census.TourCases
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem censusProof :
  ∀ m : Nat, 2 ≤ m → Tournament.Strong (Tournament.order m) (Tournament.circle m) ∧
  (∀ f, Tournament.Two (Tournament.order m) f →
    Tournament.Short (Tournament.order m) (Tournament.circle m) f) ∧
  ∀ E, Tournament.Strong (Tournament.order m) E →
    ∃ f, Tournament.Two (Tournament.order m) f ∧
      Tournament.Exact (Tournament.order m) E f (Tournament.order m + 1) :=
  Tournament.of_routes [(1, 2), (0, 1), (1, 3), (2, 0)]
    [(1, 2), (2, 3), (0, 1), (1, 2)]
    [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3)] (by decide) (by decide) (by decide)
#print axioms censusProof
