import Census.Receipt
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem submission0 : Optimal 4 2 1 1 [0, 1, 3, 0, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission0

theorem submission1 : Optimal 4 2 1 1 [0, 1, 3, 2, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission1

theorem submission2 : Valid 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] :=
  (verify_word (by decide : feasible 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] = true)).1
#print axioms submission2
