import Census.Receipt
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem submission0 : Optimal 7 5 1 2 [0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission0

theorem submission1 : Valid 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission1
