import Census.Catalogue
open Census Census.Catalogue
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def representatives : List Row := [
  ((1,2),[0, 3, 2, 6, 5, 4, 3, 1, 0, 6, 5, 2, 1, 0, 6]),
  ((1,3),[0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 5, 6, 6, 6]),
  ((1,4),[0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 0, 0, 0, 0]),
  ((1,5),[0, 1, 6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2])]

theorem catalogue : Complete 7 5 15 representatives :=
  certify (by decide)
#print axioms catalogue

theorem submission0 : Valid 7 5 1 5 [0, 1, 6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] :=
  (verify_word (by decide : feasible 7 5 1 5 [0, 1, 6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true)).1
#print axioms submission0

theorem submission1 : Valid 7 5 1 4 [0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 0, 0, 0, 0] :=
  (verify_word (by decide : feasible 7 5 1 4 [0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 0, 0, 0, 0] = true)).1
#print axioms submission1

theorem submission2 : Valid 7 5 1 3 [0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 5, 6, 6, 6] :=
  (verify_word (by decide : feasible 7 5 1 3 [0, 1, 6, 5, 4, 3, 2, 0, 1, 6, 0, 5, 6, 6, 6] = true)).1
#print axioms submission2

theorem submission3 : Optimal 7 5 1 2 [0, 4, 3, 6, 2, 5, 1, 0, 4, 3, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission3

theorem submission4 : Valid 7 5 1 5 [2, 1, 6, 5, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  (verify_word (by decide : feasible 7 5 1 5 [2, 1, 6, 5, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true)).1
#print axioms submission4

theorem submission5 : Optimal 7 5 1 2 [0, 3, 2, 6, 5, 4, 3, 1, 0, 6, 5, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission5

theorem submission6 : Valid 7 5 1 3 [0, 2, 6, 5, 4, 3, 1, 0, 6, 5, 4, 4, 4, 4, 4] :=
  (verify_word (by decide : feasible 7 5 1 3 [0, 2, 6, 5, 4, 3, 1, 0, 6, 5, 4, 4, 4, 4, 4] = true)).1
#print axioms submission6

theorem submission7 : Valid 7 5 1 4 [0, 3, 6, 5, 4, 2, 1, 0, 6, 6, 6, 6, 6, 6, 6] :=
  (verify_word (by decide : feasible 7 5 1 4 [0, 3, 6, 5, 4, 2, 1, 0, 6, 6, 6, 6, 6, 6, 6] = true)).1
#print axioms submission7

theorem submission8 : Valid 7 5 1 5 [0, 3, 6, 5, 4, 2, 1, 0, 3, 3, 3, 3, 3, 3, 3] :=
  (verify_word (by decide : feasible 7 5 1 5 [0, 3, 6, 5, 4, 2, 1, 0, 3, 3, 3, 3, 3, 3, 3] = true)).1
#print axioms submission8

theorem submission9 : Valid 7 5 1 5 [1, 4, 0, 6, 5, 3, 2, 1, 4, 4, 4, 4, 4, 4, 4] :=
  (verify_word (by decide : feasible 7 5 1 5 [1, 4, 0, 6, 5, 3, 2, 1, 4, 4, 4, 4, 4, 4, 4] = true)).1
#print axioms submission9

theorem submission10 : Valid 7 5 1 5 [0, 3, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 4] :=
  (verify_word (by decide : feasible 7 5 1 5 [0, 3, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 4] = true)).1
#print axioms submission10

theorem submission11 : Optimal 7 5 1 2 [0, 3, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission11

theorem submission12 : Valid 7 5 1 3 [0, 2, 6, 5, 4, 3, 1, 0, 2, 1, 6, 5, 4, 0, 6] :=
  (verify_word (by decide : feasible 7 5 1 3 [0, 2, 6, 5, 4, 3, 1, 0, 2, 1, 6, 5, 4, 0, 6] = true)).1
#print axioms submission12

theorem submission13 : Valid 7 5 1 3 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 4, 2, 1] :=
  (verify_word (by decide : feasible 7 5 1 3 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 4, 2, 1] = true)).1
#print axioms submission13

theorem submission14 : Valid 7 5 1 3 [3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 2, 0, 1, 6, 0] :=
  (verify_word (by decide : feasible 7 5 1 3 [3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 2, 0, 1, 6, 0] = true)).1
#print axioms submission14
