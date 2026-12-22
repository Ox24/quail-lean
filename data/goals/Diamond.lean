import Census.Directed
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

open Census.Directed

private def edges : Tournament.Word := [(0, 1), (1, 2), (0, 3), (3, 2)]

private def finalState : State := [3, 3, 3, 3]

private theorem advance (s : State) (k : Nat) {c0 c1 c2 c3 : Nat}
    (h0 : Node edges finalState (pull s (0, 1)) k c0)
    (h1 : Node edges finalState (pull s (1, 2)) k c1)
    (h2 : Node edges finalState (pull s (0, 3)) k c2)
    (h3 : Node edges finalState (pull s (3, 2)) k c3)
    (ne : s ≠ finalState) :
    Node edges finalState s (k+1) (c0+(c1+(c2+(c3+0)))) :=
  branch ne (tail_cons (e:=(0, 1)) (es:=[(1, 2), (0, 3), (3, 2)]) h0
      (tail_cons (e:=(1, 2)) (es:=[(0, 3), (3, 2)]) h1
      (tail_cons (e:=(0, 3)) (es:=[(3, 2)]) h2
      (tail_cons (e:=(3, 2)) (es:=[]) h3
      (tail_nil) (by decide)) (by decide)) (by decide)) (by decide))

private theorem node4 : Node edges finalState [0, 0, 3, 0] 2 0 :=
  Directed.none (by decide)

private theorem node5 : Node edges finalState [3, 3, 3, 0] 0 0 :=
  Directed.none (by decide)

private theorem node6 : Node edges finalState [0, 3, 3, 0] 0 0 :=
  Directed.none (by decide)

private theorem node7 : Node edges finalState [3, 3, 3, 3] 0 1 :=
  zero rfl

private theorem node8 : Node edges finalState [3, 3, 3, 0] 1 1 :=
  advance [3, 3, 3, 0] 0 node5 node5 node6 node7 (by decide)

private theorem node9 : Node edges finalState [0, 3, 3, 0] 1 0 :=
  Directed.none (by decide)

private theorem node10 : Node edges finalState [0, 3, 3, 3] 0 0 :=
  Directed.none (by decide)

private theorem node11 : Node edges finalState [0, 3, 3, 3] 1 2 :=
  advance [0, 3, 3, 3] 0 node7 node10 node7 node10 (by decide)

private theorem node12 : Node edges finalState [0, 3, 3, 0] 2 3 :=
  advance [0, 3, 3, 0] 1 node8 node9 node9 node11 (by decide)

private theorem node13 : Node edges finalState [0, 0, 3, 3] 1 0 :=
  Directed.none (by decide)

private theorem node14 : Node edges finalState [0, 0, 3, 3] 0 0 :=
  Directed.none (by decide)

private theorem node15 : Node edges finalState [3, 0, 3, 3] 0 0 :=
  Directed.none (by decide)

private theorem node16 : Node edges finalState [3, 0, 3, 3] 1 1 :=
  advance [3, 0, 3, 3] 0 node14 node7 node15 node15 (by decide)

private theorem node17 : Node edges finalState [0, 0, 3, 3] 2 3 :=
  advance [0, 0, 3, 3] 1 node13 node11 node16 node13 (by decide)

private theorem node18 : Node edges finalState [0, 0, 3, 0] 3 6 :=
  advance [0, 0, 3, 0] 2 node4 node12 node4 node17 (by decide)

theorem censusProof : ∃ w k, Directed.Optimum [(0,1),(1,2),(0,3),(3,2)] [2,2,2,2] w k :=
  ⟨[(3, 2), (0, 1), (1, 2)], 6, Directed.receipt (by decide) (by decide) node18⟩
#print axioms censusProof
