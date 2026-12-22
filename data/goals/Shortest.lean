import Census.Directed
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

open Census.Directed

private def edges : Tournament.Word := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]

private def finalState : State := [5, 2, 2, 5, 5]

private theorem advance (s : State) (k : Nat) {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat}
    (h0 : Node edges finalState (pull s (0, 1)) k c0)
    (h1 : Node edges finalState (pull s (0, 2)) k c1)
    (h2 : Node edges finalState (pull s (1, 2)) k c2)
    (h3 : Node edges finalState (pull s (1, 3)) k c3)
    (h4 : Node edges finalState (pull s (2, 3)) k c4)
    (h5 : Node edges finalState (pull s (2, 4)) k c5)
    (h6 : Node edges finalState (pull s (3, 4)) k c6)
    (h7 : Node edges finalState (pull s (3, 0)) k c7)
    (h8 : Node edges finalState (pull s (4, 0)) k c8)
    (h9 : Node edges finalState (pull s (4, 1)) k c9)
    (ne : s ≠ finalState) :
    Node edges finalState s (k+1) (c0+(c1+(c2+(c3+(c4+(c5+(c6+(c7+(c8+(c9+0)))))))))) :=
  branch ne (tail_cons (e:=(0, 1)) (es:=[(0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]) h0
      (tail_cons (e:=(0, 2)) (es:=[(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]) h1
      (tail_cons (e:=(1, 2)) (es:=[(1, 3), (2, 3), (2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]) h2
      (tail_cons (e:=(1, 3)) (es:=[(2, 3), (2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]) h3
      (tail_cons (e:=(2, 3)) (es:=[(2, 4), (3, 4), (3, 0), (4, 0), (4, 1)]) h4
      (tail_cons (e:=(2, 4)) (es:=[(3, 4), (3, 0), (4, 0), (4, 1)]) h5
      (tail_cons (e:=(3, 4)) (es:=[(3, 0), (4, 0), (4, 1)]) h6
      (tail_cons (e:=(3, 0)) (es:=[(4, 0), (4, 1)]) h7
      (tail_cons (e:=(4, 0)) (es:=[(4, 1)]) h8
      (tail_cons (e:=(4, 1)) (es:=[]) h9
      (tail_nil) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

private theorem node4 : Node edges finalState [2, 2, 0, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node5 : Node edges finalState [0, 2, 0, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node6 : Node edges finalState [2, 0, 0, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node7 : Node edges finalState [2, 2, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node8 : Node edges finalState [2, 2, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node9 : Node edges finalState [0, 2, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node10 : Node edges finalState [2, 0, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node11 : Node edges finalState [2, 5, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node12 : Node edges finalState [2, 2, 5, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node13 : Node edges finalState [2, 2, 0, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node14 : Node edges finalState [2, 2, 0, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node15 : Node edges finalState [2, 2, 0, 5, 5] 2 0 :=
  advance [2, 2, 0, 5, 5] 1 node8 node9 node10 node11 node12 node12 node8 node13 node14 node14 (by decide)

private theorem node16 : Node edges finalState [2, 2, 0, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node17 : Node edges finalState [2, 2, 0, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node18 : Node edges finalState [2, 2, 0, 0, 5] 3 0 :=
  advance [2, 2, 0, 0, 5] 2 node4 node5 node6 node6 node4 node7 node15 node16 node17 node17 (by decide)

private theorem node19 : Node edges finalState [0, 0, 0, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node20 : Node edges finalState [0, 2, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node21 : Node edges finalState [0, 0, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node22 : Node edges finalState [0, 5, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node23 : Node edges finalState [0, 2, 5, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node24 : Node edges finalState [0, 2, 0, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node25 : Node edges finalState [0, 2, 0, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node26 : Node edges finalState [0, 2, 0, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node27 : Node edges finalState [0, 2, 0, 5, 5] 2 0 :=
  advance [0, 2, 0, 5, 5] 1 node8 node9 node21 node22 node23 node23 node9 node24 node25 node26 (by decide)

private theorem node28 : Node edges finalState [0, 2, 0, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node29 : Node edges finalState [0, 2, 0, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node30 : Node edges finalState [0, 2, 0, 0, 5] 3 0 :=
  advance [0, 2, 0, 0, 5] 2 node4 node5 node19 node19 node5 node20 node27 node5 node28 node29 (by decide)

private theorem node31 : Node edges finalState [2, 0, 0, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node32 : Node edges finalState [2, 2, 5, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node33 : Node edges finalState [5, 2, 5, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node34 : Node edges finalState [5, 5, 5, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node35 : Node edges finalState [5, 0, 5, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node36 : Node edges finalState [5, 2, 0, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node37 : Node edges finalState [2, 2, 5, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node38 : Node edges finalState [5, 2, 5, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node39 : Node edges finalState [5, 5, 5, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node40 : Node edges finalState [5, 2, 5, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node41 : Node edges finalState [5, 2, 5, 5, 5] 1 0 :=
  advance [5, 2, 5, 5, 5] 0 node37 node38 node39 node39 node38 node38 node38 node38 node38 node40 (by decide)

private theorem node42 : Node edges finalState [5, 2, 5, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node43 : Node edges finalState [5, 2, 5, 0, 5] 2 0 :=
  advance [5, 2, 5, 0, 5] 1 node32 node33 node34 node35 node36 node33 node41 node41 node33 node42 (by decide)

private theorem node44 : Node edges finalState [2, 5, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node45 : Node edges finalState [2, 0, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node46 : Node edges finalState [2, 5, 5, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node47 : Node edges finalState [2, 2, 5, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node48 : Node edges finalState [2, 2, 5, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node49 : Node edges finalState [2, 2, 5, 5, 5] 2 0 :=
  advance [2, 2, 5, 5, 5] 1 node12 node41 node46 node46 node12 node12 node12 node47 node48 node48 (by decide)

private theorem node50 : Node edges finalState [2, 2, 5, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node51 : Node edges finalState [2, 2, 5, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node52 : Node edges finalState [2, 2, 5, 0, 5] 3 0 :=
  advance [2, 2, 5, 0, 5] 2 node7 node43 node44 node45 node4 node7 node49 node50 node51 node51 (by decide)

private theorem node53 : Node edges finalState [2, 0, 0, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node54 : Node edges finalState [2, 5, 0, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node55 : Node edges finalState [2, 2, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node56 : Node edges finalState [2, 2, 0, 5, 5] 3 0 :=
  advance [2, 2, 0, 5, 5] 2 node15 node27 node53 node54 node49 node49 node15 node16 node55 node55 (by decide)

private theorem node57 : Node edges finalState [0, 2, 0, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node58 : Node edges finalState [2, 0, 0, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node59 : Node edges finalState [2, 2, 2, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node60 : Node edges finalState [2, 2, 2, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node61 : Node edges finalState [2, 5, 2, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node62 : Node edges finalState [2, 2, 2, 2, 5] 0 0 :=
  Directed.none (by decide)

private theorem node63 : Node edges finalState [2, 2, 2, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node64 : Node edges finalState [2, 2, 2, 5, 5] 1 0 :=
  advance [2, 2, 2, 5, 5] 0 node60 node60 node60 node61 node37 node37 node60 node62 node63 node63 (by decide)

private theorem node65 : Node edges finalState [2, 2, 2, 2, 2] 1 0 :=
  Directed.none (by decide)

private theorem node66 : Node edges finalState [2, 2, 2, 2, 5] 2 0 :=
  advance [2, 2, 2, 2, 5] 1 node59 node59 node59 node59 node59 node47 node64 node59 node65 node65 (by decide)

private theorem node67 : Node edges finalState [2, 2, 0, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node68 : Node edges finalState [2, 2, 0, 2, 5] 3 0 :=
  advance [2, 2, 0, 2, 5] 2 node16 node57 node58 node16 node66 node50 node15 node16 node67 node67 (by decide)

private theorem node69 : Node edges finalState [2, 2, 0, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node70 : Node edges finalState [2, 2, 0, 0, 5] 4 0 :=
  advance [2, 2, 0, 0, 5] 3 node18 node30 node31 node31 node18 node52 node56 node68 node69 node69 (by decide)

private theorem node71 : Node edges finalState [0, 0, 0, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node72 : Node edges finalState [0, 5, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node73 : Node edges finalState [0, 0, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node74 : Node edges finalState [0, 5, 5, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node75 : Node edges finalState [0, 2, 5, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node76 : Node edges finalState [0, 2, 5, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node77 : Node edges finalState [0, 2, 5, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node78 : Node edges finalState [0, 2, 5, 5, 5] 2 0 :=
  advance [0, 2, 5, 5, 5] 1 node12 node41 node74 node74 node23 node23 node23 node75 node76 node77 (by decide)

private theorem node79 : Node edges finalState [0, 2, 5, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node80 : Node edges finalState [0, 2, 5, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node81 : Node edges finalState [0, 2, 5, 0, 5] 3 0 :=
  advance [0, 2, 5, 0, 5] 2 node7 node43 node72 node73 node5 node20 node78 node20 node79 node80 (by decide)

private theorem node82 : Node edges finalState [0, 0, 0, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node83 : Node edges finalState [0, 5, 0, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node84 : Node edges finalState [0, 2, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node85 : Node edges finalState [0, 2, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node86 : Node edges finalState [0, 2, 0, 5, 5] 3 0 :=
  advance [0, 2, 0, 5, 5] 2 node15 node27 node82 node83 node78 node78 node27 node5 node84 node85 (by decide)

private theorem node87 : Node edges finalState [0, 2, 0, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node88 : Node edges finalState [0, 2, 0, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node89 : Node edges finalState [0, 2, 0, 0, 5] 4 0 :=
  advance [0, 2, 0, 0, 5] 3 node18 node30 node71 node71 node30 node81 node86 node30 node87 node88 (by decide)

private theorem node90 : Node edges finalState [2, 0, 5, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node91 : Node edges finalState [2, 0, 5, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node92 : Node edges finalState [2, 0, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node93 : Node edges finalState [2, 0, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node94 : Node edges finalState [2, 0, 0, 5, 5] 3 0 :=
  advance [2, 0, 0, 5, 5] 2 node82 node82 node53 node54 node91 node91 node53 node58 node92 node93 (by decide)

private theorem node95 : Node edges finalState [2, 0, 0, 2, 5] 3 0 :=
  Directed.none (by decide)

private theorem node96 : Node edges finalState [2, 0, 0, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node97 : Node edges finalState [2, 0, 0, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node98 : Node edges finalState [2, 0, 0, 0, 5] 4 0 :=
  advance [2, 0, 0, 0, 5] 3 node71 node71 node31 node31 node31 node90 node94 node95 node96 node97 (by decide)

private theorem node99 : Node edges finalState [5, 5, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node100 : Node edges finalState [5, 0, 5, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node101 : Node edges finalState [2, 2, 0, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node102 : Node edges finalState [5, 0, 0, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node103 : Node edges finalState [2, 2, 0, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node104 : Node edges finalState [0, 2, 0, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node105 : Node edges finalState [5, 0, 0, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node106 : Node edges finalState [5, 5, 0, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node107 : Node edges finalState [5, 2, 0, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node108 : Node edges finalState [5, 2, 0, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node109 : Node edges finalState [5, 2, 0, 5, 5] 1 0 :=
  advance [5, 2, 0, 5, 5] 0 node103 node104 node105 node106 node38 node38 node107 node107 node107 node108 (by decide)

private theorem node110 : Node edges finalState [5, 2, 0, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node111 : Node edges finalState [5, 2, 0, 0, 5] 2 0 :=
  advance [5, 2, 0, 0, 5] 1 node101 node24 node102 node102 node36 node33 node109 node109 node36 node110 (by decide)

private theorem node112 : Node edges finalState [5, 5, 5, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node113 : Node edges finalState [5, 2, 5, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node114 : Node edges finalState [5, 2, 5, 5, 5] 2 0 :=
  advance [5, 2, 5, 5, 5] 1 node12 node41 node112 node112 node41 node41 node41 node41 node41 node113 (by decide)

private theorem node115 : Node edges finalState [5, 2, 5, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node116 : Node edges finalState [5, 2, 5, 0, 5] 3 0 :=
  advance [5, 2, 5, 0, 5] 2 node7 node43 node99 node100 node111 node43 node114 node114 node43 node115 (by decide)

private theorem node117 : Node edges finalState [2, 5, 5, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node118 : Node edges finalState [2, 5, 5, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node119 : Node edges finalState [2, 2, 5, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node120 : Node edges finalState [2, 2, 5, 5, 5] 3 0 :=
  advance [2, 2, 5, 5, 5] 2 node49 node114 node118 node118 node49 node49 node49 node50 node119 node119 (by decide)

private theorem node121 : Node edges finalState [5, 2, 5, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node122 : Node edges finalState [5, 5, 5, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node123 : Node edges finalState [5, 2, 2, 2, 5] 0 0 :=
  Directed.none (by decide)

private theorem node124 : Node edges finalState [5, 2, 5, 2, 5] 0 0 :=
  Directed.none (by decide)

private theorem node125 : Node edges finalState [5, 2, 2, 5, 5] 0 1 :=
  zero rfl

private theorem node126 : Node edges finalState [5, 2, 2, 2, 2] 0 0 :=
  Directed.none (by decide)

private theorem node127 : Node edges finalState [5, 2, 2, 2, 5] 1 2 :=
  advance [5, 2, 2, 2, 5] 0 node62 node62 node123 node123 node123 node124 node125 node125 node123 node126 (by decide)

private theorem node128 : Node edges finalState [5, 2, 5, 2, 2] 1 0 :=
  Directed.none (by decide)

private theorem node129 : Node edges finalState [5, 2, 5, 2, 5] 2 2 :=
  advance [5, 2, 5, 2, 5] 1 node47 node121 node122 node121 node127 node121 node41 node41 node121 node128 (by decide)

private theorem node130 : Node edges finalState [2, 5, 5, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node131 : Node edges finalState [2, 2, 5, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node132 : Node edges finalState [2, 2, 5, 2, 5] 3 2 :=
  advance [2, 2, 5, 2, 5] 2 node50 node129 node130 node50 node66 node50 node49 node50 node131 node131 (by decide)

private theorem node133 : Node edges finalState [2, 2, 5, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node134 : Node edges finalState [2, 2, 5, 0, 5] 4 2 :=
  advance [2, 2, 5, 0, 5] 3 node52 node116 node117 node90 node18 node52 node120 node132 node133 node133 (by decide)

private theorem node135 : Node edges finalState [5, 5, 0, 5, 5] 2 0 :=
  dead 2 (by decide)

private theorem node136 : Node edges finalState [2, 5, 0, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node137 : Node edges finalState [2, 5, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node138 : Node edges finalState [2, 5, 0, 5, 5] 3 0 :=
  advance [2, 5, 0, 5, 5] 2 node135 node83 node53 node54 node118 node118 node54 node136 node137 node54 (by decide)

private theorem node139 : Node edges finalState [2, 2, 2, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node140 : Node edges finalState [2, 5, 2, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node141 : Node edges finalState [2, 2, 2, 5, 2] 2 0 :=
  advance [2, 2, 2, 5, 2] 1 node139 node139 node139 node140 node48 node139 node65 node65 node139 node139 (by decide)

private theorem node142 : Node edges finalState [2, 2, 0, 5, 2] 3 0 :=
  advance [2, 2, 0, 5, 2] 2 node55 node85 node92 node137 node119 node141 node67 node67 node55 node55 (by decide)

private theorem node143 : Node edges finalState [2, 2, 0, 5, 5] 4 0 :=
  advance [2, 2, 0, 5, 5] 3 node56 node86 node94 node138 node120 node120 node56 node68 node142 node142 (by decide)

private theorem node144 : Node edges finalState [0, 0, 0, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node145 : Node edges finalState [0, 2, 2, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node146 : Node edges finalState [0, 2, 5, 2, 5] 1 0 :=
  Directed.none (by decide)

private theorem node147 : Node edges finalState [0, 2, 2, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node148 : Node edges finalState [0, 5, 2, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node149 : Node edges finalState [0, 2, 5, 5, 5] 0 0 :=
  Directed.none (by decide)

private theorem node150 : Node edges finalState [0, 2, 2, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node151 : Node edges finalState [0, 2, 2, 5, 0] 0 0 :=
  Directed.none (by decide)

private theorem node152 : Node edges finalState [0, 2, 2, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node153 : Node edges finalState [0, 2, 2, 5, 5] 1 0 :=
  advance [0, 2, 2, 5, 5] 0 node60 node60 node147 node148 node149 node149 node147 node150 node151 node152 (by decide)

private theorem node154 : Node edges finalState [0, 2, 2, 0, 5] 1 0 :=
  Directed.none (by decide)

private theorem node155 : Node edges finalState [0, 2, 2, 2, 0] 1 0 :=
  Directed.none (by decide)

private theorem node156 : Node edges finalState [0, 2, 2, 2, 2] 1 0 :=
  Directed.none (by decide)

private theorem node157 : Node edges finalState [0, 2, 2, 2, 5] 2 0 :=
  advance [0, 2, 2, 2, 5] 1 node59 node59 node145 node145 node145 node146 node153 node154 node155 node156 (by decide)

private theorem node158 : Node edges finalState [0, 2, 5, 2, 5] 2 0 :=
  Directed.none (by decide)

private theorem node159 : Node edges finalState [0, 2, 0, 2, 0] 2 0 :=
  Directed.none (by decide)

private theorem node160 : Node edges finalState [0, 2, 0, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node161 : Node edges finalState [0, 2, 0, 2, 5] 3 0 :=
  advance [0, 2, 0, 2, 5] 2 node16 node57 node144 node57 node157 node158 node27 node5 node159 node160 (by decide)

private theorem node162 : Node edges finalState [2, 5, 2, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node163 : Node edges finalState [2, 2, 2, 5, 5] 2 0 :=
  advance [2, 2, 2, 5, 5] 1 node64 node64 node64 node162 node12 node12 node64 node59 node139 node139 (by decide)

private theorem node164 : Node edges finalState [2, 2, 2, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node165 : Node edges finalState [2, 2, 2, 2, 5] 3 0 :=
  advance [2, 2, 2, 2, 5] 2 node66 node66 node66 node66 node66 node50 node163 node66 node164 node164 (by decide)

private theorem node166 : Node edges finalState [2, 2, 0, 2, 2] 3 0 :=
  Directed.none (by decide)

private theorem node167 : Node edges finalState [2, 2, 0, 2, 5] 4 2 :=
  advance [2, 2, 0, 2, 5] 3 node68 node161 node95 node68 node165 node132 node56 node68 node166 node166 (by decide)

private theorem node168 : Node edges finalState [2, 2, 0, 0, 2] 4 0 :=
  dead 5 (by decide)

private theorem node169 : Node edges finalState [2, 2, 0, 0, 5] 5 4 :=
  advance [2, 2, 0, 0, 5] 4 node70 node89 node98 node98 node70 node134 node143 node167 node168 node168 (by decide)

private theorem node170 : Node edges finalState [0, 0, 0, 0, 5] 4 0 :=
  dead 2 (by decide)

private theorem node171 : Node edges finalState [0, 5, 5, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node172 : Node edges finalState [0, 0, 5, 0, 5] 3 0 :=
  Directed.none (by decide)

private theorem node173 : Node edges finalState [0, 5, 5, 5, 5] 2 0 :=
  Directed.none (by decide)

private theorem node174 : Node edges finalState [0, 2, 5, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node175 : Node edges finalState [0, 2, 5, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node176 : Node edges finalState [0, 2, 5, 5, 5] 3 0 :=
  advance [0, 2, 5, 5, 5] 2 node49 node114 node173 node173 node78 node78 node78 node20 node174 node175 (by decide)

private theorem node177 : Node edges finalState [0, 2, 5, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node178 : Node edges finalState [0, 2, 5, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node179 : Node edges finalState [0, 2, 5, 0, 5] 4 0 :=
  advance [0, 2, 5, 0, 5] 3 node52 node116 node171 node172 node30 node81 node176 node81 node177 node178 (by decide)

private theorem node180 : Node edges finalState [0, 0, 0, 5, 5] 3 0 :=
  dead 2 (by decide)

private theorem node181 : Node edges finalState [0, 5, 0, 5, 5] 3 0 :=
  dead 2 (by decide)

private theorem node182 : Node edges finalState [2, 2, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node183 : Node edges finalState [0, 0, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node184 : Node edges finalState [0, 5, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node185 : Node edges finalState [0, 2, 0, 5, 0] 3 0 :=
  advance [0, 2, 0, 5, 0] 2 node182 node84 node183 node184 node174 node84 node28 node28 node84 node85 (by decide)

private theorem node186 : Node edges finalState [0, 0, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node187 : Node edges finalState [0, 5, 0, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node188 : Node edges finalState [0, 2, 2, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node189 : Node edges finalState [0, 5, 2, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node190 : Node edges finalState [0, 2, 2, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node191 : Node edges finalState [0, 2, 2, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node192 : Node edges finalState [0, 2, 2, 5, 2] 2 0 :=
  advance [0, 2, 2, 5, 2] 1 node139 node139 node188 node189 node77 node188 node156 node190 node191 node188 (by decide)

private theorem node193 : Node edges finalState [0, 2, 0, 5, 2] 3 0 :=
  advance [0, 2, 0, 5, 2] 2 node55 node85 node186 node187 node175 node192 node160 node29 node84 node85 (by decide)

private theorem node194 : Node edges finalState [0, 2, 0, 5, 5] 4 0 :=
  advance [0, 2, 0, 5, 5] 3 node56 node86 node180 node181 node176 node176 node86 node30 node185 node193 (by decide)

private theorem node195 : Node edges finalState [0, 2, 0, 0, 0] 4 0 :=
  dead 5 (by decide)

private theorem node196 : Node edges finalState [0, 2, 0, 0, 2] 4 0 :=
  dead 5 (by decide)

private theorem node197 : Node edges finalState [0, 2, 0, 0, 5] 5 0 :=
  advance [0, 2, 0, 0, 5] 4 node70 node89 node170 node170 node89 node179 node194 node89 node195 node196 (by decide)

private theorem node198 : Node edges finalState [0, 0, 0, 0, 5] 5 0 :=
  dead 2 (by decide)

private theorem node199 : Node edges finalState [5, 5, 5, 0, 5] 3 0 :=
  dead 2 (by decide)

private theorem node200 : Node edges finalState [5, 0, 5, 0, 5] 3 0 :=
  dead 2 (by decide)

private theorem node201 : Node edges finalState [5, 0, 0, 0, 5] 2 0 :=
  Directed.none (by decide)

private theorem node202 : Node edges finalState [5, 0, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node203 : Node edges finalState [5, 5, 0, 5, 5] 1 0 :=
  Directed.none (by decide)

private theorem node204 : Node edges finalState [5, 2, 0, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node205 : Node edges finalState [5, 2, 0, 5, 5] 2 0 :=
  advance [5, 2, 0, 5, 5] 1 node8 node9 node202 node203 node41 node41 node109 node109 node109 node204 (by decide)

private theorem node206 : Node edges finalState [5, 2, 0, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node207 : Node edges finalState [5, 2, 0, 0, 5] 3 0 :=
  advance [5, 2, 0, 0, 5] 2 node4 node5 node201 node201 node111 node43 node205 node205 node111 node206 (by decide)

private theorem node208 : Node edges finalState [5, 5, 5, 5, 5] 2 0 :=
  dead 2 (by decide)

private theorem node209 : Node edges finalState [5, 5, 5, 5, 2] 1 0 :=
  Directed.none (by decide)

private theorem node210 : Node edges finalState [5, 2, 2, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node211 : Node edges finalState [5, 5, 2, 5, 2] 0 0 :=
  Directed.none (by decide)

private theorem node212 : Node edges finalState [5, 2, 2, 5, 2] 1 1 :=
  advance [5, 2, 2, 5, 2] 0 node63 node63 node210 node211 node40 node210 node126 node210 node125 node210 (by decide)

private theorem node213 : Node edges finalState [5, 2, 5, 5, 2] 2 1 :=
  advance [5, 2, 5, 5, 2] 1 node48 node113 node209 node209 node113 node212 node128 node113 node41 node113 (by decide)

private theorem node214 : Node edges finalState [5, 2, 5, 5, 5] 3 1 :=
  advance [5, 2, 5, 5, 5] 2 node49 node114 node208 node208 node114 node114 node114 node114 node114 node213 (by decide)

private theorem node215 : Node edges finalState [5, 5, 5, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node216 : Node edges finalState [5, 0, 5, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node217 : Node edges finalState [2, 2, 2, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node218 : Node edges finalState [5, 2, 2, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node219 : Node edges finalState [5, 0, 2, 0, 2] 1 0 :=
  Directed.none (by decide)

private theorem node220 : Node edges finalState [5, 2, 2, 2, 2] 1 0 :=
  Directed.none (by decide)

private theorem node221 : Node edges finalState [2, 2, 2, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node222 : Node edges finalState [5, 2, 2, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node223 : Node edges finalState [5, 0, 2, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node224 : Node edges finalState [5, 2, 0, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node225 : Node edges finalState [5, 2, 5, 0, 5] 0 0 :=
  Directed.none (by decide)

private theorem node226 : Node edges finalState [5, 2, 2, 0, 2] 0 0 :=
  Directed.none (by decide)

private theorem node227 : Node edges finalState [5, 2, 2, 0, 5] 1 2 :=
  advance [5, 2, 2, 0, 5] 0 node221 node221 node222 node223 node224 node225 node125 node125 node222 node226 (by decide)

private theorem node228 : Node edges finalState [5, 2, 2, 0, 2] 2 3 :=
  advance [5, 2, 2, 0, 2] 1 node217 node217 node218 node219 node110 node218 node220 node212 node227 node218 (by decide)

private theorem node229 : Node edges finalState [5, 2, 5, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node230 : Node edges finalState [5, 2, 5, 0, 2] 3 4 :=
  advance [5, 2, 5, 0, 2] 2 node51 node115 node215 node216 node206 node228 node229 node213 node43 node115 (by decide)

private theorem node231 : Node edges finalState [5, 2, 5, 0, 5] 4 6 :=
  advance [5, 2, 5, 0, 5] 3 node52 node116 node199 node200 node207 node116 node214 node214 node116 node230 (by decide)

private theorem node232 : Node edges finalState [0, 5, 5, 0, 5] 4 0 :=
  dead 2 (by decide)

private theorem node233 : Node edges finalState [0, 0, 5, 0, 5] 4 0 :=
  dead 2 (by decide)

private theorem node234 : Node edges finalState [0, 5, 5, 5, 5] 3 0 :=
  dead 2 (by decide)

private theorem node235 : Node edges finalState [2, 2, 5, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node236 : Node edges finalState [2, 2, 5, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node237 : Node edges finalState [5, 2, 5, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node238 : Node edges finalState [5, 5, 5, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node239 : Node edges finalState [5, 2, 0, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node240 : Node edges finalState [5, 2, 5, 0, 0] 1 0 :=
  Directed.none (by decide)

private theorem node241 : Node edges finalState [5, 2, 5, 5, 0] 2 0 :=
  advance [5, 2, 5, 5, 0] 1 node236 node237 node238 node238 node237 node239 node240 node237 node41 node113 (by decide)

private theorem node242 : Node edges finalState [0, 5, 5, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node243 : Node edges finalState [0, 2, 5, 5, 0] 3 0 :=
  advance [0, 2, 5, 5, 0] 2 node235 node241 node242 node242 node174 node84 node79 node79 node174 node175 (by decide)

private theorem node244 : Node edges finalState [0, 5, 5, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node245 : Node edges finalState [0, 2, 5, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node246 : Node edges finalState [0, 2, 5, 5, 2] 3 1 :=
  advance [0, 2, 5, 5, 2] 2 node119 node213 node244 node244 node175 node192 node245 node80 node174 node175 (by decide)

private theorem node247 : Node edges finalState [0, 2, 5, 5, 5] 4 2 :=
  advance [0, 2, 5, 5, 5] 3 node120 node214 node234 node234 node176 node176 node176 node81 node243 node246 (by decide)

private theorem node248 : Node edges finalState [2, 2, 5, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node249 : Node edges finalState [2, 2, 5, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node250 : Node edges finalState [5, 2, 5, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node251 : Node edges finalState [5, 5, 5, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node252 : Node edges finalState [5, 0, 5, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node253 : Node edges finalState [5, 2, 0, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node254 : Node edges finalState [5, 2, 5, 0, 0] 3 0 :=
  advance [5, 2, 5, 0, 0] 2 node249 node250 node251 node252 node253 node253 node250 node241 node43 node115 (by decide)

private theorem node255 : Node edges finalState [0, 5, 5, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node256 : Node edges finalState [0, 0, 5, 0, 0] 3 0 :=
  Directed.none (by decide)

private theorem node257 : Node edges finalState [0, 2, 5, 0, 0] 4 0 :=
  advance [0, 2, 5, 0, 0] 3 node248 node254 node255 node256 node87 node87 node177 node177 node177 node178 (by decide)

private theorem node258 : Node edges finalState [0, 5, 5, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node259 : Node edges finalState [0, 0, 5, 0, 2] 3 0 :=
  Directed.none (by decide)

private theorem node260 : Node edges finalState [0, 2, 2, 0, 2] 3 0 :=
  dead 5 (by decide)

private theorem node261 : Node edges finalState [0, 2, 5, 2, 2] 3 0 :=
  Directed.none (by decide)

private theorem node262 : Node edges finalState [0, 2, 5, 0, 2] 4 4 :=
  advance [0, 2, 5, 0, 2] 3 node133 node230 node258 node259 node88 node260 node261 node178 node177 node178 (by decide)

private theorem node263 : Node edges finalState [0, 2, 5, 0, 5] 5 14 :=
  advance [0, 2, 5, 0, 5] 4 node134 node231 node232 node233 node89 node179 node247 node179 node257 node262 (by decide)

private theorem node264 : Node edges finalState [0, 0, 0, 5, 5] 4 0 :=
  dead 2 (by decide)

private theorem node265 : Node edges finalState [0, 5, 0, 5, 5] 4 0 :=
  dead 2 (by decide)

private theorem node266 : Node edges finalState [2, 5, 0, 5, 0] 2 0 :=
  Directed.none (by decide)

private theorem node267 : Node edges finalState [2, 2, 0, 0, 0] 2 0 :=
  Directed.none (by decide)

private theorem node268 : Node edges finalState [2, 2, 0, 2, 0] 2 0 :=
  Directed.none (by decide)

private theorem node269 : Node edges finalState [2, 2, 0, 5, 0] 3 0 :=
  advance [2, 2, 0, 5, 0] 2 node182 node84 node93 node266 node235 node182 node267 node268 node55 node55 (by decide)

private theorem node270 : Node edges finalState [0, 0, 0, 5, 0] 3 0 :=
  Directed.none (by decide)

private theorem node271 : Node edges finalState [0, 5, 0, 5, 0] 3 0 :=
  Directed.none (by decide)

private theorem node272 : Node edges finalState [0, 2, 0, 5, 0] 4 0 :=
  advance [0, 2, 0, 5, 0] 3 node269 node185 node270 node271 node243 node185 node87 node87 node185 node193 (by decide)

private theorem node273 : Node edges finalState [0, 0, 0, 5, 2] 3 0 :=
  Directed.none (by decide)

private theorem node274 : Node edges finalState [0, 5, 0, 5, 2] 3 0 :=
  Directed.none (by decide)

private theorem node275 : Node edges finalState [0, 5, 2, 5, 2] 2 0 :=
  Directed.none (by decide)

private theorem node276 : Node edges finalState [0, 2, 2, 2, 2] 2 0 :=
  Directed.none (by decide)

private theorem node277 : Node edges finalState [0, 2, 2, 0, 2] 2 0 :=
  Directed.none (by decide)

private theorem node278 : Node edges finalState [2, 2, 2, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node279 : Node edges finalState [0, 5, 2, 5, 0] 1 0 :=
  Directed.none (by decide)

private theorem node280 : Node edges finalState [0, 2, 2, 0, 0] 1 0 :=
  Directed.none (by decide)

private theorem node281 : Node edges finalState [0, 2, 2, 5, 0] 2 0 :=
  advance [0, 2, 2, 5, 0] 1 node278 node278 node191 node279 node76 node25 node280 node280 node191 node188 (by decide)

private theorem node282 : Node edges finalState [0, 2, 2, 5, 2] 3 0 :=
  advance [0, 2, 2, 5, 2] 2 node141 node141 node192 node275 node175 node192 node276 node277 node281 node192 (by decide)

private theorem node283 : Node edges finalState [0, 2, 0, 2, 2] 3 0 :=
  Directed.none (by decide)

private theorem node284 : Node edges finalState [0, 2, 0, 5, 2] 4 1 :=
  advance [0, 2, 0, 5, 2] 3 node142 node193 node273 node274 node246 node282 node283 node88 node185 node193 (by decide)

private theorem node285 : Node edges finalState [0, 2, 0, 5, 5] 5 5 :=
  advance [0, 2, 0, 5, 5] 4 node143 node194 node264 node265 node247 node247 node194 node89 node272 node284 (by decide)

private theorem node286 : Node edges finalState [0, 2, 0, 0, 0] 5 0 :=
  dead 5 (by decide)

private theorem node287 : Node edges finalState [0, 2, 0, 0, 2] 5 0 :=
  dead 5 (by decide)

private theorem node288 : Node edges finalState [0, 2, 0, 0, 5] 6 23 :=
  advance [0, 2, 0, 0, 5] 5 node169 node197 node198 node198 node197 node263 node285 node197 node286 node287 (by decide)

theorem censusProof : ∃ w k, Directed.Optimum [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,0),(4,0),(4,1)] [4,1,1,4,4] w k :=
  ⟨[(3, 4), (2, 3), (0, 2), (3, 0), (2, 4), (0, 1)], 23, Directed.receipt (by decide) (by decide) node288⟩
#print axioms censusProof
