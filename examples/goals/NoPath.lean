import Census
open Census

def Target : Prop :=
  ∃ w k, Directed.Optimum [(0,1),(1,2),(2,3)] [3,0,3,3] w k
