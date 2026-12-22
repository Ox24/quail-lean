import Census
open Census

def Target : Prop :=
  ∃ w k, Directed.Optimum [(0,1),(1,2),(0,3),(3,2)] [2,2,2,2] w k
