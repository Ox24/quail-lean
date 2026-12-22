import Census
open Census

def Target : Prop := ∃ w, MapCost.Best [2, 1, 2] false w
