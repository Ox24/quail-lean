import Census
open Census

def Target : Prop := ∃ w, MapCost.Best [0, 2, 1, 1] false w
