import Census
open Census

def Target : Prop := ∃ w, MapCost.Best [1, 1, 2, 3] true w
