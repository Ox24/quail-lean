import Census.Catalogue
open Census.Catalogue
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def representatives : List Row := [
  ((1,2),[0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6]),
  ((1,3),[2, 2, 2, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6]),
  ((1,4),[0, 0, 0, 0, 0, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6]),
  ((1,5),[4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 1, 0, 5, 6])]

theorem catalogue : Complete 7 5 15 representatives :=
  certify (by decide)
#print axioms catalogue
