import Census.TourCases

/-! Concrete witnesses for the three obligations. The general CLI goal
imports TourCases alone so it still has to supply its own routes. -/
namespace Census.Tournament

/-- Schedules from the three independently dispatched workers. -/
theorem rank_two_minimum : RankTwoMinimum :=
  of_routes [(1, 2), (0, 1), (1, 3), (2, 0)]
    [(1, 2), (2, 3), (0, 1), (1, 2)]
    [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3)] (by decide) (by decide) (by decide)

/-- Three locally synthesized shortest suffixes. -/
theorem local_minimum : RankTwoMinimum :=
  of_routes [(1, 2), (0, 1), (1, 3), (2, 0)]
    [(1, 2), (0, 1), (2, 3), (1, 2)]
    [(1, 2), (0, 1), (1, 3), (2, 4)] (by decide) (by decide) (by decide)

end Census.Tournament
