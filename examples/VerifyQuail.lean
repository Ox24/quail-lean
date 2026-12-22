import Census

/-!
Run `lake build` and `lake env lean examples/VerifyQuail.lean`.
The two certificates instantiate the same statement with independent sets of routes.
The parameter m starts at two, so the first tournament has five sites.
-/
open Census.Tournament

example : RankTwoMinimum := rank_two_minimum
example : RankTwoMinimum := local_minimum

-- Inspect both the precise quantifiers and the transitive axiom dependencies.
#print Census.Tournament.RankTwoMinimum
#print axioms Census.Tournament.rank_two_minimum
#print axioms Census.Tournament.local_minimum
#print axioms Census.Tournament.Continuation.sharp
#print axioms Census.MapCost.maximum
