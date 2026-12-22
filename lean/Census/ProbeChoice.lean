import Census.Probes

namespace Census.Probe

/-- Last residue coprime to 30 at or before r (for r ≥ 7). -/
def skipIndex (r : Nat) : Nat :=
  let i := r % 30
  if i = 0 then r-1 else
  if i < 7 then r-i+1 else
  if i < 11 then r-i+7 else
  if i < 13 then r-i+11 else
  if i < 17 then r-i+13 else
  if i < 19 then r-i+17 else
  if i < 23 then r-i+19 else
  if i < 29 then r-i+23 else r

theorem skipIndex_safe {r : Nat} (hr : 7 ≤ r) : Safe r (skipIndex r) := by
  unfold Safe skipIndex
  simp only
  repeat' first | split | omega

end Census.Probe
