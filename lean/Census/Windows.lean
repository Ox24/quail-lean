import Census.Basic

/-!
Lower bound for displacements in increasing periodic lifts. Each window
starts at a selected position and ends just before the position selected
`a` steps later. Its length is a lower bound for every displacement in it.
At the selected positions we retain the stronger displacement bound from
the hypothesis `skip`. These contributions telescope across windows.
-/
namespace Census

def sumN (l : Nat) (f : Nat → Nat) : Nat := ((List.range l).map f).sum

def optimum (n r a q : Nat) : Nat :=
  a*(n-r) + (q-r%q)*(r/q)*(r/q) + (r%q)*(r/q+1)*(r/q+1)

private theorem sum_snoc (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Nat.add_assoc]

theorem sumN_succ (l : Nat) (f : Nat → Nat) : sumN (l+1) f = sumN l f + f l := by
  simp [sumN, List.range_succ, sum_snoc]

private theorem sum_period {r : Nat} {f : Nat → Nat} (hp : ∀ i, f (i+r) = f i)
    (u : Nat) : sumN (u+r) f = sumN u f + sumN r f := by
  induction u with
  | zero => simp [sumN]
  | succ u ih =>
    rw [Nat.succ_add, sumN_succ, sumN_succ u, hp, ih]
    omega

private theorem grows {f : Nat → Nat} (hf : ∀ i, f i < f (i+1))
    {i j : Nat} (h : i ≤ j) : f i + j ≤ f j + i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := hf (i+k)
    rw [← Nat.add_assoc i k 1]
    omega

private theorem sum_floor {u v t : Nat} {f : Nat → Nat} (h : u ≤ v)
    (lo : ∀ j, u ≤ j → j < v → t ≤ f j) :
    sumN u f + v*t ≤ sumN v f + u*t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have old := ih (fun j hj hj' => lo j hj (by omega))
    have last := lo (u+k) (by omega) (by omega)
    rw [← Nat.add_assoc, sumN_succ, Nat.succ_mul]
    omega

/-- Sum of the next `a` selected starting coordinates, including position `i`. -/
private def track (X U : Nat → Nat) (a i : Nat) : Nat :=
  sumN a (fun j => X (U (i+j)))

private theorem track_step (X U : Nat → Nat) (a i : Nat) :
    track X U a (i+1) + X (U i) = track X U a i + X (U (i+a)) := by
  unfold track
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [sumN_succ, sumN_succ a (fun j => X (U (i+j))), Nat.succ_add, Nat.add_succ i a]
    omega

private theorem track_period {X U : Nat → Nat} {n r p : Nat}
    (xper : ∀ i, X (i+r) = X i+n) (uper : ∀ i, U (i+p) = U i+r) (a : Nat) :
    track X U a p = track X U a 0 + a*n := by
  unfold track
  induction a with
  | zero => simp [sumN]
  | succ a ih =>
    rw [sumN_succ, sumN_succ a (fun j => X (U (0+j))), Nat.add_comm p a, uper, xper,
      Nat.zero_add, Nat.succ_mul, ih]
    omega

/-- Reserve the displacement between selected coordinates. The remaining
positions in each interval contribute at least `t` each. -/
private theorem reserve {X U D : Nat → Nat} {a s t : Nat}
    (ult : ∀ i, U i < U (i+1)) (hskip : ∀ i, X (U (i+a)) ≤ D (U i) + X (U i))
    (k : Nat) (lo : ∀ j, U s ≤ j → j < U (s+k) → t ≤ D j) :
    sumN (U s) D + track X U a (s+k) + U (s+k)*t ≤
      sumN (U (s+k)) D + track X U a s + U s*t + k*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := ult (s+k)
    have prev := ih (fun j hj hj' => lo j hj (Nat.lt_trans hj' step))
    have hs := grows ult (i := s) (j := s+k) (by omega)
    have tail := sum_floor (t := t) (f := D) (u := U (s+k)+1) (v := U (s+k+1))
      step (fun j hj hj' => lo j (by omega) hj')
    rw [sumN_succ, Nat.succ_mul] at tail
    have first := hskip (s+k)
    have roll := track_step X U a (s+k)
    rw [Nat.succ_mul, ← Nat.add_assoc s k 1]
    omega

/-- The line through the two consecutive integer squares at `c` and `c+1`
lies below all integer squares. -/
private theorem square_line (c t : Nat) : (2*c+1)*t ≤ t*t + c*(c+1) := by
  rw [Nat.two_mul]
  by_cases h : t ≤ c
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show c+1 ≤ t by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

private theorem balance_expand (b e c : Nat) :
    b*c*c + e*(c+1)*(c+1) + (b+e)*(c*(c+1)) = (2*c+1)*((b+e)*c+e) := by
  rw [Nat.two_mul]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

private theorem balance {r q : Nat} (hq : 0 < q) :
    (q-r%q)*(r/q)*(r/q) + (r%q)*(r/q+1)*(r/q+1) + q*((r/q)*(r/q+1)) =
      (2*(r/q)+1)*r := by
  have h := balance_expand (q-r%q) (r%q) (r/q)
  rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt r hq)), Nat.div_add_mod] at h
  exact h

/-- Sum the lower bounds for the first `k` consecutive windows. Each one
adds its length times `2*c+1-a` and the change in the selected coordinates,
with a correction of `c*(c+1)`. -/
private theorem sum_windows {X Y U : Nat → Nat} {a c : Nat}
    (hc : a ≤ c) (xlt : ∀ i, X i < X (i+1)) (ylt : ∀ i, Y i < Y (i+1))
    (ult : ∀ i, U i < U (i+1)) (skip : ∀ i, X (U (i+a)) ≤ Y (U i))
    (k : Nat) :
    sumN (U 0) (fun j => Y j - X j) + track X U a (a*k) + (2*c+1-a)*U (a*k) ≤
      sumN (U (a*k)) (fun j => Y j - X j) + track X U a 0 +
      (2*c+1-a)*U 0 + k*(c*(c+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let s := a*k
    let t := U (s+a) - U s
    have hlen : U s + t = U (s+a) := by
      have := grows ult (i := s) (j := s+a) (by omega)
      exact Nat.add_sub_of_le (by omega)
    have lo : ∀ j, U s ≤ j → j < U (s+a) → t ≤ Y j - X j := by
      intro j hj hj'
      have hx := grows xlt (Nat.le_of_lt hj')
      have hy := grows ylt hj
      have := skip s
      omega
    have hskip : ∀ i, X (U (i+a)) ≤ (Y (U i) - X (U i)) + X (U i) := by
      intro i
      have := skip i
      omega
    have block := reserve (D := fun j => Y j - X j) (s := s) ult hskip a lo
    have mul : U (s+a)*t = U s*t + t*t := by rw [← hlen, Nat.add_mul]
    have slope : (2*c+1-a)*U (s+a) + a*t = (2*c+1-a)*U s + (2*c+1)*t := by
      rw [← hlen, Nat.mul_add, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have sq := square_line c t
    rw [Nat.mul_succ a k, Nat.succ_mul k]
    unfold s at block mul slope
    omega

/-- The displacement of two strictly increasing lifts with a common period
is bounded below by the balanced cost whenever the selected indices move
ahead by at least `a` selections. -/
theorem window_bound {n r a q : Nat} (X Y U : Nat → Nat)
    (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) (hr : r < n)
    (xlt : ∀ i, X i < X (i+1)) (ylt : ∀ i, Y i < Y (i+1))
    (ult : ∀ i, U i < U (i+1)) (xper : ∀ i, X (i+r) = X i+n)
    (yper : ∀ i, Y (i+r) = Y i+n) (uper : ∀ i, U (i+a*q) = U i+r)
    (skip : ∀ i, X (U (i+a)) ≤ Y (U i)) :
    optimum n r a q ≤ sumN r (fun i => Y i - X i) := by
  have hc : a ≤ r/q := (Nat.le_div_iff_mul_le hq).mpr hs
  have disp : ∀ i, Y (i+r) - X (i+r) = Y i - X i := by
    intro i
    rw [yper, xper, Nat.add_sub_add_right]
  have hu : U (a*q) = U 0 + r := by simpa using uper 0
  have w := sum_windows hc xlt ylt ult skip q
  rw [track_period xper uper, hu, sum_period (f := fun i => Y i - X i) disp,
    Nat.mul_add] at w
  have slope : (2*(r/q)+1-a)*r + a*r = (2*(r/q)+1)*r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have bal := balance (r := r) hq
  have pos := Nat.mul_lt_mul_of_pos_left hr ha
  unfold optimum
  rw [Nat.mul_sub]
  omega

end Census
