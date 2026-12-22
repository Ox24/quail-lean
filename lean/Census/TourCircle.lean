import Census.TourCore

/-! Local coordinates for the regular clockwise tournament. -/
namespace Census.Tournament

abbrev order (m : Nat) := 2*m+1

/-- An arc advances between one and m steps clockwise. -/
def circle (m : Nat) : Graph := fun x y =>
  x < order m ∧ y < order m ∧ ((x < y ∧ y ≤ x+m) ∨ y+m < x)

def dist (m x y : Nat) := if x ≤ y then y-x else order m+y-x

variable {m x y z t a b : Nat} {f : Nat → Nat}

theorem dist_lt (hx : x < order m) (hy : y < order m) :
    dist m x y < order m := by
  unfold dist order at *
  split <;> omega

theorem dist_zero (hx : x < order m) (_hy : y < order m) :
    dist m x y = 0 ↔ y = x := by
  unfold dist order at *
  split <;> omega

theorem site (hx : x < order m) (ht : t < order m) :
    ∃ y, y < order m ∧ dist m x y = t := by
  unfold order at *
  by_cases lt : x+t < 2*m+1
  · exact ⟨x+t,lt,by simp [dist]; omega⟩
  refine ⟨x+t-(2*m+1),by omega,?_⟩
  unfold dist order
  split <;> omega

theorem locate (hx : x < order m) (hy : y < order m) (hz : z < order m) :
    circle m y z ↔
      (dist m x y < dist m x z ∧ dist m x z ≤ dist m x y+m) ∨
      dist m x z + m < dist m x y := by
  unfold circle dist order at *
  split <;> split <;> omega

theorem at_origin (hx : x < order m) (hy : y < order m) :
    circle m x y ↔ 0 < dist m x y ∧ dist m x y ≤ m := by
  rw [locate hx hx hy, (dist_zero hx hx).mpr rfl]
  omega

theorem identify (hx : x < order m) (hy : y < order m) (hz : z < order m)
    (same : dist m x y = dist m x z) : y = z := by
  unfold dist order at *
  split at same <;> split at same <;> omega

theorem two_steps (hx : x < order m) (hy : y < order m)
    (ne : x ≠ y) (far : ¬ circle m x y) :
    ∃ z, circle m x z ∧ circle m z y ∧ dist m x z = m := by
  have above := mt (at_origin hx hy).mpr far
  have pos := mt (dist_zero hx hy).mp (Ne.symm ne)
  have bound := dist_lt hx hy
  obtain ⟨z,hz,dz⟩ := site hx (show m < order m by unfold order; omega)
  unfold order at bound
  refine ⟨z,(at_origin hx hz).mpr (by omega),(locate hx hz hy).mpr (by omega),dz⟩

theorem circle_strong (m : Nat) : Strong (order m) (circle m) where
  bound := fun e => ⟨e.1,e.2.1⟩
  asymm := by intro i j e r; unfold circle at *; omega
  total := by intro i j hi hj ne; unfold circle; omega
  cross := by
    rintro S ⟨i,hi,si⟩ ⟨j,hj,sj⟩
    by_cases ij : circle m i j
    · exact ⟨i,j,si,sj,ij⟩
    have ne : i ≠ j := by intro e; subst i; contradiction
    obtain ⟨k,ik,kj,_⟩ := two_steps hi hj ne ij
    by_cases sk : S k
    · exact ⟨k,j,sk,sj,kj⟩
    exact ⟨i,k,si,sk,ik⟩

def Easy (m : Nat) (f : Nat → Nat) (a : Nat) : Prop :=
  ∃ x, Root (order m) (circle m) f a x ∧ (x = a ∨ circle m x a)

/-- If no root can finish directly, the last root clockwise from the
target has its entire outgoing semicircle in the other colour. -/
theorem terminal (ha : a < order m) (ne : ∃ z, z < order m ∧ f z = a)
    (hardCase : ¬ Easy m f a) :
    ∃ x, Root (order m) (circle m) f a x ∧ circle m a x ∧
      ∀ y, circle m x y → f y ≠ a := by
  have h := circle_strong m
  have behind {u : Nat} (ru : Root (order m) (circle m) f a u) : circle m a u := by
    by_cases eq : u = a
    · exact False.elim (hardCase ⟨u,ru,Or.inl eq⟩)
    exact (h.total ha ru.small (Ne.symm eq)).resolve_right
      (fun e => hardCase ⟨u,ru,Or.inr e⟩)
  have last : ∃ x, Root (order m) (circle m) f a x ∧
      ∀ y, Root (order m) (circle m) f a y → dist m a y ≤ dist m a x := by
    have aux (k : Nat) (upper : ∀ y, Root (order m) (circle m) f a y → dist m a y ≤ k) :
        ∃ x, Root (order m) (circle m) f a x ∧
          ∀ y, Root (order m) (circle m) f a y → dist m a y ≤ dist m a x := by
      induction k with
      | zero =>
        obtain ⟨x,rx⟩ := root_exists h ne
        exact ⟨x,rx,fun y ry => Nat.le_trans (upper y ry) (Nat.zero_le _)⟩
      | succ k ih =>
        by_cases top : ∃ x, Root (order m) (circle m) f a x ∧ dist m a x = k+1
        · obtain ⟨x,rx,d⟩ := top
          exact ⟨x,rx,fun y ry => d.symm ▸ upper y ry⟩
        apply ih
        intro y ry
        have := upper y ry
        have no : dist m a y ≠ k+1 := fun e => top ⟨y,ry,e⟩
        omega
    exact aux m (fun _ r => ((at_origin ha r.small).mp (behind r)).2)
  obtain ⟨x,rx,far⟩ := last
  refine ⟨x,rx,behind rx,?_⟩
  intro y edge col
  have ry := rx.advance (h.bound edge).2 edge col
  have := far y ry
  have bound := ((at_origin ha rx.small).mp (behind rx)).2
  have pos := (locate ha rx.small ry.small).mp edge
  omega

end Census.Tournament
