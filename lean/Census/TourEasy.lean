import Census.TourCircle

namespace Census.Tournament

variable {E : Graph} {m n x y a b z : Nat} {f : Nat → Nat}

def Finish (E : Graph) (x y a b : Nat) : Prop :=
  ∃ w, Legal E w ∧ play w x = a ∧ play w y = b ∧ w.length ≤ 3

/-- The nonmoving root may block the unique two-edge route. For m ≥ 2
one extra arc lets the second token go around it. -/
private theorem parked (hm : 2 ≤ m) (hy : y < order m) (hb : b < order m)
    (xy : x ≠ y) (xb : x ≠ b) : Finish (circle m) x y x b := by
  by_cases yb : y = b
  · exact ⟨[],legal_nil _,rfl,yb,by simp⟩
  by_cases edge : circle m y b
  · exact ⟨[(y,b)],by simp [edge],by simp [play,xy],by simp [play],by simp⟩
  obtain ⟨z,yz,zb,dz⟩ := two_steps hy hb yb edge
  by_cases xz : x = z
  · subst z
    have d := mt (at_origin hy hb).mpr edge
    have pos := mt (dist_zero hy hb).mp (Ne.symm yb)
    have u := dist_lt hy hb
    obtain ⟨p,hp,dp⟩ := site hy (show 1 < order m by unfold order; omega)
    have yp := (at_origin hy hp).mpr (by omega)
    have xp : x ≠ p := by intro e; subst x; omega
    by_cases small : dist m y b = m+1
    · have pb := (locate hy hp hb).mpr (by omega)
      exact ⟨[(y,p),(p,b)],by simp [yp,pb],by simp [play,xy,xp],by simp [play],by simp⟩
    obtain ⟨q,hq,dq⟩ := site hy (show m+1 < order m by unfold order; omega)
    have xq : x ≠ q := by intro e; subst x; omega
    have pq := (locate hy hp hq).mpr (by omega)
    unfold order at u
    have qb := (locate hy hq hb).mpr (by omega)
    exact ⟨[(y,p),(p,q),(q,b)],by simp [yp,pq,qb],by simp [play,xy,xp,xq],
      by simp [play],by simp⟩
  exact ⟨[(y,z),(z,b)],by simp [yz,zb],by simp [play,xy,xz],by simp [play],by simp⟩

private theorem schedule (h : Strong n E) (xy : x ≠ y) (ab : a ≠ b)
    (xa : E x a) (yz : E y z) (zb : E z b) : Finish E x y a b := by
  have xna : x ≠ a := by intro e; subst x; exact h.asymm xa xa
  by_cases zx : z = x
  · subst z
    have ay : a ≠ y := by intro e; subst a; exact h.asymm xa yz
    exact ⟨[(x,a),(y,x),(x,b)],by simp [xa,yz,zb],
      by simp [play,ay,Ne.symm xna],by simp [play,Ne.symm xy],by simp⟩
  by_cases az : a = z
  · subst z
    have bx : b ≠ x := by intro e; subst b; exact h.asymm xa zb
    exact ⟨[(y,a),(a,b),(x,a)],by simp [yz,zb,xa],by simp [play,xy,xna],
      by simp [play,bx],by simp⟩
  exact ⟨[(y,z),(x,a),(z,b)],by simp [yz,xa,zb],by simp [play,xy,az],
    by simp [play,zx],by simp⟩

private theorem move (hm : 2 ≤ m) (hy : y < order m) (hb : b < order m)
    (xy : x ≠ y) (ab : a ≠ b) (xa : x = a ∨ circle m x a) :
    Finish (circle m) x y a b := by
  rcases xa with eq | xa
  · subst a; exact parked hm hy hb xy ab
  by_cases yb : y = b
  · subst y
    exact ⟨[(x,a)],by simp [xa],by simp [play],by simp [play, Ne.symm xy],by simp⟩
  by_cases direct : circle m y b
  · by_cases ay : a = y
    · subst a
      have bx : b ≠ x := by intro e; subst b; exact (circle_strong m).asymm xa direct
      exact ⟨[(y,b),(x,y)],by simp [xa,direct],by simp [play,xy],by simp [play,bx],by simp⟩
    exact ⟨[(x,a),(y,b)],by simp [xa,direct],by simp [play,ay],by simp [play,Ne.symm xy],
      by simp⟩
  obtain ⟨z,yz,zb,_⟩ := two_steps hy hb yb direct
  exact schedule (circle_strong m) xy ab xa yz zb

theorem easy_bound (hm : 2 ≤ m) (hb : b < order m) (ab : a ≠ b)
    (easy : Easy m f a) (existsB : ∃ z, z < order m ∧ f z = b)
    (colors : ∀ i, i < order m → f i = a ∨ f i = b) : Short (order m) (circle m) f := by
  obtain ⟨x,rx,xa⟩ := easy
  obtain ⟨y,ry⟩ := root_exists (circle_strong m) existsB
  have xy : x ≠ y := by intro e; subst x; exact ab (rx.color.symm.trans ry.color)
  obtain ⟨w,ok,wx,wy,budget⟩ := move hm ry.small hb xy ab xa
  refine extend (circle_strong m) rx ry colors [x,y] w (by simp [xy]) ?_
    (by simp) (by simp) ok ?_ (by simpa using budget)
  · intro i hi
    simp at hi
    have := rx.small
    have := ry.small
    omega
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact wx.trans rx.color.symm
    · exact wy.trans ry.color.symm

end Census.Tournament
