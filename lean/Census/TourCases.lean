import Census.TourEasy
import Census.TourTransfer
import Census.TourLower

/-! The three slots in of_routes are supplied by search. The order and
choice of moves are absent from this reduction. -/
namespace Census.Tournament

variable {m x y a b : Nat} {f : Nat → Nat} {r s t : Word}

/-- Rotate the origin to x. The other root is exactly m steps ahead.
The two targets lie in opposite half-circles. -/
private theorem difficult (hm : 2 ≤ m)
    (pr : check backToRoot r = true) (ps : check sameSite s = true)
    (pt : check distinctSites t = true)
    (rx : Root (order m) (circle m) f a x) (ry : Root (order m) (circle m) f b y)
    (colors : ∀ i, i < order m → f i = a ∨ f i = b)
    (xy : circle m x y) (ax : circle m a x) (by' : circle m b y)
    (termX : ∀ z, circle m x z → f z ≠ a)
    (termY : ∀ z, circle m y z → f z ≠ b) : Short (order m) (circle m) f := by
  have H := circle_strong m
  have hx := rx.small
  have hy := ry.small
  have ha := (H.bound ax).1
  have hb := (H.bound by').1
  have dx := (dist_zero hx hx).mpr rfl
  have dxy := (at_origin hx hy).mp xy
  have dy : dist m x y = m := by
    obtain ⟨z,hz,dz⟩ := site hx (show m < order m by unfold order; omega)
    have xz := (at_origin hx hz).mpr (by omega)
    have bz := (colors z hz).resolve_left (termX z xz)
    apply Classical.byContradiction
    intro ne
    exact termY z ((locate hx hy hz).mpr (by omega)) bz
  have da := (locate hx ha hx).mp ax
  have db := (locate hx hb hy).mp by'
  have la := dist_lt hx ha
  have lb := dist_lt hx hb
  unfold order at la lb
  have upper : m < dist m x a := by omega
  have lower : dist m x b < m := by omega
  have ya := (locate hx hy ha).mpr (by omega)
  have fa := (colors a ha).resolve_right (termY a ya)
  have xn : x ≠ y := by intro e; subst y; omega
  have xa : x ≠ a := by intro e; subst a; omega
  have yna : y ≠ a := by intro e; subst a; omega
  have cx := rx.color
  have cy := ry.color
  by_cases bx : b = x
  · clear cy
    subst b
    have cy := ry.color
    -- Choose one more upper-half vertex different from a.
    have more : ∃ w, w < order m ∧ m < dist m x w ∧ w ≠ a := by
      by_cases last : dist m x a = 2*m
      · obtain ⟨w,hw,dw⟩ := site hx (show m+1 < order m by unfold order; omega)
        exact ⟨w,hw,by omega,by intro e; subst w; omega⟩
      obtain ⟨w,hw,dw⟩ := site hx (show 2*m < order m by unfold order; omega)
      exact ⟨w,hw,by omega,by intro e; subst w; omega⟩
    obtain ⟨w,hw,dw,wa⟩ := more
    have lw := dist_lt hx hw
    unfold order at lw
    have yw := (locate hx hy hw).mpr (by omega)
    have wx := (locate hx hw hx).mpr (by omega)
    have fw := (colors w hw).resolve_right (termY w yw)
    have xnw : x ≠ w := by intro e; subst w; omega
    have ynw : y ≠ w := by intro e; subst w; omega
    let v : Nat → Nat := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then w else a
    refine transfer H pr v rx ry colors ?_ ?_ ?_
    · simp [backToRoot,v,xn,xnw,xa,ynw,yna,wa]
    · simp [backToRoot,v,hx,hy,hw,ha,cx,cy,fw,fa]
    · simp [backToRoot,v,xy,yw,ya,wx,ax]
  have db0 := mt (dist_zero hx hb).mp bx
  have xb := (at_origin hx hb).mpr (by omega)
  have fb := (colors b hb).resolve_left (termX b xb)
  have yb : y ≠ b := by intro e; subst e; omega
  have ab : a ≠ b := by intro e; subst e; omega
  by_cases last : dist m x a = 2*m
  · have edge := (locate hx ha hb).mpr (by omega)
    let v : Nat → Nat := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then a else b
    refine transfer H ps v rx ry colors ?_ ?_ ?_
    · simp [sameSite,v,xn,xa,Ne.symm bx,yna,yb,ab]
    · simp [sameSite,v,hx,hy,ha,hb,cx,cy,fa,fb]
    · simp [sameSite,v,xy,xb,by',ya,ax,edge]
  obtain ⟨w,hw,dw⟩ := site hx (show 2*m < order m by unfold order; omega)
  have yw := (locate hx hy hw).mpr (by omega)
  have wx := (locate hx hw hx).mpr (by omega)
  have wb := (locate hx hw hb).mpr (by omega)
  have aw := (locate hx ha hw).mpr (by omega)
  have fw := (colors w hw).resolve_right (termY w yw)
  have xnw : x ≠ w := by intro e; subst w; omega
  have ynw : y ≠ w := by intro e; subst w; omega
  have wna : w ≠ a := by intro e; subst w; omega
  have wnb : w ≠ b := by intro e; subst w; omega
  let v : Nat → Nat := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then w
    else if i = 3 then a else b
  refine transfer H pt v rx ry colors ?_ ?_ ?_
  · simp [distinctSites,v,xn,xnw,xa,Ne.symm bx,ynw,yna,yb,wna,wnb,ab]
  · simp [distinctSites,v,hx,hy,hw,ha,hb,cx,cy,fw,fa,fb]
  · simp [distinctSites,v,xy,xb,by',yw,ya,wx,wb,ax,aw]

theorem upper_of_routes (hm : 2 ≤ m)
    (pr : check backToRoot r = true) (ps : check sameSite s = true)
    (pt : check distinctSites t = true) (two : Two (order m) f) :
    Short (order m) (circle m) f := by
  obtain ⟨a,b,ha,hb,ab,ea,eb,colors⟩ := two
  have rev := fun i hi => (colors i hi).symm
  by_cases first : Easy m f a
  · exact easy_bound hm hb ab first eb colors
  by_cases second : Easy m f b
  · exact easy_bound hm ha (Ne.symm ab) second ea rev
  obtain ⟨x,rx,ax,tx⟩ := terminal ha ea first
  obtain ⟨y,ry,by',ty⟩ := terminal hb eb second
  have ne : x ≠ y := by intro e; subst x; exact ab (rx.color.symm.trans ry.color)
  rcases (circle_strong m).total rx.small ry.small ne with xy | yx
  · exact difficult hm pr ps pt rx ry colors xy ax by' tx ty
  · exact difficult hm pr ps pt ry rx rev yx by' ax ty tx

/-- Rank two in Conjecture 4.2 of Cameron et al. for odd orders at
least five. The last conjunct supplies an exact witness in every
strong tournament, including the displayed minimizer. -/
def RankTwoMinimum : Prop :=
  ∀ m, 2 ≤ m →
    Strong (order m) (circle m) ∧
    (∀ f, Two (order m) f → Short (order m) (circle m) f) ∧
    ∀ E, Strong (order m) E → ∃ f, Two (order m) f ∧ Exact (order m) E f (order m+1)

theorem of_routes (r s t : Word)
    (pr : check backToRoot r = true) (ps : check sameSite s = true)
    (pt : check distinctSites t = true) : RankTwoMinimum := by
  intro m hm
  exact ⟨circle_strong m,fun _ => upper_of_routes hm pr ps pt,
    fun _ h => hard_exists h (by unfold order; omega)⟩

end Census.Tournament
