import Census.MapRoute

/-! The two possible supports of a nonconstant cycle map and the exact
set of attainable multiplicity vectors. -/
namespace Census.MapCost

variable {n : Nat} {w u v xs z : List Nat}

def Attains (n : Nat) (w : List Nat) (d : Nat → Nat) : Prop :=
  ∃ z, Legal n z ∧ Same n w z ∧ ∀ j, j < n → z.count j = d j

def OnSupport (n : Nat) (u : List Nat) (d : Nat → Nat) : Prop :=
  ∀ j, j < n → u.count j ≤ d j ∧ (0 < d j ↔ j ∈ u)

structure Pair (n : Nat) (w u v xs : List Nat) : Prop where
  plain : Legal n u
  action : Same n w u
  paidPlain : Efficient n u xs
  varied : Varied n u
  small : ∃ x, x < n ∧ moves n u x < n
  next : Legal n v
  equal : Same n w v
  paidNext : Efficient n v xs
  more : ∀ i, i < n → moves n v i = moves n u i + n

theorem pair_exists (hn : 1 < n) (hw : Legal n w) (varied : Varied n w) :
    ∃ u v xs, Rank n (run n w) xs.length ∧ Pair n w u v xs := by
  obtain ⟨r,B,blocks⟩ := word_blocks hn hw.1 hw.2
  obtain ⟨k,le,x,hx,s⟩ := floor_turns (show 0 < n by omega) w
  obtain ⟨u,hu,su,pu,rank,eu⟩ := blocks.routeAt hn hw le 0
  obtain ⟨v,hv,sv,pv,_,ev⟩ := blocks.routeAt hn hw le 1
  refine ⟨u,v,anchors n r B,by simpa [anchors] using rank,
    hu,su,pu,su.varied varied,⟨x,hx,?_⟩,hv,sv,pv,?_⟩
  · have := eu x hx
    rw [Nat.mul_zero] at this
    omega
  · intro i hi
    have e := eu i hi
    have g := ev i hi
    rw [Nat.mul_zero] at e
    rw [Nat.mul_one] at g
    omega

theorem Pair.full (p : Pair n w u v xs) : Full n v := by
  intro i
  exact ⟨p.next.2 i,fun hi => (moves_pos_iff (n:=n)).mp (by rw [p.more i hi]; omega)⟩

theorem Pair.minimal (p : Pair n w u v xs) (hz : Same n w z) :
    ∀ j, u.count j ≤ z.count j := by
  obtain ⟨x,hx,lt⟩ := p.small
  have pos : 0 < n := by omega
  have same := p.action.symm.trans hz
  exact p.paidPlain.le pos same (moves_le_of_seed pos p.varied same ⟨x,hx,by omega⟩)

theorem Pair.support (p : Pair n w u v xs) (hz : Legal n z) (same : Same n w z) :
    (∀ i, i ∈ z ↔ i ∈ u) ∨ Full n z := by
  obtain ⟨x,hx,_⟩ := p.small
  have pos : 0 < n := by omega
  by_cases extra : ∃ i, i ∈ z ∧ i ∉ u
  · obtain ⟨i,hi,miss⟩ := extra
    have hp : 0 < moves n z i := moves_pos hi
    have hu := mt (moves_pos_iff (n:=n)).mp miss
    right
    intro j
    refine ⟨hz.2 j,fun hj => (moves_pos_iff (n:=n)).mp ?_⟩
    have := moves_shift pos p.varied (p.action.symm.trans same) (hz.2 _ hi) hj
    omega
  left
  exact fun i => ⟨fun m => Classical.byContradiction fun e => extra ⟨i,m,e⟩,
    fun m => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m)
      (p.minimal same i))⟩

theorem Pair.full_minimal (p : Pair n w u v xs) (missing : ¬ Full n u)
    (hz : Same n w z) (cover : Full n z) : ∀ j, v.count j ≤ z.count j := by
  have miss : ∃ x, x < n ∧ moves n u x = 0 := by
    apply Classical.byContradiction
    intro no
    apply missing
    intro i
    refine ⟨p.plain.2 i,fun hi => (moves_pos_iff (n:=n)).mp ?_⟩
    exact Nat.pos_of_ne_zero (fun e => no ⟨i,hi,e⟩)
  obtain ⟨x,hx,_⟩ := p.small
  have pos : 0 < n := by omega
  have more := full_lap pos p.varied (p.action.symm.trans hz) miss cover
  exact p.paidNext.le pos (p.equal.symm.trans hz) (fun i hi => by
    rw [p.more i hi]; exact more i hi)

theorem Pair.premium (p : Pair n w u v xs) :
    v.length = u.length + n * xs.length ∧
    ∀ j, j < n → v.count j = u.count j + xs.length := by
  obtain ⟨x,hx,_⟩ := p.small
  refine ⟨?_,fun j hj => p.paidPlain.extra (by omega) p.paidNext p.more j hj⟩
  rw [← p.paidNext.tight, ← p.paidPlain.tight]
  suffices ∀ ys : List Nat, (∀ i ∈ ys, i < n) →
      (ys.map (moves n v)).sum = (ys.map (moves n u)).sum + n*ys.length from
    this xs p.paidPlain.small
  intro ys
  induction ys with
  | nil => simp
  | cons i ys ih =>
    intro small
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
      p.more i (small _ (by simp)),ih (fun _ m => small _ (List.mem_cons_of_mem _ m))]
    omega

private theorem realize (hn : 1 < n) (hu : Legal n u) (same : Same n w u)
    {d : Nat → Nat} (h : OnSupport n u d) : Attains n w d := by
  obtain ⟨z,ok,sup,act,cnt⟩ := inflate hn hu.2 d (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).2)
  have st : Same n u z := fun i _ => (act i).symm
  exact ⟨z,⟨st.nonempty hn hu,ok⟩,same.trans st,cnt⟩

theorem Pair.spectrum (p : Pair n w u v xs) (hn : 1 < n) (d : Nat → Nat) :
    Attains n w d ↔ OnSupport n u d ∨ (∀ j, j < n → u.count j + xs.length ≤ d j) := by
  constructor
  · rintro ⟨z,hz,same,cnt⟩
    by_cases sup : ∀ i, i ∈ z ↔ i ∈ u
    · left
      intro i hi
      rw [← cnt i hi]
      exact ⟨p.minimal same i,List.count_pos_iff.trans (sup i)⟩
    have full := (p.support hz same).resolve_left sup
    have missing : ¬ Full n u := fun h => sup (fun i => (full i).trans (h i).symm)
    right
    intro j hj
    rw [← cnt j hj,← p.premium.2 j hj]
    exact p.full_minimal missing same full j
  · rintro (base | more)
    · exact realize hn p.plain p.action base
    apply realize hn p.next p.equal
    intro j hj
    have le : v.count j ≤ d j := by rw [p.premium.2 j hj]; exact more j hj
    exact ⟨le,fun _ => (p.full j).mpr hj,fun m =>
      Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) le⟩

/-- A nonconstant map always admits a single shortest word minimizing
every nonnegative letter price. If some letter is missing, requiring
it increases every minimum count by the rank and length by n times rank. -/
theorem multiplicities (hn : 1 < n) (hw : Legal n w) (varied : Varied n w) :
    ∃ u v r, Rank n (run n w) r ∧ Legal n u ∧ Same n w u ∧ Full n v ∧ Same n w v ∧
      (∀ z, Same n w z → u.length ≤ z.length ∧ ∀ i, u.count i ≤ z.count i) ∧
      (∀ z, Legal n z → Same n w z → (∀ i, i ∈ z ↔ i ∈ u) ∨ Full n z) ∧
      (¬ Full n u → (v.length = u.length + n*r ∧ (∀ j, j < n → v.count j = u.count j+r) ∧
        ∀ z, Same n w z → Full n z → v.length ≤ z.length ∧ ∀ i, v.count i ≤ z.count i)) ∧
      ∀ d, Attains n w d ↔ OnSupport n u d ∨ (∀ j, j < n → u.count j+r ≤ d j) := by
  obtain ⟨u,v,xs,rank,p⟩ := pair_exists hn hw varied
  exact ⟨u,v,_,rank,p.plain,p.action,p.full,p.equal,
    fun _ e => ⟨length_mono (p.minimal e),p.minimal e⟩,fun _ => p.support,
    fun miss => ⟨p.premium.1,p.premium.2,fun _ e z =>
      ⟨length_mono (p.full_minimal miss e z),p.full_minimal miss e z⟩⟩,p.spectrum hn⟩

end Census.MapCost
