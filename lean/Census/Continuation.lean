import Census.TourCases

/-! Continuation equivalence for suffixes. A blank is any output outside
the target image, and all suffixes missing a required symbol are dead.
The criterion is exact at rank two on the odd circulant. -/
namespace Census.Tournament.Continuation

variable {n d : Nat} {E : Graph} {f : Nat → Nat} {u v w : Word}

/-- Every target value is still available in the suffix. -/
def Live (n : Nat) (f : Nat → Nat) (u : Word) : Prop :=
  ∀ i, i < n → ∃ j, j < n ∧ play u j = f i

def Preserved (n : Nat) (f : Nat → Nat) (u v : Word) : Prop :=
  Live n f u → ∀ i, i < n → ∀ x, x < n → play u x = f i → play v x = f i

/-- Symmetric preservation compares only live marked vectors. -/
def Same (n : Nat) (f : Nat → Nat) (u v : Word) : Prop :=
  Preserved n f u v ∧ Preserved n f v u

def Wins (n : Nat) (f : Nat → Nat) (w u : Word) : Prop :=
  ∀ i, i < n → play (w ++ u) i = f i

def Agree (n : Nat) (E : Graph) (f : Nat → Nat) (u v : Word) : Prop :=
  ∀ w, Legal E w → (Wins n f w u ↔ Wins n f w v)

def Tested (n : Nat) (E : Graph) (f : Nat → Nat) (u v : Word) (d : Nat) : Prop :=
  ∀ w, Legal E w → w.length ≤ d → (Wins n f w u ↔ Wins n f w v)

def Decides (n : Nat) (E : Graph) (d : Nat) : Prop :=
  ∀ f, Two n f → ∀ u v, Legal E u → Legal E v →
    Tested n E f u v d → Agree n E f u v

theorem follow (w u : Word) (i : Nat) : play (w ++ u) i = play u (play w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨x,y⟩ := e
    simpa [play] using ih (if i = x then y else i)

theorem inside (h : ∀ {i j}, E i j → i < n ∧ j < n)
    (ok : Legal E w) (i : Nat) (hi : i < n) : play w i < n := by
  induction w generalizing i with
  | nil => exact hi
  | cons e w ih =>
    obtain ⟨x,y⟩ := e
    rw [play]
    apply ih (legal_cons.mp ok).2
    split
    · exact (h (legal_cons.mp ok).1).2
    · exact hi

private theorem carry (h : ∀ {i j}, E i j → i < n ∧ j < n)
    (ok : Legal E w) (p : Preserved n f u v) (hw : Wins n f w u) : Wins n f w v := by
  have act (i) (hi : i < n) : play u (play w i) = f i := by
    rw [← follow]; exact hw i hi
  have live : Live n f u := fun i hi => ⟨_,inside h ok i hi,act i hi⟩
  intro i hi
  rw [follow]
  exact p live i hi _ (inside h ok i hi) (act i hi)

/-- Merging is safe for any finite graph, even without rank assumptions. -/
theorem merge (h : ∀ {i j}, E i j → i < n ∧ j < n) (p : Same n f u v) :
    Agree n E f u v :=
  fun _ ok => ⟨carry h ok p.1,carry h ok p.2⟩

def Available (n : Nat) (E : Graph) (d : Nat) : Prop :=
  ∀ g, Two n g → ∃ w, Spells n E g w ∧ w.length ≤ d

/-- Force one specified choice of inverse image for a target value. -/
private theorem section_at (hf : Two n f) (hu : Live n f u) {i x : Nat}
    (hi : i < n) (hx : x < n) (atx : play u x = f i) :
    ∃ g, Two n g ∧ g i = x ∧ ∀ j, j < n → play u (g j) = f j := by
  obtain ⟨a,b,ha,hb,ab,⟨j,hj,hja⟩,⟨k,hk,hkb⟩,colors⟩ := hf
  have other : ∃ t, t < n ∧ f i ≠ f t ∧ ∀ z, z < n → f z = f i ∨ f z = f t := by
    rcases colors i hi with e | e
    · exact ⟨k,hk,by rw [e,hkb]; exact ab,fun z hz => by rw [e,hkb]; exact colors z hz⟩
    · exact ⟨j,hj,by rw [e,hja]; exact Ne.symm ab,
        fun z hz => by rw [e,hja]; exact (colors z hz).symm⟩
  obtain ⟨t,ht,ne,cover⟩ := other
  obtain ⟨y,hy,aty⟩ := hu t ht
  have xy : x ≠ y := by intro e; subst y; exact ne (atx.symm.trans aty)
  let g := fun z => if f z = f i then x else y
  have gi : g i = x := if_pos rfl
  have gt : g t = y := if_neg (Ne.symm ne)
  have two : Two n g :=
    ⟨x,y,hx,hy,xy,⟨i,hi,gi⟩,⟨t,ht,gt⟩,fun z _ => by unfold g; split <;> simp⟩
  refine ⟨g,two,gi,?_⟩
  intro z hz
  rcases cover z hz with e | e
  · simp [g,e,atx]
  · simp [g,e,Ne.symm ne,aty]

private theorem preserve (can : Available n E d) (hf : Two n f)
    (t : ∀ w, Legal E w → w.length ≤ d → Wins n f w u → Wins n f w v) :
    Preserved n f u v := by
  intro hu i hi x hx eq
  obtain ⟨g,two,gi,act⟩ := section_at hf hu hi hx eq
  obtain ⟨w,⟨ok,spell⟩,le⟩ := can g two
  have win : Wins n f w u := by
    intro z hz
    rw [follow,spell z hz,act z hz]
  have result := t w ok le win i hi
  rw [follow,spell i hi,gi] at result
  exact result

theorem coarsest (can : Available n E d) (hf : Two n f) (t : Tested n E f u v d) :
    Same n f u v :=
  ⟨preserve can hf (fun w h l => (t w h l).mp),
   preserve can hf (fun w h l => (t w h l).mpr)⟩

theorem complete (h : Strong n E) (can : Available n E d) : Decides n E d :=
  fun _ hf _ _ _ _ t => merge h.bound (coarsest can hf t)

private theorem lost {i j : Nat} (e : E i j) (h : Strong n E)
    (target : ∃ t, t < n ∧ f t = i) : ¬ Wins n f w [(i,j)] := by
  obtain ⟨t,ht,eq⟩ := target
  have ne : j ≠ i := by intro p; subst j; exact h.asymm e e
  intro win
  have m := win t ht
  rw [eq,follow,play,play] at m
  split at m
  · exact ne m
  · contradiction

/-- Against the empty suffix, losing any required output forces a
distinguishing prefix to realize the original map. -/
theorem necessary {b : Nat} (h : Strong n E) (hf : Two n f)
    (exactCost : Exact n E f b) (test : Decides n E d) : b ≤ d := by
  obtain ⟨⟨w,⟨ok,hit⟩,_⟩,low⟩ := exactCost
  have dead : ∃ v, Legal E v ∧ ∀ t, ¬ Wins n f t v := by
    obtain ⟨a,c,ha,hc,ac,ta,tc,_⟩ := hf
    rcases h.total ha hc ac with e | e
    · exact ⟨[(a,c)],by simp [e],fun _ => lost e h ta⟩
    · exact ⟨[(c,a)],by simp [e],fun _ => lost e h tc⟩
  obtain ⟨v,hv,lose⟩ := dead
  apply Classical.byContradiction
  intro short
  have pass : Tested n E f [] v d := by
    intro t ht le
    constructor
    · intro yes
      have lower := low t ⟨ht,by simpa [Wins] using yes⟩
      exact False.elim (short (Nat.le_trans lower le))
    · exact fun no => False.elim (lose t no)
  exact lose w ((test f hf [] v (legal_nil _) hv pass w ok).mp (by simpa [Wins] using hit))

/-- The optimal uniform test length across strong tournaments of each
odd order ≥ 5, with an explicit coarsest safe equivalence relation. -/
def SharpHorizon : Prop :=
  ∀ m, 2 ≤ m →
    (∀ f, Two (order m) f → ∀ u v,
      (Same (order m) f u v ↔ Agree (order m) (circle m) f u v) ∧
      (Same (order m) f u v ↔ Tested (order m) (circle m) f u v (order m+1))) ∧
    Decides (order m) (circle m) (order m+1) ∧
    ∀ E, Strong (order m) E → ∀ d, Decides (order m) E d → order m+1 ≤ d

theorem sharp (rank : RankTwoMinimum) : SharpHorizon := by
  intro m hm
  obtain ⟨h,can,lower⟩ := rank m hm
  refine ⟨?_,complete h can,?_⟩
  · intro f two u v
    have sound : Same (order m) f u v → Agree (order m) (circle m) f u v := merge h.bound
    have cut : Agree (order m) (circle m) f u v →
        Tested (order m) (circle m) f u v (order m+1) := fun a w ok _ => a w ok
    have full : Tested (order m) (circle m) f u v (order m+1) → Same (order m) f u v :=
      coarsest can two
    exact ⟨⟨sound,fun p => full (cut p)⟩,⟨fun p => cut (sound p),full⟩⟩
  · intro E strong _ test
    obtain ⟨f,two,best⟩ := lower E strong
    exact necessary strong two best test

end Census.Tournament.Continuation
