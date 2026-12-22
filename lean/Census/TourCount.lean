import Census.TourTransfer

/-! Read words from right to left. Only the images at requested target
labels matter to the credit test. Every other output is represented by 0.
Merging equal projected states preserves the multiplicity of words. -/
namespace Census.Tournament.Count

abbrev State := List Nat
abbrev Bag := List (State × Nat)

def mark (p : Puzzle) (i : Nat) := if i ∈ p.goals.map Prod.snd then i+1 else 0
def initial (p : Puzzle) := (List.range p.goals.length).map (mark p)
def pull (s : State) (e : Arc) := s.set e.1 (s.getD e.2 0)
def project (p : Puzzle) : Word → State
  | [] => initial p
  | e::w => pull (project p w) e

def accepted (p : Puzzle) (d : Nat) (s : State) : Bool :=
  let good := p.goals.filter (fun e => s.getD e.1 0 == e.2+1)
  let seeds := good.map Prod.fst
  decide (0 ∈ seeds ∧ 1 ∈ seeds ∧ d ≤ seeds.length+1)

def add (s : State) (c : Nat) : Bag → Bag
  | [] => [(s,c)]
  | (t,m)::b => if s == t then (t,m+c)::b else (t,m)::add s c b

def grow (ars : List Arc) (s : State) (c : Nat) (b : Bag) :=
  ars.foldr (fun e a => add (pull s e) c a) b

def step (ars : List Arc) (b : Bag) : Bag :=
  b.foldr (fun t a => grow ars t.1 t.2 a) []

def layer (p : Puzzle) : Nat → Bag
  | 0 => [(initial p,1)]
  | d+1 => step p.arcs (layer p d)

def weigh (f : State → Nat) : Bag → Nat
  | [] => 0
  | (s,c)::b => c * f s + weigh f b

def tally (p : Puzzle) (d : Nat) :=
  weigh (fun s => if accepted p d s then 1 else 0) (layer p d)

def series (p : Puzzle) :=
  (List.range (p.goals.length+2)).map (tally p)


def words (p : Puzzle) : Nat → List Word
  | 0 => [[]]
  | d+1 => (words p d).flatMap (fun w => p.arcs.map (fun e => e::w))

def solutions (p : Puzzle) (d : Nat) := (words p d).filter (check p)

def regular (p : Puzzle) : Bool :=
  let names := p.goals.map Prod.fst
  decide (p.arcs.Nodup ∧ (∀ e ∈ p.arcs, e.1 ∈ names ∧ e.2 ∈ names) ∧
    ∀ e ∈ p.goals, e.1 < p.goals.length)

variable {p : Puzzle} {w : Word} {d : Nat}

theorem mem_words :
    w ∈ words p d ↔ w.length = d ∧ ∀ e ∈ w, e ∈ p.arcs := by
  induction d generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ d ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨e,he0,rfl⟩ := List.mem_map.mp he
      obtain ⟨len,legal⟩ := ih.mp hv
      refine ⟨by simp [len],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact he0
      · exact legal i m
    · rintro ⟨len,legal⟩
      cases w with
      | nil => simp at len
      | cons e v =>
        exact ⟨v,ih.mpr ⟨by simpa using len,fun f m => legal f (List.mem_cons_of_mem _ m)⟩,
          List.mem_map.mpr ⟨e,legal e (by simp),rfl⟩⟩

theorem mem_solutions :
    w ∈ solutions p d ↔ w.length = d ∧ check p w = true := by
  rw [solutions,List.mem_filter,mem_words]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨len,h⟩
  refine ⟨⟨len,?_⟩,h⟩
  unfold check at h
  exact fun e m => ((of_decide_eq_true h).1 e m).1

theorem short (h : check p w = true) : w.length ≤ p.goals.length + 1 := by
  unfold check at h
  have le := (of_decide_eq_true h).2.2.2
  rw [List.length_map] at le
  exact Nat.le_trans le (Nat.add_le_add_right (List.length_filter_le _ _) 1)

theorem nodup (hp : regular p = true) : (solutions p d).Nodup := by
  unfold regular at hp
  have nd := (of_decide_eq_true hp).1
  apply List.Nodup.sublist List.filter_sublist
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro w _
      apply List.pairwise_map.mpr
      exact nd.imp (by intro i j h e; exact h (List.cons.inj e).1)
    apply List.Pairwise.imp _ ih
    intro w v ne a ha b hb eq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    exact ne (List.cons.inj eq).2

private theorem sum_join (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih,Nat.add_assoc]

private theorem weigh_add (f : State → Nat) (s : State) (c : Nat) (b : Bag) :
    weigh f (add s c b) = c * f s + weigh f b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    obtain ⟨t,m⟩ := x
    by_cases same : s = t
    · subst t
      simp [add,weigh,Nat.add_mul]
      omega
    · simp [add,weigh,same,ih]
      omega

private theorem weigh_grow (f : State → Nat) (ars : List Arc) (s : State)
    (c : Nat) (b : Bag) : weigh f (grow ars s c b) =
      c * (ars.map (fun e => f (pull s e))).sum + weigh f b := by
  induction ars with
  | nil => simp [grow]
  | cons e ars ih =>
    unfold grow at *
    simp only [List.foldr_cons,weigh_add,ih,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

private theorem weigh_step (f : State → Nat) (ars : List Arc) (b : Bag) :
    weigh f (step ars b) =
      weigh (fun s => (ars.map (fun e => f (pull s e))).sum) b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    obtain ⟨s,c⟩ := x
    unfold step at *
    simp only [List.foldr_cons,weigh_grow,ih,weigh]

private theorem collect (p : Puzzle) (f : State → Nat) (ws : List Word) :
    (ws.map (fun w => (p.arcs.map (fun e => f (pull (project p w) e))).sum)).sum =
      ((ws.flatMap (fun w => p.arcs.map (fun e => e::w))).map
        (fun v => f (project p v))).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,List.map_append,sum_join,List.map_cons,List.sum_cons,ih]
    simp [List.map_map,Function.comp_def,project]

theorem layer_sound (p : Puzzle) (d : Nat) (f : State → Nat) :
    weigh f (layer p d) = ((words p d).map (fun v => f (project p v))).sum := by
  induction d generalizing f with
  | zero => simp [layer,words,project,weigh]
  | succ d ih =>
    rw [layer,weigh_step,ih,words]
    exact collect p f (words p d)


private theorem action (hp : regular p = true) (hw : ∀ e ∈ w, e ∈ p.arcs) :
    (project p w).length = p.goals.length ∧
    ∀ x, x < p.goals.length → (project p w).getD x 0 = mark p (play w x) := by
  induction w with
  | nil =>
    refine ⟨by simp [project,initial],?_⟩
    intro x hx
    simp [project,initial,List.getD_eq_getElem?_getD,List.getElem?_range hx,play]
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨len,act⟩ := ih (fun e he => hw e (List.mem_cons_of_mem _ he))
    unfold regular at hp
    obtain ⟨_,arcs,small⟩ := of_decide_eq_true hp
    have name := (arcs (i,j) (hw (i,j) (by simp))).2
    obtain ⟨g,hg,eg⟩ := List.mem_map.mp name
    have hj : j < p.goals.length := by simpa [eg] using small g hg
    refine ⟨by simp [project,pull,len],?_⟩
    intro x hx
    rw [project,pull,List.getD_eq_getElem?_getD,List.getElem?_set]
    by_cases xi : x = i
    · subst x
      simp only [len,hx,if_pos,Option.getD_some,act _ hj,play]
    · simpa [Ne.symm xi,xi,play,List.getD_eq_getElem?_getD] using act _ hx

private theorem score (hp : regular p = true) (hw : w ∈ words p d) :
    accepted p d (project p w) = check p w := by
  obtain ⟨len,use⟩ := mem_words.mp hw
  have act := (action hp use).2
  unfold regular at hp
  obtain ⟨_,arcs,small⟩ := of_decide_eq_true hp
  have ok : ∀ e ∈ w, e ∈ p.arcs ∧ e.1 ∈ p.goals.map Prod.fst ∧
      e.2 ∈ p.goals.map Prod.fst :=
    fun e he => ⟨use e he,arcs e (use e he)⟩
  have same : p.goals.filter (fun e => (project p w).getD e.1 0 == e.2+1) = hits p w := by
    unfold hits
    apply List.filter_congr
    intro e he
    rw [act e.1 (small e he)]
    by_cases eq : play w e.1 = e.2
    · simp [eq,mark,show e.2 ∈ p.goals.map Prod.snd from List.mem_map.mpr ⟨_,he,rfl⟩]
    simp [mark,eq]
    split <;> simp [eq]
  unfold accepted check
  apply Bool.eq_iff_iff.mpr
  simp only [same,len,decide_eq_true_eq]
  exact ⟨fun h => ⟨ok,h⟩, fun h => h.2⟩

private theorem indicator (f : Word → Bool) (ws : List Word) :
    (ws.map (fun v => if f v then 1 else 0)).sum = (ws.filter f).length := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    cases h : f v <;> simp [h,ih,Nat.add_comm]

/-- Every distinct word is counted once, including words with idle moves. -/
theorem tally_eq (hp : regular p = true) (d : Nat) :
    tally p d = (solutions p d).length := by
  rw [tally,layer_sound,solutions,← indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [score hp hw]


/-- Sum over a closed interval of word lengths, with no counting
of longer words needed once the universal length bound is reached. -/
def volume (p : Puzzle) (d : Nat) : Nat → Nat
  | 0 => (solutions p d).length
  | k+1 => (solutions p d).length + volume p (d+1) k

def credit (p : Puzzle) (d : Nat) (s : State) : Nat :=
  if accepted p d s then 1 else 0

def tree (p : Puzzle) (d : Nat) : Nat → State → Nat
  | 0, s => credit p d s
  | k+1, s => credit p d s + (p.arcs.map
      (fun e => tree p (d+1) k (pull s e))).sum

private theorem linear (f g : State → Nat) (b : Bag) :
    weigh (fun s => f s + g s) b = weigh f b + weigh g b := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    obtain ⟨s,c⟩ := t
    simp only [weigh,Nat.mul_add,ih]
    omega

private theorem interval (hp : regular p = true) (d k : Nat) :
    volume p d k = weigh (tree p d k) (layer p d) := by
  induction k generalizing d with
  | zero =>
    rw [volume,← tally_eq hp]
    have h : tree p d 0 = credit p d := by funext s; rfl
    rw [h]; rfl
  | succ k ih =>
    have h : tree p d (k+1) = fun s => credit p d s +
        (p.arcs.map (fun e => tree p (d+1) k (pull s e))).sum := by funext s; rfl
    rw [volume,← tally_eq hp,ih,h,linear,layer,weigh_step]
    rfl

theorem volume_eq (hp : regular p = true) (k : Nat) :
    volume p 0 k = tree p 0 k (initial p) := by
  rw [interval hp,layer,weigh,weigh,Nat.one_mul,Nat.add_zero]

def amount (p : Puzzle) := volume p 0 (p.goals.length+1)

def RouteTotals : Prop :=
  amount backToRoot = 4 ∧ amount sameSite = 4 ∧ amount distinctSites = 138 ∧
  amount backToRoot * amount sameSite * amount distinctSites = 2208

theorem totals (h1 : amount backToRoot = 4) (h2 : amount sameSite = 4)
    (h3 : amount distinctSites = 138) : RouteTotals :=
  ⟨h1,h2,h3,by rw [h1,h2,h3]⟩


def book (p : Puzzle) (d : Nat) : Nat → List Word
  | 0 => solutions p d
  | k+1 => solutions p d ++ book p (d+1) k

private theorem book_length (p : Puzzle) (d k : Nat) :
    (book p d k).length = volume p d k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [book,List.length_append,volume,ih]

private theorem listed {k : Nat} :
    w ∈ book p d k ↔ check p w = true ∧ d ≤ w.length ∧ w.length ≤ d+k := by
  induction k generalizing d with
  | zero => rw [book,mem_solutions]; by_cases h : check p w = true <;> simp [h] <;> omega
  | succ k ih => rw [book,List.mem_append,mem_solutions,ih]; by_cases h : check p w = true <;> simp [h] <;> omega

private theorem size_le {xs ys : List Word} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have mem := sub x (by simp)
    have le : xs.length ≤ (ys.erase x).length := by
      apply ih tail
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

def effect (p : Puzzle) (w : Word) : State :=
  p.goals.map (fun e => play w e.1)

/-- Only one direction matters here. A strictly increasing list of
numeric codes rules out duplicate words, even for a noninjective code. -/
def code : Word → Nat
  | [] => 1
  | (x,y)::w => 25 * code w + 5*x + y

def rising : Nat → List Word → Bool
  | _, [] => true
  | c, w::ws => (c < code w) && rising (code w) ws

private theorem rising_ok {c : Nat} {ws : List Word} (h : rising c ws = true) :
    ws.Nodup ∧ ∀ u ∈ ws, c < code u := by
  induction ws generalizing c with
  | nil => simp
  | cons w ws ih =>
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨nd,lt⟩ := ih h.2
    have ne : w ∉ ws := fun m => Nat.lt_irrefl _ (lt _ m)
    refine ⟨List.nodup_cons.mpr ⟨ne,nd⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | m
    · exact h.1
    exact Nat.lt_trans h.1 (lt u m)

def binary (p : Puzzle) (ws : List Word) (x y : State) : Bool :=
  decide (rising 0 ws = true ∧ (∀ w ∈ ws, check p w = true ∧ 4 ≤ w.length ∧
    (effect p w = x ∨ effect p w = y)) ∧ x ≠ y ∧
    x ∈ ws.map (effect p) ∧ y ∈ ws.map (effect p) ∧ 4 ∈ ws.map List.length)

def TwoActions (p : Puzzle) : Prop :=
  (∃ x y, x ≠ y ∧ ∀ z, (∃ w, check p w = true ∧ effect p w = z) ↔ z = x ∨ z = y) ∧
    (∃ w, check p w = true ∧ w.length = 4) ∧ ∀ w, check p w = true → 4 ≤ w.length

theorem effects (ws : List Word) (x y : State) {m : Nat}
    (size : amount p = m) (len : ws.length = m) (ok : binary p ws x y = true) :
    TwoActions p := by
  unfold binary at ok
  obtain ⟨nd,good,ne,mx,my,shortest⟩ := of_decide_eq_true ok
  have nd := (rising_ok nd).1
  let bs := book p 0 (p.goals.length+1)
  have length : bs.length = m := (book_length _ _ _).trans size
  have inside (w : Word) (h : check p w = true) : w ∈ bs :=
    listed.mpr ⟨h,Nat.zero_le _,by simpa using short h⟩
  have all (w : Word) (h : check p w = true) : w ∈ ws := by
    apply Classical.byContradiction
    intro miss
    have le : (w::ws).length ≤ bs.length := by
      apply size_le (List.nodup_cons.mpr ⟨miss,nd⟩)
      intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · exact inside _ h
      · exact inside _ (good u m).1
    rw [List.length_cons] at le
    omega
  obtain ⟨v,hv,len4⟩ := List.mem_map.mp shortest
  refine ⟨⟨x,y,ne,?_⟩,⟨v,(good v hv).1,len4⟩,fun w h => (good w (all w h)).2.1⟩
  intro z
  constructor
  · rintro ⟨u,h,rfl⟩
    exact (good u (all u h)).2.2
  rintro (rfl | rfl)
  · obtain ⟨u,hu,act⟩ := List.mem_map.mp mx
    exact ⟨u,(good u hu).1,act⟩
  · obtain ⟨u,hu,act⟩ := List.mem_map.mp my
    exact ⟨u,(good u hu).1,act⟩

def RouteCensus : Prop :=
  RouteTotals ∧ TwoActions backToRoot ∧ TwoActions sameSite ∧ TwoActions distinctSites

end Census.Tournament.Count
