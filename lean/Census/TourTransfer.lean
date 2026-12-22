import Census.TourCore

/-! A route is data. Check it on a finite labelled graph, then transport
the successful seeds and the whole word along any injective labelling. -/
namespace Census.Tournament

structure Puzzle where
  goals : List Arc
  arcs : List Arc

def backToRoot : Puzzle :=
  ⟨[(0,3),(1,0),(2,3),(3,3)], [(0,1),(1,2),(1,3),(2,0),(3,0)]⟩

def sameSite : Puzzle :=
  ⟨[(0,2),(1,3),(2,2),(3,3)], [(0,1),(0,3),(3,1),(1,2),(2,0),(2,3)]⟩

def distinctSites : Puzzle :=
  ⟨[(0,3),(1,4),(2,3),(3,3),(4,4)],
   [(0,1),(0,4),(4,1),(1,2),(1,3),(2,0),(2,4),(3,0),(3,2)]⟩

def hits (p : Puzzle) (w : Word) : List Arc :=
  p.goals.filter (fun e => play w e.1 == e.2)

def check (p : Puzzle) (w : Word) : Bool :=
  let names := p.goals.map Prod.fst
  let seeds := (hits p w).map Prod.fst
  decide ((∀ e ∈ w, e ∈ p.arcs ∧ e.1 ∈ names ∧ e.2 ∈ names) ∧
    0 ∈ seeds ∧ 1 ∈ seeds ∧ w.length ≤ seeds.length + 1)

private theorem separate {v : Nat → Nat} {xs : List Nat} (nd : (xs.map v).Nodup)
    {i j : Nat} (hi : i ∈ xs) (hj : j ∈ xs) (eq : v i = v j) : i = j := by
  induction xs with
  | nil => simp at hi
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with rfl | mi <;>
      rcases List.mem_cons.mp hj with rfl | mj
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,mj,eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,mi,eq⟩))
    · exact ih nd.2 mi mj

private def send (v : Nat → Nat) (e : Arc) : Arc := (v e.1,v e.2)

private theorem commute {v : Nat → Nat} {xs : List Nat} (nd : (xs.map v).Nodup)
    {w : Word} (ok : ∀ e ∈ w, e.1 ∈ xs ∧ e.2 ∈ xs)
    (i : Nat) (hi : i ∈ xs) : play (w.map (send v)) (v i) = v (play w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨x,y⟩ := e
    have both := ok (x,y) (by simp)
    have tail := fun e he => ok e (List.mem_cons_of_mem _ he)
    by_cases eq : i = x
    · subst i; simpa [send,play] using ih tail y both.2
    · have diff : v i ≠ v x := fun e => eq (separate nd hi both.1 e)
      simpa [send,play,eq,diff] using ih tail i hi

/-- Only the graph and its labels must be supplied by the reduction.
The prover chooses the order of the arcs and the optional credits. -/
theorem transfer {n a b : Nat} {f : Nat → Nat} {E : Graph} {p : Puzzle} {w : Word}
    (h : Strong n E) (ok : check p w = true) (v : Nat → Nat)
    (rx : Root n E f a (v 0)) (ry : Root n E f b (v 1))
    (colors : ∀ z, z < n → f z = a ∨ f z = b)
    (nd : (p.goals.map (fun e => v e.1)).Nodup)
    (labels : ∀ e ∈ p.goals, v e.1 < n ∧ f (v e.1) = v e.2)
    (edges : ∀ e ∈ p.arcs, E (v e.1) (v e.2)) : Short n E f := by
  unfold check at ok
  obtain ⟨use,mx,my,budget⟩ := of_decide_eq_true ok
  have nd' : ((p.goals.map Prod.fst).map v).Nodup := by
    simpa [List.map_map,Function.comp_def] using nd
  have sub : (hits p w).Sublist p.goals := List.filter_sublist
  have seed (i : Nat) (mem : i ∈ (hits p w).map Prod.fst) :
      v i ∈ (hits p w).map (fun e => v e.1) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  refine extend h rx ry colors ((hits p w).map (fun e => v e.1)) (w.map (send v))
    (nd.sublist (sub.map _)) ?_ (seed 0 mx) (seed 1 my) ?_ ?_ ?_
  · intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (labels _ (sub.subset he)).1
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact edges d (use d hd).1
  · intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    have agree := (List.mem_filter.mp he)
    have target : play w e.1 = e.2 := beq_iff_eq.mp agree.2
    rw [commute nd' (fun d hd => (use d hd).2) _ (List.mem_map.mpr ⟨e,agree.1,rfl⟩),
      target, (labels e agree.1).2]
  · simpa using budget

end Census.Tournament
