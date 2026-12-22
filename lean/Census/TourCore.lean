import Census.Charge
import Census.Inflate

/-! A word is a list of arcs. At each step every token on the source
moves to the target. Vertices are numbered from zero. -/
namespace Census.Tournament

abbrev Graph := Nat → Nat → Prop
abbrev Arc := Nat × Nat
abbrev Word := List Arc

def play : Word → Nat → Nat
  | [], x => x
  | (u,v)::w, x => play w (if x = u then v else x)

def Legal (E : Graph) (w : Word) : Prop := ∀ e ∈ w, E e.1 e.2

@[simp] theorem legal_cons {E : Graph} {x y : Nat} {w : Word} :
    Legal E ((x,y)::w) ↔ E x y ∧ Legal E w := by simp [Legal]

@[simp] theorem legal_nil (E : Graph) : Legal E [] := by simp [Legal]

/-- Every nonempty proper cut has an outgoing arc. -/
structure Strong (n : Nat) (E : Graph) : Prop where
  bound : ∀ {i j}, E i j → i < n ∧ j < n
  asymm : ∀ {i j}, E i j → ¬ E j i
  total : ∀ {i j}, i < n → j < n → i ≠ j → E i j ∨ E j i
  cross : ∀ S : Nat → Prop, (∃ i, i < n ∧ S i) → (∃ j, j < n ∧ ¬ S j) →
    ∃ i j, S i ∧ ¬ S j ∧ E i j

def Two (n : Nat) (f : Nat → Nat) : Prop :=
  ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ (∃ x, x < n ∧ f x = a) ∧
    (∃ y, y < n ∧ f y = b) ∧ ∀ z, z < n → f z = a ∨ f z = b

def Spells (n : Nat) (E : Graph) (f : Nat → Nat) (w : Word) : Prop :=
  Legal E w ∧ ∀ x, x < n → play w x = f x

def Short (n : Nat) (E : Graph) (f : Nat → Nat) : Prop :=
  ∃ w, Spells n E f w ∧ w.length ≤ n+1

def Exact (n : Nat) (E : Graph) (f : Nat → Nat) (d : Nat) : Prop :=
  (∃ w, Spells n E f w ∧ w.length = d) ∧ ∀ v, Spells n E f v → d ≤ v.length

variable {E : Graph} {n a b x y z : Nat} {f : Nat → Nat}

/-- Monochromatic reachability, including the empty path. -/
inductive Reach (E : Graph) (f : Nat → Nat) (x : Nat) : Nat → Prop where
  | refl : Reach E f x x
  | step {i j} : Reach E f x i → E i j → f i = f j → Reach E f x j

structure Root (n : Nat) (E : Graph) (f : Nat → Nat) (a x : Nat) : Prop where
  small : x < n
  color : f x = a
  reach : ∀ z, z < n → f z = a → Reach E f z x

theorem Root.advance (h : Root n E f a x) (hy : y < n) (e : E x y)
    (col : f y = a) : Root n E f a y :=
  ⟨hy, col, fun z hz cz => .step (h.reach z hz cz) e (h.color.trans col.symm)⟩

theorem root_exists (h : Strong n E) (ne : ∃ z, z < n ∧ f z = a) :
    ∃ x, Root n E f a x := by
  obtain ⟨z,hz,cz⟩ := ne
  have aux (k : Nat) (hk : k ≤ n) : ∃ x, x < n ∧ f x = a ∧
      ∀ p, p < k → f p = a → Reach E f p x := by
    induction k with
    | zero => exact ⟨z,hz,cz,by intro p hp; omega⟩
    | succ k ih =>
      obtain ⟨x,hx,cx,reach⟩ := ih (by omega)
      by_cases good : f k = a ∧ E x k
      · refine ⟨k,by omega,good.1,?_⟩
        intro p hp cp
        by_cases pk : p = k
        · subst p; exact .refl
        exact .step (reach p (by omega) cp) good.2 (cx.trans good.1.symm)
      refine ⟨x,hx,cx,?_⟩
      intro p hp cp
      by_cases pk : p = k
      · subst p
        by_cases kx : k = x
        · subst k; exact .refl
        exact .step .refl ((h.total (by omega : k < n) hx kx).resolve_right
          (fun e => good ⟨cp,e⟩)) (cp.trans cx.symm)
      exact reach p (by omega) cp
  obtain ⟨x,hx,cx,r⟩ := aux n (Nat.le_refl _)
  exact ⟨x,hx,cx,r⟩

private theorem reach_cross {xs : List Nat} (h : Reach E f x y)
    (start : x ∉ xs) (finish : y ∈ xs) :
    ∃ i j, i ∉ xs ∧ j ∈ xs ∧ E i j ∧ f i = f j := by
  induction h with
  | refl => exact False.elim (start finish)
  | @step i j _ e same ih =>
    by_cases hi : i ∈ xs
    · exact ih hi
    exact ⟨i,j,hi,finish,e,same⟩

private theorem size {xs : List Nat} (nd : xs.Nodup) (small : ∀ i ∈ xs, i < n) :
    xs.length ≤ n := by
  suffices xs.length ≤ (List.range n).length by simpa using this
  apply MapCost.length_mono
  intro i
  by_cases hi : i ∈ xs
  · exact Nat.le_trans (MapCost.count_bound i nd)
      (List.count_pos_iff.mpr (List.mem_range.mpr (small i hi)))
  · simp [List.count_eq_zero.mpr hi]

/-- A seed set meeting every input by a monochromatic path allows
a suffix to be completed at an exact cost of one edge per missing
seed. No bound on the number of colours or tournament axiom is used. -/
theorem complete_seeds (bound : ∀ {i j}, E i j → i < n ∧ j < n)
    (xs : List Nat) (w : Word) (nd : xs.Nodup) (small : ∀ i ∈ xs, i < n)
    (cover : ∀ i, i < n → ∃ j ∈ xs, Reach E f i j)
    (ok : Legal E w) (right : ∀ i ∈ xs, play w i = f i) :
    ∃ v, Spells n E f v ∧ v.length + xs.length = n + w.length := by
  generalize dif : n - xs.length = d
  induction d using Nat.strongRecOn generalizing xs w with
  | ind d ih =>
    have le := size nd small
    by_cases done : ∀ i, i < n → i ∈ xs
    · have ge : (List.range n).length ≤ xs.length := by
        apply MapCost.length_mono
        intro i
        by_cases hi : i < n
        · exact Nat.le_trans (MapCost.count_bound i List.nodup_range)
            (List.count_pos_iff.mpr (done i hi))
        simp [List.count_eq_zero.mpr (mt List.mem_range.mp hi)]
      rw [List.length_range] at ge
      exact ⟨w,⟨ok,fun i hi => right i (done i hi)⟩,by omega⟩
    obtain ⟨z,hz⟩ := Classical.not_forall.mp done
    have hz' : z < n := Classical.byContradiction fun e => hz fun h' => False.elim (e h')
    have miss : z ∉ xs := fun m => hz fun _ => m
    obtain ⟨k,mk,path⟩ := cover z hz'
    obtain ⟨i,j,mi,mj,e,eq⟩ := reach_cross path miss mk
    have nd' := List.nodup_cons.mpr ⟨mi,nd⟩
    have small' : ∀ p ∈ i::xs, p < n := by
      intro p mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact (bound e).1
      · exact small p m
    have le' := size nd' small'
    simp only [List.length_cons] at le'
    have cover' : ∀ p, p < n → ∃ q ∈ i::xs, Reach E f p q := by
      intro p hp
      obtain ⟨q,mq,pq⟩ := cover p hp
      exact ⟨q,List.mem_cons_of_mem _ mq,pq⟩
    have right' : ∀ p ∈ i::xs, play ((i,j)::w) p = f p := by
      intro p hp
      by_cases pi : p = i
      · subst p; simp [play, right j mj, eq]
      · have pm := (List.mem_cons.mp hp).resolve_left pi
        simp [play, pi, right p pm]
    obtain ⟨v,hv,len⟩ := ih (n-(i::xs).length) (by simp only [List.length_cons]; omega)
      (i::xs) ((i,j)::w) nd' small' cover' (legal_cons.mpr ⟨e,ok⟩) right' rfl
    simp only [List.length_cons] at len
    exact ⟨v,hv,by omega⟩

/-- Correct seeds are credited even when they are not the two roots.
Prepend one monochromatic arc for every still unaccounted input. -/
theorem extend (h : Strong n E) (rx : Root n E f a x) (ry : Root n E f b y)
    (colors : ∀ z, z < n → f z = a ∨ f z = b)
    (xs : List Nat) (w : Word) (nd : xs.Nodup) (small : ∀ i ∈ xs, i < n)
    (mx : x ∈ xs) (my : y ∈ xs) (ok : Legal E w)
    (right : ∀ i ∈ xs, play w i = f i) (budget : w.length ≤ xs.length + 1) :
    Short n E f := by
  have cover : ∀ i, i < n → ∃ j ∈ xs, Reach E f i j := by
    intro i hi
    rcases colors i hi with ca | cb
    · exact ⟨x,mx,rx.reach i hi ca⟩
    · exact ⟨y,my,ry.reach i hi cb⟩
  obtain ⟨v,hv,len⟩ := complete_seeds h.bound xs w nd small cover ok right
  exact ⟨v,hv,by omega⟩

end Census.Tournament
