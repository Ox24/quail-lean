import Census.TourCore

/-! A rank-two witness with cost exactly n+1 in every strong tournament.
No generation theorem for singular transformations is assumed. -/
namespace Census.Tournament

variable {E : Graph} {n a b x y z : Nat} {f : Nat → Nat} {w : Word}

def hard (a b z : Nat) : Nat := if z = b then a else b

private theorem fixed_absent (miss : x ∉ w.map Prod.fst) : play w x = x := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    simpa [play, miss.1] using ih miss.2

-- The first detour vertex would have to end at a too if it were
-- allowed to occur as a source at most once.
private theorem detour (ok : Legal E w) (moves : play w b = a)
    (ne : b ≠ a) (back : E a b) (h : Strong n E)
    (once : ∀ i, (w.map Prod.fst).count i ≤ 1) :
    ∃ z, z < n ∧ z ≠ b ∧ z ≠ a ∧ play w z = a := by
  induction w with
  | nil => exact False.elim (ne moves)
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨edge,rest⟩ := legal_cons.mp ok
    by_cases bi : b = i
    · subst i
      have jb : j ≠ b := by intro eq; subst j; exact h.asymm edge edge
      have ja : j ≠ a := by intro eq; subst j; exact h.asymm edge back
      simp only [play, if_pos rfl] at moves
      exact ⟨j,(h.bound edge).2,jb,ja,by simpa [play,jb] using moves⟩
    have single (p : Nat) : (w.map Prod.fst).count p ≤ 1 := by
      have := once p
      simp only [List.map_cons,List.count_cons] at this
      omega
    obtain ⟨z,hz,zb,za,mz⟩ := ih rest (by simpa [play,bi] using moves) single
    by_cases zi : z = i
    · subst z
      have hi := once i
      simp only [List.map_cons,List.count_cons_self] at hi
      have absent : i ∉ w.map Prod.fst := List.count_eq_zero.mp (by omega)
      exact False.elim (za ((fixed_absent absent).symm.trans mz))
    exact ⟨z,hz,zb,za,by simpa [play,zi] using mz⟩

theorem hard_lower (h : Strong n E) (back : E a b)
    (hw : Spells n E (hard a b) w) : n+1 ≤ w.length := by
  have ab : a ≠ b := by intro eq; subst a; exact h.asymm back back
  have mem (i : Nat) (hi : i < n) : i ∈ w.map Prod.fst := by
    apply Classical.byContradiction
    intro miss
    have eq := (fixed_absent miss).symm.trans (hw.2 i hi)
    by_cases ib : i = b
    · subst i; simp [hard,Ne.symm ab] at eq
    · simp [hard,ib] at eq
  apply Classical.byContradiction
  intro small
  have once (i : Nat) : (w.map Prod.fst).count i ≤ 1 := by
    apply Classical.byContradiction
    intro twice
    have cmp (j : Nat) : (i::List.range n).count j ≤ (w.map Prod.fst).count j := by
      have lt := MapCost.count_bound j (List.nodup_range (n:=n))
      by_cases ij : i = j
      · subst i; rw [List.count_cons_self]; omega
      rw [List.count_cons_of_ne ij]
      by_cases hj : j < n
      · exact Nat.le_trans lt (List.count_pos_iff.mpr (mem j hj))
      simp [List.count_eq_zero.mpr (mt List.mem_range.mp hj)]
    have := MapCost.length_mono cmp
    simp only [List.length_cons,List.length_range,List.length_map] at this
    exact small this
  have hb : play w b = a := by simpa [hard] using hw.2 b (h.bound back).2
  obtain ⟨z,hz,zb,_,za⟩ := detour hw.1 hb (Ne.symm ab) back h once
  exact ab (za.symm.trans (by simpa [hard,zb] using hw.2 z hz))

private theorem triangle (h : Strong n E) (hn : 1 < n) :
    ∃ b c a, E b c ∧ E c a ∧ E a b := by
  obtain ⟨i,b,hi,_,ib⟩ := h.cross (fun j => j = 0)
    ⟨0,by omega,rfl⟩ ⟨1,hn,by decide⟩
  have hn' := h.bound ib
  obtain ⟨c,a,hc,ha,ca⟩ := h.cross (E i)
    ⟨b,hn'.2,ib⟩ ⟨i,hn'.1,fun e => h.asymm e e⟩
  have ne : a ≠ i := by intro eq; subst a; exact h.asymm hc ca
  exact ⟨i,c,a,hc,ca,(h.total (h.bound ca).2 hn'.1 ne).resolve_right ha⟩

/-- Every strong tournament realizes a rank-two map whose shortest
word has length exactly n+1. The proof constructs a realizing word. -/
theorem hard_exists (h : Strong n E) (hn : 1 < n) :
    ∃ f, Two n f ∧ Exact n E f (n+1) := by
  obtain ⟨b,c,a,bc,ca,ab⟩ := triangle h hn
  obtain ⟨ha,hb⟩ := h.bound ab
  have ne : a ≠ b := by intro eq; subst a; exact h.asymm ab ab
  let f := hard a b
  have fa : f a = b := by simp [f,hard,ne]
  have fb : f b = a := by simp [f,hard]
  have col (i : Nat) (_ : i < n) : f i = b ∨ f i = a := by
    unfold f hard
    split <;> simp
  have ry : Root n E f a b := by
    refine ⟨hb,fb,?_⟩
    intro z _ cz
    by_cases eq : z = b
    · subst z; exact .refl
    simp [f,hard,eq,Ne.symm ne] at cz
  obtain ⟨u,ru⟩ := root_exists h ⟨a,ha,fa⟩
  obtain ⟨x,j,rx,nj,edge⟩ := h.cross (Root n E f b)
    ⟨u,ru.small,ru⟩ ⟨b,hb,fun r => ne (fb.symm.trans r.color)⟩
  have jb : j = b := by
    apply Classical.byContradiction
    intro jb
    exact nj (rx.advance (h.bound edge).2 edge (by simp [f,hard,jb]))
  subst j
  have xb : x ≠ b := by intro eq; subst x; exact h.asymm edge edge
  have xc : x ≠ c := by intro eq; subst x; exact h.asymm edge bc
  have bnc : b ≠ c := fun eq => h.asymm bc (by rw [eq] at bc ⊢; exact bc)
  let v : Word := [(b,c),(x,b),(c,a)]
  have right : ∀ i ∈ [x,b], play v i = f i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · simp [v,play,xb,rx.color, bnc]
    · have eq := List.mem_singleton.mp m
      subst i; simp [v,play,Ne.symm xc,fb]
  obtain ⟨w,ok,le⟩ := extend h rx ry col [x,b] v (by simp [xb])
    (by intro i hi; simp at hi; have := rx.small; omega)
    (by simp) (by simp) (by simp [v,bc,edge,ca]) right (by simp [v])
  refine ⟨f,⟨b,a,hb,ha,Ne.symm ne,⟨a,ha,fa⟩,⟨b,hb,fb⟩,col⟩,
    ⟨w,ok,Nat.le_antisymm le (hard_lower h ab ok)⟩,fun _ e => hard_lower h ab e⟩

end Census.Tournament
