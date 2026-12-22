import Census.Orbits
import Census.Lower

/-! Choose one starting point per distinct output, preferring all the
periodic points. Their displacements can be charged to disjoint letters. -/
namespace Census

variable {n r q : Nat} {f : Nat → Nat} {w : List Nat}

private theorem choose_section (q : Nat) (hq : 0 < q) :
    ∃ g : Nat → Nat, (∀ x, x < n → g (f x) < n ∧ f (g (f x)) = f x) ∧
      ∀ x, x ∈ fixed n f q → g (f x) = x := by
  classical
  have existsAt (y : Nat) :
      ∃ z, ((∃ x, x < n ∧ f x = y) → z < n ∧ f z = y) ∧
      (∀ x, x ∈ fixed n f q → f x = y → z = x) := by
    by_cases h : ∃ x, x ∈ fixed n f q ∧ f x = y
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨lt,ret⟩ := mem_fixed.mp hx
      refine ⟨x, fun _ => ⟨lt,rfl⟩,?_⟩
      intro z hz e
      have ret' := (mem_fixed.mp hz).2
      have eq := congrArg (it f (q-1)) e
      rw [← it_step, ← it_step, Nat.sub_add_cancel hq,ret,ret'] at eq
      exact eq.symm
    · have vac : ∀ z x, x ∈ fixed n f q → f x = y → z = x := by
        intro z x hx he
        exact False.elim (h ⟨x,hx,he⟩)
      by_cases hy : ∃ x, x < n ∧ f x = y
      · obtain ⟨x,hx,h⟩ := hy
        exact ⟨x,fun _ => ⟨hx,h⟩,vac x⟩
      · exact ⟨0,fun h => False.elim (hy h),vac 0⟩
  let g y := Classical.choose (existsAt y)
  have spec y := Classical.choose_spec (existsAt y)
  exact ⟨g,fun x hx => (spec _).1 ⟨x,hx,rfl⟩,fun x hx => (spec _).2 x hx rfl⟩

private theorem representatives (hr : Rank n f r) (hq : 0 < q) :
    ∃ xs : List Nat, xs.length = r ∧ xs.Pairwise (· < ·) ∧
      (∀ x ∈ xs, x < n) ∧ (xs.map f).Nodup ∧ (∀ x ∈ fixed n f q, x ∈ xs) := by
  obtain ⟨g,hg,hp⟩ := choose_section (f := f) q hq
  let xs := (List.range n).filter (fun x => g (f x) == x)
  have hmem : ∀ x, x ∈ xs ↔ x < n ∧ g (f x) = x := fun x => by simp [xs]
  have ord : xs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have e := congrArg g eq
    rw [((hmem _).mp (List.getElem_mem hi)).2, ((hmem _).mp (List.getElem_mem hj)).2] at e
    exact (Nat.ne_of_lt (List.pairwise_iff_getElem.mp ord i j hi hj lt)) e
  refine ⟨xs,?_,ord,fun x h => ((hmem x).mp h).1,nd,
    fun x h => (hmem x).mpr ⟨(mem_fixed.mp h).1,hp x h⟩⟩
  obtain ⟨ys,hd,hl,hm⟩ := hr
  rw [← List.length_map (f := f) (as := xs),← hl]
  apply size_eq nd hd
  intro y
  rw [List.mem_map,hm]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,((hmem _).mp hx).1,h⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hl,he⟩ := hg x hx
    exact ⟨_,(hmem _).mpr ⟨hl,congrArg g he⟩,he⟩

def extend (n r : Nat) (v : Nat → Nat) (i : Nat) := v (i%r) + n*(i/r)

theorem extend_small (n : Nat) (v : Nat → Nat) {i : Nat} (hi : i < r) :
    extend n r v i = v i := by
  simp [extend,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]

theorem extend_per (n : Nat) (v : Nat → Nat) (hr : 0 < r) (i : Nat) :
    extend n r v (i+r) = extend n r v i + n := by
  simp [extend,Nat.add_div_right _ hr,Nat.mul_succ,Nat.add_assoc]

theorem step_period {g : Nat → Nat} (hr : 0 < r) (hp : ∀ i, g (i+r) = g i + n)
    (hs : ∀ i, i < r → g i < g (i+1)) (i : Nat) : g i < g (i+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < r
    · exact hs i h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have := ih j (by omega)
      rw [Nat.add_comm r j, hp, Nat.add_right_comm j r 1,hp]
      omega

private def F (n : Nat) (w : List Nat) (x : Nat) := x + moves n w (x%n)

private theorem monotone_F {x y : Nat} (w : List Nat) (h : x ≤ y) :
    F n w x ≤ F n w y := by
  induction w generalizing x y with
  | nil => exact h
  | cons i w ih =>
    let g (t : Nat) := if t % n = i then t+1 else t
    have hg : g x ≤ g y := by
      by_cases z : x = y
      · exact Nat.le_of_eq (congrArg g z)
      · unfold g; split <;> split <;> omega
    have aux (t : Nat) : F n (i::w) t = F n w (g t) := by
      by_cases e : t%n = i
      · simp only [F,g,moves,step,if_pos e,Nat.mod_add_mod,Nat.add_assoc]
      · simp only [F,g,moves,step,if_neg e,Nat.zero_add]
    rw [aux,aux]
    exact ih hg

/-- Sorted starts and ends, together with the budget they consume. -/
theorem tracks (hr : Rank n (run n w) r) (hw : Full n w) (hn : 0 < n) (hp : 0 < r)
    (hq : 0 < q) :
    ∃ X Y : Nat → Nat, (∀ i, X i < X (i+1)) ∧ (∀ i, Y i < Y (i+1)) ∧
      (∀ i, X (i+r) = X i+n) ∧ (∀ i, Y (i+r) = Y i+n) ∧
      (∀ i, i < r → X i < n) ∧ (∀ i, X i < Y i) ∧
      (∀ i, Y i % n = run n w (X i % n)) ∧
      (∀ x, x ∈ fixed n (run n w) q → ∃ i, i < r ∧ X i = x) ∧
      ((List.range r).map (fun i => Y i - X i)).sum ≤ w.length := by
  obtain ⟨xs,hl,ord,lt,nd,sub⟩ := representatives hr hq
  let X := extend n r (fun i => xs.getD i 0)
  let Y i := F n w (X i)
  have xp : ∀ i, X (i+r) = X i + n := extend_per _ _ hp
  have yp (i : Nat) : Y (i+r) = Y i + n := by
    simp only [Y,F,xp,Nat.add_mod_right,Nat.add_right_comm (X i) n]
  have xe (i : Nat) (hi : i < xs.length) : X i = xs[i] := by
    unfold X
    rw [extend_small _ _ (by omega : i < r), List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  have small (i : Nat) (hi : i < r) : X i < n := by
    rw [xe i (by omega)]
    exact lt _ (List.getElem_mem _)
  have strict (i : Nat) (hi : i < r) : X i < X (i+1) := by
    by_cases e : i+1 = r
    · rw [e, ← Nat.zero_add r, xp]
      have := small i hi
      omega
    · rw [xe i (by omega),xe _ (by omega)]
      exact List.pairwise_iff_getElem.mp ord _ _ _ _ (by omega)
  have proj (i : Nat) : Y i % n = run n w (X i % n) := by
    rw [run_eq_mod hn w (Nat.mod_lt _ hn),Nat.mod_add_mod]
    rfl
  refine ⟨X,Y,step_period hp xp strict,step_period hp yp ?_,xp,yp,small,?_,proj,?_,?_⟩
  · intro i hi
    have le : Y i ≤ Y (i+1) := monotone_F w (Nat.le_of_lt (strict i hi))
    apply Nat.lt_of_le_of_ne le
    intro e
    have eq : Y i % n = Y (i+1) % n := congrArg (· % n) e
    rw [proj, proj, Nat.mod_eq_of_lt (small i hi)] at eq
    by_cases wrap : i+1 = r
    · rw [wrap, ← Nat.zero_add r,xp,Nat.add_mod_right,Nat.mod_eq_of_lt (small 0 hp)] at eq
      by_cases z : i = 0
      · rw [wrap, ← Nat.zero_add r,yp,z] at e; omega
      rw [xe i (by omega),xe 0 (by omega)] at eq
      exact (List.pairwise_iff_getElem.mp (List.pairwise_map.mp nd) 0 i
        (by omega) (by omega) (by omega)) eq.symm
    · rw [Nat.mod_eq_of_lt (small (i+1) (by omega)), xe i (by omega),xe _ (by omega)] at eq
      exact (List.pairwise_iff_getElem.mp (List.pairwise_map.mp nd) i (i+1)
        (by omega) (by omega) (by omega)) eq
  · intro i
    exact Nat.lt_add_of_pos_right (moves_pos ((hw _).mpr (Nat.mod_lt _ hn)))
  · intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (sub x hx)
    exact ⟨i,by omega,(xe i hi).trans e⟩
  · have eq : (List.range r).map (fun i => Y i - X i) = xs.map (moves n w) := by
      apply List.ext_getElem (by simp [hl])
      intro i h _
      have hi : i < r := by simpa using h
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      change X i + moves n w (X i % n) - X i = _
      rw [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt (small i hi),xe _ (by omega)]
    rw [eq]
    exact total_le_length n w xs nd

end Census
