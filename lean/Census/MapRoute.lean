import Census.MapBlocks

/-! Route the least possible lift and its translate by a single turn,
starting with an arbitrary nonempty realization. -/
namespace Census.MapCost

variable {n r k : Nat} {B : Nat → Nat} {w u v xs : List Nat}

def Legal (n : Nat) (w : List Nat) : Prop := w ≠ [] ∧ ∀ i ∈ w, i < n

theorem Same.symm (h : Same n w u) : Same n u w := fun i hi => (h i hi).symm

theorem Same.trans (h : Same n w u) (g : Same n u v) : Same n w v :=
  fun i hi => (h i hi).trans (g i hi)

theorem Same.varied (h : Same n w u) (hw : Varied n w) : Varied n u := by
  obtain ⟨i,j,hi,hj,d⟩ := hw
  exact ⟨i,j,hi,hj,by rw [← h i hi, ← h j hj]; exact d⟩

theorem Same.nonempty (h : Same n w u) (hn : 1 < n) (hw : Legal n w) : u ≠ [] := by
  intro e
  subst u
  cases w with
  | nil => exact hw.1 rfl
  | cons i w =>
    have hi := hw.2 i (by simp)
    have hj := Nat.mod_lt (i+1) (show 0 < n by omega)
    have diff : (i+1)%n ≠ i := by
      by_cases lt : i+1 < n
      · rw [Nat.mod_eq_of_lt lt]; omega
      rw [show i+1 = n by omega,Nat.mod_self]; omega
    have d1 := h i hi
    have d2 := h _ hj
    change run n w (step n i i) = i at d1
    change run n w (step n i ((i+1)%n)) = (i+1)%n at d2
    simp [step,diff] at d1 d2
    exact diff (d2.symm.trans d1)

def anchors (n r : Nat) (B : Nat → Nat) := (List.range r).map (fun i => B i % n)

theorem Blocks.contains (p : Blocks n r B (lift n w)) {x : Nat} (hx : x < n) :
    ∃ i y, i < r ∧ B i ≤ y ∧ y < B (i+1) ∧ y % n = x := by
  have br : B r = B 0+n := by simpa using p.periodic 0
  have bn := p.origin
  have inside : ∃ y, B 0 ≤ y ∧ y < B r ∧ y%n = x := by
    by_cases h : B 0 ≤ x
    · exact ⟨x,h,by omega,Nat.mod_eq_of_lt hx⟩
    exact ⟨x+n,by omega,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hx]⟩
  obtain ⟨y,lo,hi,eq⟩ := inside
  obtain ⟨i,hi,il,iu⟩ := block_index lo hi
  exact ⟨i,y,hi,il,iu,eq⟩

theorem Blocks.routeAt (p : Blocks n r B (lift n w)) (hn : 1 < n) (hw : Legal n w)
    (floor : ∀ i, i < n → n*k ≤ moves n w i) (turns : Nat) :
    ∃ u, Legal n u ∧ Same n w u ∧ Efficient n u (anchors n r B) ∧
      Rank n (run n w) r ∧ ∀ i, i < n → moves n u i + n*k = moves n w i + n*turns := by
  have pos : 0 < n := by omega
  let T := fun i => lift n w (B i) - n*k + n*turns
  have bound (z : Nat) : z + n*k ≤ lift n w z := by
    unfold lift
    exact Nat.add_le_add_left (floor _ (Nat.mod_lt z pos)) _
  have ts (i : Nat) : T i < T (i+1) := by
    have := bound (B i)
    have := p.rises i
    unfold T
    omega
  have tp (i : Nat) : T (i+r) = T i+n := by
    have := bound (B i)
    unfold T
    rw [p.periodic,lift_period]
    omega
  have dom (i : Nat) : B (i+1) ≤ T i + 1 := by
    have := p.inc i
    have edge := p.constant i (B (i+1)-1) (by omega) (by omega)
    have := bound (B (i+1)-1)
    unfold T
    omega
  obtain ⟨u,ok,len,reach,travel⟩ := route_blocks B T p.pos p.spare p.inc ts p.periodic tp dom
  have eq (x : Nat) (hx : x < n) : moves n u x + n*k = moves n w x + n*turns := by
    obtain ⟨i,y,hi,lo,up,yx⟩ := p.contains hx
    have mv := travel i hi y lo up
    unfold T at mv
    rw [yx,← p.constant i y lo up,lift,yx] at mv
    have := floor x hx
    omega
  have same : Same n w u := by
    intro x hx
    rw [run_eq_mod pos _ hx,run_eq_mod pos _ hx]
    have he := congrArg (fun z => (x+z)%n) (eq x hx)
    simp only [← Nat.add_assoc, Nat.add_mul_mod_self_left] at he
    exact he.symm
  have atB (i : Nat) (hi : i < r) := reach i hi (B i) (Nat.le_refl _) (p.inc i)
  have vs : (anchors n r B).map (run n u) = (List.range r).map (fun i => T i%n) := by
    rw [anchors,List.map_map]
    exact List.map_congr_left (fun i hi => atB i (List.mem_range.mp hi))
  have distinct : ((List.range r).map (fun i => T i%n)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne he
    exact ne (route_injective ts tp (List.mem_range.mp hi) (List.mem_range.mp hj) he)
  refine ⟨u,⟨same.nonempty hn hw,ok⟩,same,⟨?_,by rw [vs]; exact distinct,?_⟩,?_,eq⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.mod_lt _ pos
  · rw [anchors,List.map_map,len]
    apply congrArg List.sum
    exact List.map_congr_left (fun i hi =>
      travel i (List.mem_range.mp hi) (B i) (Nat.le_refl _) (p.inc i))
  refine ⟨_,distinct,by simp,?_⟩
  intro z
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,e⟩
    have below := Nat.mod_lt (B i) pos
    exact ⟨_,below,(same _ below).trans ((atB i (List.mem_range.mp hi)).trans e)⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,y,hi,lo,up,yx⟩ := p.contains hx
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    rw [← reach i hi y lo up,yx,← same x hx,e]

theorem floor_turns (hn : 0 < n) (w : List Nat) :
    ∃ k, (∀ i, i < n → n*k ≤ moves n w i) ∧ ∃ x, x < n ∧ moves n w x < n*k+n := by
  obtain ⟨d,⟨x,hx,dx⟩,minD⟩ := least (P:=fun d => ∃ x, x < n ∧ moves n w x = d)
    ⟨_,0,hn,rfl⟩
  have div := Nat.mod_add_div d n
  have lt := Nat.mod_lt d hn
  refine ⟨d/n,?_,x,hx,by omega⟩
  intro i hi
  have := minD _ ⟨i,hi,rfl⟩
  omega

end Census.MapCost
