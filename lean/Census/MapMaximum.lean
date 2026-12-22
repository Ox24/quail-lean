import Census.MapSpectrum

/-! The maximum shortest length for a prescribed nonconstant map,
stratified by rank. Words need not use the whole alphabet. -/
namespace Census.MapCost

variable {n r : Nat} {u w : List Nat}

private theorem sublist_size {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  apply length_mono
  intro i
  by_cases h : i ∈ xs
  · exact Nat.le_trans (count_bound i nd) (List.count_pos_iff.mpr (sub i h))
  · simp [List.count_eq_zero.mpr h]

private theorem unique_rank {s : Nat} (hw : Rank n (run n w) r)
    (hu : Rank n (run n u) s) (same : Same n w u) : r = s := by
  obtain ⟨xs,nx,rfl,mx⟩ := hw
  obtain ⟨ys,ny,rfl,my⟩ := hu
  apply Nat.le_antisymm
  · apply sublist_size nx
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (mx i).mp hi
    exact (my _).mpr ⟨x,hx,(same x hx).symm⟩
  apply sublist_size ny
  intro i hi
  obtain ⟨x,hx,rfl⟩ := (my i).mp hi
  exact (mx _).mpr ⟨x,hx,same x hx⟩

private theorem multiple (hw : Rank n (run n w) r) (hr : 1 < r) : Varied n w := by
  obtain ⟨xs,nd,len,mem⟩ := hw
  match xs with
  | [] => simp at len; omega
  | [_] => simp at len; omega
  | a::b::_ =>
    obtain ⟨i,hi,eqi⟩ := (mem a).mp (by simp)
    obtain ⟨j,hj,eqj⟩ := (mem b).mp (by simp)
    exact ⟨i,j,hi,hj,by rw [eqi,eqj]; intro e; exact (List.nodup_cons.mp nd).1 (by simp [e])⟩

/-- On one arc of the input circle count interior inputs. On the other
arc count the available lifted outputs, including both endpoints. -/
theorem spread (rank : Rank n (run n w) r) {x y : Nat} (hx : x < n) (hy : y < n) :
    r + moves n w y ≤ n + moves n w x := by
  have pos : 0 < n := by omega
  let z := if y ≤ x then y+n else y
  have range : x < z ∧ z ≤ x+n ∧ z%n = y := by
    unfold z
    split <;> simp [Nat.mod_eq_of_lt hy] <;> omega
  let F := lift n w
  have fz : F z = z + moves n w y := by simp [F,lift,range.2.2]
  have fx : F (x+n) = x + moves n w x + n := by
    rw [show F (x+n) = lift n w x + n from lift_period _ _ x]
    simp [lift,Nat.mod_eq_of_lt hx]
  have le : F z ≤ F (x+n) := lift_mono _ _ range.2.1
  let a := (List.range (z-x-1)).map (fun i => F (x+1+i)%n)
  let b := (List.range (F (x+n)-F z+1)).map (fun i => (F z+i)%n)
  obtain ⟨xs,nd,len,mem⟩ := rank
  have sub : ∀ i ∈ xs, i ∈ a ++ b := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (mem _).mp hi
    let j' := if j ≤ x then j+n else j
    have jrange : x < j' ∧ j' ≤ x+n ∧ j'%n = j := by
      unfold j'
      split <;> simp [Nat.mod_eq_of_lt hj] <;> omega
    have act : F j'%n = run n w j := by
      rw [run_eq_mod pos _ hj]
      simp only [F,lift,jrange.2.2]
      rw [← Nat.mod_add_mod, jrange.2.2]
    rw [List.mem_append]
    by_cases first : j' < z
    · left
      apply List.mem_map.mpr
      exact ⟨j'-(x+1),List.mem_range.mpr (by omega),by rw [show x+1+(j'-(x+1)) = j' by omega]; exact act⟩
    right
    have lo : F z ≤ F j' := lift_mono _ _ (by omega)
    have hi : F j' ≤ F (x+n) := lift_mono _ _ jrange.2.1
    apply List.mem_map.mpr
    exact ⟨F j'-F z,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lo]; exact act⟩
  have h := sublist_size nd sub
  simp only [List.length_append,a,b,List.length_map,List.length_range] at h
  omega

private theorem sum_bound (xs : List Nat) (C : Nat) (f : Nat → Nat)
    (small : ∀ i ∈ xs, f i ≤ C) : (xs.map f).sum ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have step := small i (by simp)
    have rest := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem upper (hr : 1 < r) (rn : r < n) (hw : Legal n w) (rank : Rank n (run n w) r) :
    ∃ u, Legal n u ∧ Same n w u ∧ u.length ≤ r*(2*n-r-1) := by
  obtain ⟨u,v,xs,rk,p⟩ := pair_exists (by omega) hw (multiple rank hr)
  have size := unique_rank rank rk (fun _ _ => rfl)
  obtain ⟨x,hx,small⟩ := p.small
  have ru : Rank n (run n u) r := by
    obtain ⟨ys,nd,len,mem⟩ := rank
    refine ⟨ys,nd,len,fun i => ?_⟩
    rw [mem]
    exact ⟨fun ⟨j,hj,eq⟩ => ⟨j,hj,(p.action j hj).symm.trans eq⟩,
      fun ⟨j,hj,eq⟩ => ⟨j,hj,(p.action j hj).trans eq⟩⟩
  refine ⟨u,p.plain,p.action,?_⟩
  rw [← p.paidPlain.tight, size]
  apply sum_bound
  intro i hi
  have := spread ru hx (p.paidPlain.small i hi)
  omega

/-- One long fibre and r−1 singletons. Give every representative the
same displacement. The last input moves n−1 times, precluding a lower lift. -/
theorem witness (hr : 1 < r) (rn : r < n) :
    ∃ w, Legal n w ∧ Rank n (run n w) r ∧ w.length = r*(2*n-r-1) ∧
      ∀ z, Same n w z → w.length ≤ z.length := by
  let C := 2*n-r-1
  let B := fun i : Nat => i + i/r*(n-r)
  let T := fun i => B i + C
  have pos : 0 < r := by omega
  have sn : 0 < n := by omega
  have inc (i) : B i < B (i+1) := by
    have le : i/r ≤ (i+1)/r := (Nat.le_div_iff_mul_le pos).mpr
      (Nat.le_trans (Nat.div_mul_le_self i r) (Nat.le_succ i))
    unfold B
    have := Nat.mul_le_mul_right (n-r) le
    omega
  have per (i) : B (i+r) = B i+n := by
    unfold B
    rw [Nat.add_div_right _ pos,Nat.succ_mul]
    omega
  have tinc (i) : T i < T (i+1) := Nat.add_lt_add_right (inc i) _
  have tper (i) : T (i+r) = T i+n := by unfold T; rw [per]; omega
  have head : B 0 = 0 := by simp [B]
  have endB : B r = n := by simpa [head] using per 0
  have last : B (r-1) = r-1 := by simp [B,Nat.div_eq_of_lt (by omega : r-1 < r)]
  have dom (i) : B (i+1) ≤ T i + 1 := by
    have walk (j : Nat) (hp : 0 < j) : B (i+1) ≤ B (i+j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases nz : 0 < j
        · exact Nat.le_trans (ih nz) (Nat.le_of_lt (inc (i+j)))
        simp [show j=0 by omega]
    have := walk r pos
    rw [per] at this
    unfold T C
    omega
  obtain ⟨w,ok,len,get,motion⟩ := route_blocks B T pos rn inc tinc per tper dom
  have length : w.length = r*C := by
    have sub (i : Nat) : T i - B i = C := by unfold T; omega
    simp [sub,List.map_const',len,List.sum_replicate_nat]
  have ne : w ≠ [] := by
    have large : 0 < w.length := by rw [length]; exact Nat.mul_pos pos (by unfold C; omega)
    intro eq
    simp [eq] at large
  let ys := (List.range r).map (fun i => T i%n)
  have diff : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj d eq
    exact d (route_injective tinc tper (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
  have atB (i : Nat) (hi : i < r) := get i hi (B i) (Nat.le_refl _) (inc i)
  have rank : Rank n (run n w) r := by
    refine ⟨ys,diff,by simp [ys],?_⟩
    intro z
    unfold ys
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,Nat.mod_lt _ sn,atB i (List.mem_range.mp hi)⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,lo,up⟩ := block_index (B:=B) (r:=r) (by omega : B 0 ≤ x) (by omega)
      exact ⟨i,List.mem_range.mpr hi,by simpa [Nat.mod_eq_of_lt hx] using (get i hi _ lo up).symm⟩
  have paid : Efficient n w (anchors n r B) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ sn
    · rw [anchors,List.map_map]
      simp only [Function.comp_def]
      rw [List.map_congr_left (fun i hi => atB i (List.mem_range.mp hi))]
      exact diff
    · rw [anchors,List.map_map,len]
      exact congrArg List.sum (List.map_congr_left
        (fun i hi => motion i (List.mem_range.mp hi) (B i) (Nat.le_refl _) (inc i)))
  have small : moves n w (n-1) < n := by
    have h := motion (r-1) (by omega) (n-1) (by omega) (by rw [show r-1+1=r by omega]; omega)
    rw [Nat.mod_eq_of_lt (by omega : n-1 < n)] at h
    unfold T C at h
    omega
  refine ⟨w,⟨ne,ok⟩,rank,length,?_⟩
  intro z same
  exact length_mono (paid.le sn same (moves_le_of_seed sn (multiple rank hr) same
    ⟨n-1,by omega,by omega⟩))

theorem maximum (hr : 1 < r) (rn : r < n) :
    (∀ w, Legal n w → Rank n (run n w) r →
      ∃ u, Legal n u ∧ Same n w u ∧ u.length ≤ r*(2*n-r-1)) ∧
    ∃ w, Legal n w ∧ Rank n (run n w) r ∧ w.length = r*(2*n-r-1) ∧
      ∀ z, Same n w z → w.length ≤ z.length :=
  ⟨fun _ => upper hr rn,witness hr rn⟩

end Census.MapCost
