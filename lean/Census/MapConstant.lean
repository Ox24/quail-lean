import Census.MapSpectrum

namespace Census.MapCost

variable {n b : Nat} {w : List Nat}

private theorem one_each (cover : Full n w) (len : w.length = n)
    (j : Nat) (hj : j < n) : w.count j = 1 := by
  have pos := List.count_pos_iff.mpr ((cover j).mpr hj)
  apply Classical.byContradiction
  intro ne
  have cmp (i : Nat) : (j::List.range n).count i ≤ w.count i := by
    have := count_bound i (List.nodup_range (n:=n))
    by_cases ji : j = i
    · subst i; rw [List.count_cons_self]; omega
    rw [List.count_cons_of_ne ji]
    by_cases hi : i < n
    · exact Nat.le_trans this (List.count_pos_iff.mpr ((cover i).mpr hi))
    simp [List.count_eq_zero.mpr (mt List.mem_range.mp hi)]
  have := length_mono cmp
  simp only [List.length_cons,List.length_range] at this
  omega

/-- A constant needs one occurrence at each site other than its value.
The value itself costs just one extra occurrence when full support is required. -/
theorem constant_cost (hn : 1 < n) (hb : b < n) :
    ∃ u v, Legal n u ∧ (∀ i, i < n → run n u i = b) ∧ u.length = n-1 ∧
      Full n v ∧ Same n u v ∧ v.length = n ∧
      (∀ j, j < n → u.count j = (if j = b then 0 else 1) ∧ v.count j = 1) ∧
      (∀ z, Same n u z → u.length ≤ z.length ∧ (Full n z → v.length ≤ z.length)) ∧
      ∀ d, Attains n u d ↔ ∀ j, j < n → j ≠ b → 0 < d j := by
  have pos : 0 < n := by omega
  let B := fun i : Nat => b+1+n*i
  let T := fun i : Nat => b+n*(i+1)
  have bp (i : Nat) : B (i+1) = B i+n := by unfold B; rw [Nat.mul_succ]; omega
  have tp (i : Nat) : T (i+1) = T i+n := by
    unfold T
    rw [Nat.mul_succ n (i+1)]
    omega
  have dom (i : Nat) : B (i+1) ≤ T i + 1 := by unfold B T; omega
  obtain ⟨u,valid,len,reach,_⟩ := route_blocks B T (Nat.zero_lt_succ 0) hn
    (fun i => by rw [bp]; omega) (fun i => by rw [tp]; omega) bp tp dom
  have size : u.length = n-1 := by
    simp [List.range_succ,B,T] at len
    omega
  have const (i : Nat) (hi : i < n) : run n u i = b := by
    have inRange : ∃ x, B 0 ≤ x ∧ x < B (0+1) ∧ x%n = i := by
      simp only [bp,B,Nat.mul_zero,Nat.add_zero]
      by_cases ib : b < i
      · exact ⟨i,by omega,by omega,Nat.mod_eq_of_lt hi⟩
      exact ⟨i+n,by omega,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hi]⟩
    obtain ⟨x,lo,up,eq⟩ := inRange
    rw [← eq,reach 0 (by decide) x lo up]
    simp [T,Nat.mod_eq_of_lt hb]
  let v := b::u
  have sv : v.length = n := by simp [v]; omega
  have same : Same n u v := by
    intro i hi
    change run n u i = run n u (step n b i)
    rw [const i hi,const]
    unfold step
    split
    · exact Nat.mod_lt _ pos
    · exact hi
  have all (z : List Nat) (eq : Same n u z) (j : Nat) (hj : j < n) (diff : j ≠ b) :
      j ∈ z := must_use (n:=n) (by rw [← eq j hj,const j hj]; exact Ne.symm diff)
  have allV : Full n v := by
    intro i
    constructor
    · intro hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact hb
      exact valid i m
    by_cases ib : i = b
    · intro _; simp [v,ib]
    exact fun hi => all v same i hi ib
  have counts (j : Nat) (hj : j < n) :
      u.count j = (if j = b then 0 else 1) ∧ v.count j = 1 := by
    have one := one_each allV sv j hj
    refine ⟨?_,one⟩
    by_cases eq : j = b
    · subst j; simp [v] at one; simpa
    simpa [v,List.count_cons,Ne.symm eq,eq] using one
  have legal : Legal n u := ⟨by intro e; subst u; simp at size; omega,valid⟩
  have legalV : Legal n v := ⟨same.nonempty hn legal,fun i => (allV i).mp⟩
  refine ⟨u,v,legal,const,size,allV,same,sv,counts,?_,?_⟩
  · intro z eq
    constructor
    · apply length_mono
      intro i
      by_cases hi : i < n
      · rw [(counts i hi).1]
        split
        · omega
        next diff => exact List.count_pos_iff.mpr (all z eq i hi diff)
      simp [List.count_eq_zero.mpr (mt (valid i) hi)]
    intro full
    apply length_mono
    intro i
    by_cases hi : i < n
    · rw [(counts i hi).2]
      exact List.count_pos_iff.mpr ((full i).mpr hi)
    simp [List.count_eq_zero.mpr (mt (allV i).mp hi)]
  intro d
  constructor
  · rintro ⟨z,_,eq,cnt⟩ i hi diff
    rw [← cnt i hi]; exact List.count_pos_iff.mpr (all z eq i hi diff)
  intro h
  by_cases zero : d b = 0
  · have cond (i : Nat) (hi : i < n) : u.count i ≤ d i ∧ (0 < d i ↔ i ∈ u) := by
      rw [← List.count_pos_iff,(counts i hi).1]
      split
      next eq => subst i; omega
      next diff => have := h i hi diff; omega
    obtain ⟨z,ok,_,act,ct⟩ := inflate hn valid d (fun i hi => (cond i hi).1)
      (fun i hi => (cond i hi).2)
    have st : Same n u z := fun i _ => (act i).symm
    exact ⟨z,⟨st.nonempty hn legal,ok⟩,st,ct⟩
  have allpos (i : Nat) (hi : i < n) : 0 < d i := by
    by_cases eq : i = b
    · subst i; omega
    exact h i hi eq
  obtain ⟨z,ok,_,act,ct⟩ := inflate hn legalV.2 d
    (fun i hi => by rw [(counts i hi).2]; exact allpos i hi)
    (fun i hi => ⟨fun _ => (allV i).mpr hi,fun _ => allpos i hi⟩)
  have st : Same n u z := fun i hi => (same i hi).trans (act i).symm
  exact ⟨z,⟨st.nonempty hn legal,ok⟩,st,ct⟩

end Census.MapCost
