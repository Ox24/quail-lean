import Census.Sharp

/-! A sound finite test for a submitted word. The first nonzero return
count fixes the full infinite sequence by the common period theorem. -/
namespace Census

def imageList (n : Nat) (w : List Nat) :=
  (List.range n).filter (fun y => ((List.range n).map (run n w)).contains y)

theorem image_rank {n r : Nat} {w : List Nat} (h : (imageList n w).length = r) :
    Rank n (run n w) r := by
  refine ⟨_,List.nodup_range.sublist List.filter_sublist,h,?_⟩
  intro y
  simp only [imageList,List.mem_filter,List.mem_range,List.contains_iff_mem,List.mem_map]
  exact ⟨fun h => h.2, fun ⟨x,hx,e⟩ => ⟨e ▸ run_lt w hx,x,hx,e⟩⟩

def feasible (n r a q : Nat) (w : List Nat) : Bool :=
  decide (r < n ∧ 0 < a ∧ 0 < q ∧ a*q ≤ r ∧
    (∀ i ∈ w, i < n) ∧ (∀ i ∈ List.range n, i ∈ w) ∧ (imageList n w).length = r ∧
    sig n (run n w) q = a*q ∧ ∀ k ∈ List.range q, 0 < k → sig n (run n w) k = 0)

def Valid (n r a q : Nat) (w : List Nat) : Prop :=
  Full n w ∧ Rank n (run n w) r ∧ Profile n (run n w) a q

theorem verify_word {n r a q : Nat} {w : List Nat} (h : feasible n r a q w = true) :
    Valid n r a q w ∧ ∀ v, Valid n r a q v → optimum n r a q ≤ v.length := by
  unfold feasible at h
  obtain ⟨hn,ha,hq,hs,alphabet,cover,size,cnt,early⟩ := of_decide_eq_true h
  have rank := image_rank size
  have pos := Nat.mul_pos ha hq
  have full : Full n w := fun i => ⟨alphabet i,fun hi => cover i (List.mem_range.mpr hi)⟩
  refine ⟨⟨full,rank,?_⟩,fun v hv => (sharp hn ha hq hs).mp ⟨v,hv.1,hv.2.1,hv.2.2,rfl⟩⟩
  obtain ⟨b,d,hb,hd,_,p⟩ := necessary (Nat.zero_lt_of_lt hn) rank
  have pd := p q hq
  rw [cnt] at pd
  split at pd
  next dvd =>
    have le := Nat.le_of_dvd hq dvd
    by_cases lt : d < q
    · have zero := early d (List.mem_range.mpr lt) hd
      rw [p d hd, if_pos (Nat.dvd_refl d)] at zero
      omega
    · have eq : d = q := by omega
      subst d
      have eq' := Nat.eq_of_mul_eq_mul_right hq pd
      exact eq' ▸ p
  next => omega

def Optimal (n r a q : Nat) (w : List Nat) : Prop :=
  Valid n r a q w ∧ ∀ v, Valid n r a q v → w.length ≤ v.length

theorem verify_optimal {n r a q : Nat} {w : List Nat}
    (h : feasible n r a q w = true) (len : w.length = optimum n r a q) :
    Optimal n r a q w := by
  obtain ⟨hw,bound⟩ := verify_word h
  exact ⟨hw,fun v hv => len.symm ▸ bound v hv⟩

/-- First strict comparison returned by the two proposal agents and critic. -/
theorem first_improvement :
    let u := [0,2,3,1,0,2,3]
    let v := [0,1,3,0,2,3]
    word 4 2 1 1 = u ∧ Valid 4 2 1 1 u ∧ Optimal 4 2 1 1 v ∧ v.length < u.length := by
  refine ⟨by decide,(verify_word (by decide : feasible 4 2 1 1 [0,2,3,1,0,2,3] = true)).1,
    verify_optimal (by decide) (by decide),by decide⟩

end Census
