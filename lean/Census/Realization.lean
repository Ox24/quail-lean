import Census.Cut
import Census.Word

/-! The q-orbits based at the first a states are pairwise disjoint and
exhaust the periodic set. The word construction therefore realizes a reg_q. -/
namespace Census

variable {n r a q c u x y : Nat} {f : Nat → Nat}

private theorem seed_disjoint (p : Params r a q c u) (hf : Acts f r a c u)
    (hx : x < a) (hy : y < a) (ne : x ≠ y) :
    ∀ z, z ∈ orbit f q x → z ∉ orbit f q y := by
  intro z hz hzy
  obtain ⟨i,hi,e⟩ := mem_orbit.mp hz
  have h := orbit_stable (Nat.zero_lt_of_lt p.short) (seed_first p hf hy).1 hzy (q-i)
  rw [← e, ← it_add, Nat.add_sub_of_le (Nat.le_of_lt hi), (seed_first p hf hx).1] at h
  obtain ⟨j,hj,h'⟩ := mem_orbit.mp h
  cases j with
  | zero => exact ne h'.symm
  | succ j =>
    have gt := above_seed p hf hy (Nat.succ_pos j) hj
    rw [h'] at gt
    have := p.cap
    omega

def cycles (f : Nat → Nat) (q b : Nat) : List Nat :=
  (List.range b).flatMap (orbit f q)

theorem mem_cycles {b : Nat} : y ∈ cycles f q b ↔ ∃ z, z < b ∧ y ∈ orbit f q z := by
  simp [cycles]

theorem census (p : Params r a q c u) (hf : Acts f r a c u)
    {b : Nat} (hb : b ≤ a) : (cycles f q b).Nodup ∧ (cycles f q b).length = b*q := by
  induction b with
  | zero => simp [cycles]
  | succ b ih =>
    obtain ⟨hd,hs⟩ := ih (by omega)
    have e : cycles f q (b+1) = cycles f q b ++ orbit f q b := by
      simp [cycles, List.range_succ]
    rw [e, List.length_append, hs, orbit_size, Nat.succ_mul]
    refine ⟨List.pairwise_append.mpr ⟨hd,orbit_unique (seed_first p hf hb).1
      (seed_first p hf hb).2,?_⟩,rfl⟩
    intro z hz y hy e
    obtain ⟨x,hx,h⟩ := mem_cycles.mp hz
    subst y
    exact seed_disjoint p hf (by omega : x < a) hb (by omega) z h hy

theorem count_exact (p : Params r a q c u) (hn : r < n)
    (hf : Acts f r a c u) (hb : ∀ i, i < n → f i < r) : sig n f q = a*q := by
  have hq := Nat.zero_lt_of_lt p.short
  have hc : Closed n f := fun i hi => Nat.lt_trans (hb i hi) hn
  obtain ⟨hd,hs⟩ := census p hf (Nat.le_refl a)
  change (fixed n f q).length = _
  rw [← hs]
  apply size_eq (fixed_nodup ..) hd
  intro y
  rw [mem_fixed, mem_cycles]
  constructor
  · rintro ⟨hy,ret⟩
    have lt := hb _ (iter_lt hc hy (q-1))
    change it f (q-1+1) y < r at lt
    rw [Nat.sub_add_cancel hq,ret] at lt
    obtain ⟨j,hj⟩ := reaches_seed p hf lt
    rw [iter_mod ret] at hj
    have rem := Nat.mod_lt j hq
    have back : it f (q - j%q) (it f (j%q) y) = y := by
      rw [← it_add, Nat.add_sub_of_le (Nat.le_of_lt rem),ret]
    refine ⟨_,hj,mem_orbit.mpr ⟨(q-j%q)%q,Nat.mod_lt _ hq,?_⟩⟩
    rw [← iter_mod (seed_first p hf hj).1,back]
  · rintro ⟨x,hx,h⟩
    obtain ⟨j,_,rfl⟩ := mem_orbit.mp h
    have xlt : x < n := by have := p.cap; have := p.bounds.1; omega
    exact ⟨iter_lt hc xlt _,by rw [it_comm,(seed_first p hf hx).1]⟩

/-- An explicit witness, including its length, for each admissible pair. -/
theorem construction (hn : r < n) (p : Params r a q c u) :
    let h := threshold c u a
    let w := word n r c h
    Full n w ∧ Rank n (run n w) r ∧ w.length = h + (n-r) + n*c ∧
    w.length ≤ n*r ∧ Profile n (run n w) a q := by
  obtain ⟨hc,_,hle,hfull,_⟩ := p.bounds
  have hr := Nat.zero_lt_of_lt hc
  obtain ⟨hw,l,rank,hb,acts⟩ := word_spec hr hn hc hle hfull
  have b := Nat.mul_le_mul_left n hc
  rw [Nat.mul_succ] at b
  exact ⟨hw,rank,l,by omega, profile_of_count (Nat.lt_trans hr hn)
    (Nat.zero_lt_of_lt p.short) (seed_first p acts p.pos) (count_exact p hn acts hb)⟩

theorem sufficient (hn : r < n) (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) :
    ∃ w, Full n w ∧ Rank n (run n w) r ∧ w.length ≤ n*r ∧ Profile n (run n w) a q := by
  obtain ⟨c,u,p⟩ := params_exist ha hq hs
  obtain ⟨hw,hr,_,hl,hp⟩ := construction hn p
  exact ⟨_,hw,hr,hl,hp⟩

end Census
