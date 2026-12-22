import Census.Cut
import Census.Word

/-! The q-orbits based at the first a states are pairwise disjoint and
exhaust the periodic set. The word construction therefore realizes a reg_q. -/
namespace Census

variable {n r a q c u x y : Nat} {f : Nat → Nat}

structure Section (n a q : Nat) (f : Nat → Nat) : Prop where
  pos : 0 < q
  bound : a ≤ n
  first : ∀ {x}, x < a → First f q x
  away : ∀ {x j}, x < a → 0 < j → j < q → a ≤ it f j x

private theorem seed_disjoint (s : Section n a q f)
    (hx : x < a) (hy : y < a) (ne : x ≠ y) :
    ∀ z, z ∈ orbit f q x → z ∉ orbit f q y := by
  intro z hz hzy
  obtain ⟨i,hi,e⟩ := mem_orbit.mp hz
  have h := orbit_stable s.pos (s.first hy).1 hzy (q-i)
  rw [← e, ← it_add, Nat.add_sub_of_le (Nat.le_of_lt hi), (s.first hx).1] at h
  obtain ⟨j,hj,h'⟩ := mem_orbit.mp h
  cases j with
  | zero => exact ne h'.symm
  | succ j =>
    have gt := s.away hy (Nat.succ_pos j) hj
    rw [h'] at gt
    omega

def cycles (f : Nat → Nat) (q b : Nat) : List Nat :=
  (List.range b).flatMap (orbit f q)

theorem mem_cycles {b : Nat} : y ∈ cycles f q b ↔ ∃ z, z < b ∧ y ∈ orbit f q z := by
  simp [cycles]

theorem census (s : Section n a q f)
    {b : Nat} (hb : b ≤ a) : (cycles f q b).Nodup ∧ (cycles f q b).length = b*q := by
  induction b with
  | zero => simp [cycles]
  | succ b ih =>
    obtain ⟨hd,hs⟩ := ih (by omega)
    have e : cycles f q (b+1) = cycles f q b ++ orbit f q b := by
      simp [cycles, List.range_succ]
    rw [e, List.length_append, hs, orbit_size, Nat.succ_mul]
    refine ⟨List.pairwise_append.mpr ⟨hd,orbit_unique (s.first hb).1
      (s.first hb).2,?_⟩,rfl⟩
    intro z hz y hy e
    obtain ⟨x,hx,h⟩ := mem_cycles.mp hz
    subst y
    exact seed_disjoint s (by omega : x < a) hb (by omega) z h hy

theorem section_count (s : Section n a q f) (hc : Closed n f)
    (enters : ∀ y, y < n → it f q y = y → ∃ j, it f j y < a) : sig n f q = a*q := by
  have hq := s.pos
  obtain ⟨hd,hs⟩ := census s (Nat.le_refl a)
  change (fixed n f q).length = _
  rw [← hs]
  apply size_eq (fixed_nodup ..) hd
  intro y
  rw [mem_fixed, mem_cycles]
  constructor
  · rintro ⟨hy,ret⟩
    obtain ⟨j,hj⟩ := enters y hy ret
    rw [iter_mod ret] at hj
    have rem := Nat.mod_lt j hq
    have back : it f (q - j%q) (it f (j%q) y) = y := by
      rw [← it_add, Nat.add_sub_of_le (Nat.le_of_lt rem),ret]
    refine ⟨_,hj,mem_orbit.mpr ⟨(q-j%q)%q,Nat.mod_lt _ hq,?_⟩⟩
    rw [← iter_mod (s.first hj).1,back]
  · rintro ⟨x,hx,h⟩
    obtain ⟨j,_,rfl⟩ := mem_orbit.mp h
    have xlt : x < n := Nat.lt_of_lt_of_le hx s.bound
    exact ⟨iter_lt hc xlt _,by rw [it_comm,(s.first hx).1]⟩

theorem count_exact (p : Params r a q c u) (hn : r < n)
    (hf : Acts f r a c u) (hb : ∀ i, i < n → f i < r) : sig n f q = a*q := by
  have hq := Nat.zero_lt_of_lt p.short
  have hc : Closed n f := fun i hi => Nat.lt_trans (hb i hi) hn
  have sec : Section n a q f := by
    have := p.cap
    refine ⟨hq,by have := p.bounds.1; omega,seed_first p hf,?_⟩
    intro x j hx hj lt
    exact Nat.le_trans p.cap (above_seed p hf hx hj lt)
  apply section_count sec hc
  intro y hy ret
  have lt := hb _ (iter_lt hc hy (q-1))
  change it f (q-1+1) y < r at lt
  rw [Nat.sub_add_cancel hq,ret] at lt
  exact reaches_seed p hf lt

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
