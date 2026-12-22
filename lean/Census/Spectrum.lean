import Census.Orbits
import Census.Uniform

/-! Every product on a nonempty cycle has a single common least period. Its
fixed-point sequence is thus determined by this period and the number of cycles. -/
namespace Census

variable {n q x r : Nat} {f : Nat → Nat} {w : List Nat}

def Profile (n : Nat) (f : Nat → Nat) (a q : Nat) : Prop :=
  ∀ k, 0 < k → sig n f k = if q ∣ k then a*q else 0

def First (f : Nat → Nat) (q x : Nat) : Prop :=
  it f q x = x ∧ ∀ i, 0 < i → i < q → it f i x ≠ x

private theorem split_len (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun i => !(p i))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases he : p i <;> simp [he] <;> omega

/-- Removing one complete orbit preserves forward closure. -/
private theorem divide_closed (hq : 0 < q) (xs : List Nat)
    (hd : xs.Nodup) (hs : ∀ i, i ∈ xs → f i ∈ xs)
    (hf : ∀ i, i ∈ xs → First f q i) : q ∣ xs.length := by
  suffices ∀ b, xs.length ≤ b → q ∣ xs.length from this _ (Nat.le_refl _)
  intro b
  induction b generalizing xs with
  | zero =>
    intro h
    rw [show xs.length = 0 by omega]
    exact Nat.dvd_zero _
  | succ b ih =>
    intro h
    by_cases ne : xs = []
    · simp [ne]
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs ne
    obtain ⟨hr,he⟩ := hf i hi
    let o := orbit f q i
    have sub : ∀ a, a ∈ o → a ∈ xs := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_orbit.mp ha
      clear ha
      induction j with
      | zero => exact hi
      | succ j hj => exact hs _ (hj (by omega))
    let rest := xs.filter (fun z => !o.contains z)
    have mem : ∀ z, z ∈ rest ↔ z ∈ xs ∧ z ∉ o := by
      intro z
      simp [rest]
    have len : q + rest.length = xs.length := by
      have e : (xs.filter o.contains).length = o.length := by
        apply size_eq (hd.sublist List.filter_sublist) (orbit_unique hr he)
        intro z
        simp only [List.mem_filter, List.contains_iff_mem]
        exact ⟨fun h => h.2, fun hz => ⟨sub z hz,hz⟩⟩
      have l := split_len xs o.contains
      rw [e, orbit_size] at l
      exact l
    have stable : ∀ z, z ∈ rest → f z ∈ rest := by
      intro z hz
      obtain ⟨hz',hout⟩ := (mem z).mp hz
      apply (mem _).mpr
      refine ⟨hs _ hz', fun ho => hout ?_⟩
      have h' := orbit_stable hq hr ho (q-1)
      rw [← it_step, Nat.sub_add_cancel hq, (hf z hz').1] at h'
      exact h'
    have d := ih rest (hd.sublist List.filter_sublist) stable
      (fun z hz => hf z ((mem z).mp hz).1) (by omega)
    rw [← len]
    exact Nat.dvd_add (Nat.dvd_refl q) d

theorem profile_of_count {a : Nat} (hx : x < n) (hq : 0 < q)
    (hp : First (run n w) q x) (hcnt : sig n (run n w) q = a*q) :
    Profile n (run n w) a q := by
  intro k hk
  split
  next dvd =>
    rw [← hcnt]
    apply size_eq (fixed_nodup ..) (fixed_nodup ..)
    intro y
    rw [mem_fixed, mem_fixed]
    constructor
    · rintro ⟨hy,hr⟩
      exact ⟨hy, uniform w hx hy hp.1 ⟨k,hk,hr⟩⟩
    · rintro ⟨hy,hr⟩
      obtain ⟨t,rfl⟩ := dvd
      exact ⟨hy,it_repeats hr t⟩
  next ndvd =>
    have e : fixed n (run n w) k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y h
      obtain ⟨hy,hr⟩ := mem_fixed.mp h
      exact ndvd (divides_return hq hp.1 hp.2 (uniform w hy hx hr ⟨q,hq,hp.1⟩))
    simp [sig,e]

theorem necessary (hn : 0 < n) (hr : Rank n (run n w) r) :
    ∃ a q, 0 < a ∧ 0 < q ∧ a*q ≤ r ∧ Profile n (run n w) a q := by
  obtain ⟨x,hx,hper⟩ := finite_periodic (f := run n w) hn (fun _ => run_lt w)
  obtain ⟨q,hq,hrx,he⟩ := min_return hper
  let xs := fixed n (run n w) q
  have pos : 0 < xs.length := List.length_pos_of_mem (mem_fixed.mpr ⟨hx,hrx⟩)
  have size : xs.length ≤ r := by
    obtain ⟨ys,_,hl,hmem⟩ := hr
    rw [← hl]
    apply size_mono (fixed_nodup ..)
    intro i hi
    obtain ⟨hi',ret⟩ := mem_fixed.mp hi
    apply (hmem i).mpr
    refine ⟨_,iter_lt (f := run n w) (fun _ => run_lt w) hi' (q-1),?_⟩
    rw [← show it (run n w) (q-1+1) i = run n w (it (run n w) (q-1) i) from rfl,
        Nat.sub_add_cancel hq,ret]
  have dvd : q ∣ xs.length := by
    apply divide_closed (f := run n w) hq xs (fixed_nodup ..)
    · intro i hi
      obtain ⟨hi',ret⟩ := mem_fixed.mp hi
      apply mem_fixed.mpr
      exact ⟨run_lt w hi', by rw [← it_step, it,ret]⟩
    · intro i hi
      obtain ⟨hi',ret⟩ := mem_fixed.mp hi
      exact ⟨ret,fun j _ lt eq => he j (by assumption) lt (uniform w hi' hx eq hper)⟩
  obtain ⟨a,ha⟩ := dvd
  rw [Nat.mul_comm] at ha
  have apos : 0 < a := by
    by_cases e : a = 0
    · rw [e, Nat.zero_mul] at ha; omega
    · omega
  exact ⟨a,q,apos,hq,by omega,profile_of_count hx hq ⟨hrx,he⟩ ha⟩

end Census
