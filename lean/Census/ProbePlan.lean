import Census.ProbeChoice
import Census.ProbeLower
import Census.ProbePairs
import Census.ProbeQuota

/-! Exact number of nonadaptive return probes for ranks at least seven. -/
namespace Census.Probe

variable {n r a q b d k h : Nat} {cap : Nat → Nat}

def exception (r : Nat) (cap : Nat → Nat) : Nat :=
  if skipIndex r ∈ required r cap then skipIndex r else (required r cap).headD 0

def plan (r : Nat) (cap : Nat → Nat) :=
  (required r cap).erase (exception r cap)

theorem plan_length (r : Nat) (cap : Nat → Nat) :
    (plan r cap).length = (required r cap).length - 1 := by
  unfold plan exception
  split
  next h => exact List.length_erase_of_mem h
  next =>
    cases required r cap with
    | nil => rfl
    | cons x xs =>
      rw [List.headD_cons,List.erase_cons_head]
      simp

private theorem agrees {a q b d k : Nat} (ha : 0 < a) (hq : 0 < q)
    (div : q ∣ k) (eq : returns a q k = returns b d k) :
    d ∣ k ∧ a*q = b*d := by
  unfold returns at eq
  rw [if_pos div] at eq
  split at eq
  next h => exact ⟨h,eq⟩
  next => exact False.elim (Nat.ne_of_gt (Nat.mul_pos ha hq) eq)

private theorem ordered (shape : Rich r cap ∨ Sparse r cap)
    (safe : Rich r cap → Safe r h)
    (left : Admissible r cap a q) (right : Admissible r cap b d)
    (le : q ≤ d)
    (eq : ∀ k ∈ (required r cap).erase h, returns a q k = returns b d k) :
    a = b ∧ q = d := by
  obtain ⟨hq,ha,aq,ac⟩ := left
  obtain ⟨hd,hb,bd,bc⟩ := right
  have qr := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) aq
  have dr := Nat.le_trans (Nat.le_mul_of_pos_left _ hb) bd
  have byDiv (dvd : d ∣ q) (product : a*q = b*d) : a = b ∧ q = d := by
    have := Nat.le_of_dvd hq dvd
    have e : q = d := by omega
    rw [e] at product
    exact ⟨Nat.eq_of_mul_eq_mul_right hd product,e⟩
  have direct (mem : q ∈ required r cap) (ne : q ≠ h) : a = b ∧ q = d := by
    have x := agrees ha hq (Nat.dvd_refl q) (eq q ((List.mem_erase_of_ne ne).mpr mem))
    exact byDiv x.1 x.2
  by_cases high : r < 2*q
  · have one : a = 1 := by
      apply Classical.byContradiction
      intro x
      have := Nat.mul_le_mul_right q (show 2 ≤ a by omega)
      omega
    have one' : b = 1 := by
      apply Classical.byContradiction
      intro x
      have := Nat.mul_le_mul_right d (show 2 ≤ b by omega)
      omega
    by_cases ne : q ≠ h
    · exact direct (mem_required.mpr ⟨qr,.inl ⟨high,by omega⟩⟩) ne
    by_cases same : q = d
    · exact ⟨by omega,same⟩
    have mem : d ∈ (required r cap).erase h :=
      (List.mem_erase_of_ne (by omega : d ≠ h)).mpr
        (mem_required.mpr ⟨dr,.inl ⟨by omega,by omega⟩⟩)
    have prod := (agrees hb hd (Nat.dvd_refl d) (eq d mem).symm).2
    rw [one,one',Nat.one_mul,Nat.one_mul] at prod
    omega
  have rich : Rich r cap := by
    rcases shape with yes | no
    · exact yes
    have := no q hq (by omega)
    omega
  have hs := safe rich
  by_cases low : 3*q ≤ r
  · obtain ⟨k,first,second,div⟩ := pair_probes rich hs hq low
    have u := agrees ha hq div (eq k first)
    have v := agrees ha hq (Nat.dvd_add div (Nat.dvd_refl q)) (eq (k+q) second)
    exact byDiv ((Nat.dvd_add_iff_right u.1).mpr v.1) u.2
  obtain ⟨hh,_,odd,_⟩ := hs
  by_cases two : 2 ≤ cap q
  · exact direct (mem_required.mpr ⟨qr,.inr ⟨by omega,by omega,two⟩⟩) (by omega)
  have mem : 2*q ∈ (required r cap).erase h :=
    (List.mem_erase_of_ne (by omega : 2*q ≠ h)).mpr (mem_required.mpr
      ⟨by omega,.inl ⟨by omega,rich (2*q) (by omega) (by omega)⟩⟩)
  have prod := (agrees ha hq (Nat.dvd_mul_left q 2) (eq _ mem)).2
  have one : a = 1 := by omega
  have := Nat.le_mul_of_pos_left d hb
  have same : q = d := by rw [one,Nat.one_mul] at prod; omega
  exact byDiv (same ▸ Nat.dvd_refl _) prod

theorem plan_separates (hr : 7 ≤ r) (shape : Rich r cap ∨ Sparse r cap) :
    Separates r cap (plan r cap) := by
  have safe (rich : Rich r cap) : Safe r (exception r cap) := by
    have hs := skipIndex_safe hr
    have mem : skipIndex r ∈ required r cap := mem_required.mpr
      ⟨hs.2.1,.inl ⟨hs.1,rich _ hs.1 hs.2.1⟩⟩
    simpa [exception,mem] using hs
  constructor
  · intro k hk
    have := mem_required.mp (List.mem_of_mem_erase hk)
    omega
  · intro a q b d left right eq
    rcases Nat.le_total q d with le | le
    · exact ordered shape safe left right le eq
    obtain ⟨ab,qd⟩ := ordered shape safe right left le (fun k hk => (eq k hk).symm)
    exact ⟨ab.symm,qd.symm⟩

theorem optimal_probes (hr : 7 ≤ r) (hn : r < n) (m : Nat) :
    let cap := quota n r m
    Separates r cap (plan r cap) ∧
    (plan r cap).length = (required r cap).length - 1 ∧
    ∀ ks, Separates r cap ks → (plan r cap).length ≤ ks.length := by
  have shape := quota_shape (m := m) hn
  refine ⟨plan_separates hr shape, plan_length _ _, ?_⟩
  intro ks good
  rw [plan_length]
  exact probe_lower shape good

end Census.Probe
