import Census.ProbePlan

/-! Translate the decision problem on the finite code list into equality of
the full sequences for literally all allowed words. -/
namespace Census.Probe

def Determines (n r m : Nat) (ks : List Nat) : Prop :=
  (∀ k ∈ ks, 0 < k ∧ k ≤ r) ∧
  ∀ s t, (∃ w, Shows n r s w ∧ w.length = m) → (∃ w, Shows n r t w ∧ w.length = m) →
    (∀ k ∈ ks, s k = t k) → ∀ k, 0 < k → s k = t k

variable {n r m : Nat}

theorem determines_iff (hr : r < n) (ks : List Nat) :
    Determines n r m ks ↔ Separates r (quota n r m) ks := by
  constructor
  · rintro ⟨bounds,det⟩
    refine ⟨bounds,?_⟩
    rintro a q b d ⟨hq,ha,aq,ac⟩ ⟨hd,hb,bd,bc⟩ same
    have left := (spectrum_at (m := m) hr (returns a q)).mpr
      ⟨q,a,hq,Nat.le_trans (Nat.le_mul_of_pos_left _ ha) aq,ha,ac,fun _ _ => rfl⟩
    have right := (spectrum_at (m := m) hr (returns b d)).mpr
      ⟨d,b,hd,Nat.le_trans (Nat.le_mul_of_pos_left _ hb) bd,hb,bc,fun _ _ => rfl⟩
    exact returns_injective ha hq hb hd (det _ _ left right same)
  · rintro ⟨bounds,separate⟩
    refine ⟨bounds,?_⟩
    intro s t left right same
    obtain ⟨q,a,hq,_,ha,ac,eq⟩ := (spectrum_at hr s).mp left
    obtain ⟨d,b,hd,_,hb,bc,eq'⟩ := (spectrum_at hr t).mp right
    have ad : Admissible r (quota n r m) a q :=
      ⟨hq,ha,((quota_iff hr ha hq).mp ac).1,ac⟩
    have bd : Admissible r (quota n r m) b d :=
      ⟨hd,hb,((quota_iff hr hb hd).mp bc).1,bc⟩
    obtain ⟨rfl,rfl⟩ := separate a q b d ad bd (fun k hk =>
      (eq k (bounds k hk).1).symm.trans ((same k hk).trans (eq' k (bounds k hk).1)))
    exact fun k hk => (eq k hk).trans (eq' k hk).symm

theorem minimum_test (hr : 7 ≤ r) (hn : r < n) (m : Nat) :
    let cap := quota n r m
    Determines n r m (plan r cap) ∧
    (plan r cap).length = (required r cap).length - 1 ∧
    ∀ ks, Determines n r m ks → (plan r cap).length ≤ ks.length := by
  obtain ⟨ok,len,best⟩ := optimal_probes hr hn m
  exact ⟨(determines_iff hn _).mpr ok,len,fun ks h => best ks ((determines_iff hn ks).mp h)⟩

theorem example_plan :
    let ks := [5,6,7,8,9,10,12]
    Determines 17 12 60 ks ∧ ∀ l, Determines 17 12 60 l → 7 ≤ l.length := by
  have eq : plan 12 (quota 17 12 60) = [5,6,7,8,9,10,12] := by decide
  obtain ⟨ok,_,best⟩ := minimum_test (by decide : 7 ≤ 12) (by decide : 12 < 17) 60
  rw [eq] at ok best
  exact ⟨ok,best⟩

end Census.Probe
