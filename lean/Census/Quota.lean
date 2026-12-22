import Census.Sharp
import Census.Questions

/-! A budget-indexed description. For each q the columns are numbered from
1 through quota, without holes or duplicate positive-time profiles. -/
namespace Census

def squareCost (r q : Nat) :=
  (q-r%q)*(r/q)*(r/q) + r%q*(r/q+1)*(r/q+1)

def quota (n r m q : Nat) :=
  min (r/q) ((m - squareCost r q)/(n-r))

def returns (a q k : Nat) := if q ∣ k then a*q else 0

variable {n r a q m : Nat}

theorem quota_iff (hr : r < n) (ha : 0 < a) (hq : 0 < q) :
    a ≤ quota n r m q ↔ a*q ≤ r ∧ optimum n r a q ≤ m := by
  have diff : 0 < n-r := by omega
  have pos := Nat.mul_pos ha diff
  unfold quota optimum squareCost
  rw [Nat.le_min, Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le diff]
  omega

theorem returns_injective {b d : Nat} (ha : 0 < a) (hq : 0 < q) (hb : 0 < b)
    (hd : 0 < d) (eq : ∀ k, 0 < k → returns a q k = returns b d k) :
    a = b ∧ q = d := by
  have l := eq q hq
  have h := eq d hd
  unfold returns at l h
  rw [if_pos (Nat.dvd_refl q)] at l
  rw [if_pos (Nat.dvd_refl d)] at h
  have le : d ∣ q := by
    by_cases v : d ∣ q
    · exact v
    rw [if_neg v] at l
    exact False.elim (Nat.ne_of_gt (Nat.mul_pos ha hq) l)
  have ge : q ∣ d := by
    by_cases v : q ∣ d
    · exact v
    rw [if_neg v] at h
    exact False.elim (Nat.ne_of_gt (Nat.mul_pos hb hd) h.symm)
  rw [if_pos le] at l
  have e := Nat.dvd_antisymm ge le
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_right hq l,rfl⟩

theorem spectrum_at (hr : r < n) (s : Nat → Nat) :
    (∃ w, Shows n r s w ∧ w.length = m) ↔
      ∃ q a, 0 < q ∧ q ≤ r ∧ 0 < a ∧ a ≤ quota n r m q ∧
        ∀ k, 0 < k → s k = returns a q k := by
  constructor
  · rintro ⟨w,⟨hw,rk,e⟩,hl⟩
    obtain ⟨a,q,ha,hq,hs,h⟩ := necessary (Nat.zero_lt_of_lt hr) rk
    have le := (sharp hr ha hq hs).mp ⟨w,hw,rk,h,hl⟩
    exact ⟨q,a,hq,Nat.le_trans (Nat.le_mul_of_pos_left _ ha) hs,
      ha,(quota_iff hr ha hq).mpr ⟨hs,le⟩,fun k hk => (e k hk).symm.trans (h k hk)⟩
  · rintro ⟨q,a,hq,_,ha,h,e⟩
    obtain ⟨hs,le⟩ := (quota_iff hr ha hq).mp h
    obtain ⟨w,hw,rk,hp,hl⟩ := (sharp hr ha hq hs).mpr le
    exact ⟨w,⟨hw,rk,fun k hk => (hp k hk).trans (e k hk).symm⟩,hl⟩

end Census
