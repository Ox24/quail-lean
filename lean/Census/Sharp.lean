import Census.Balanced
import Census.Route
import Census.Windows
import Census.Anchors

/-! Exact minimum full-alphabet length for an individual return profile. -/
namespace Census

variable {n r a q m : Nat}

theorem individual_lower (hr : r < n) (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r)
    {w : List Nat} (hw : Full n w) (rk : Rank n (run n w) r)
    (cnt : sig n (run n w) q = a*q) : optimum n r a q ≤ w.length := by
  have hp := Nat.lt_of_lt_of_le (Nat.mul_pos ha hq) hs
  obtain ⟨X,Y,xlt,ylt,xp,yp,xs,pos,proj,sub,cost⟩ :=
    tracks rk hw (Nat.zero_lt_of_lt hr) hp hq
  obtain ⟨U,ult,up,skip⟩ :=
    anchors X Y ha hq hs hr xlt ylt xp yp xs pos proj (fun _ => run_lt w) cnt sub
  exact Nat.le_trans (window_bound X Y U ha hq hs hr xlt ylt ult xp yp up skip) cost

namespace Balanced
variable {c b : Nat}

private theorem distance_sum (p : Plan n r a q c b) {l : Nat} (hl : l ≤ r) :
    sumN l (fun i => goal n r c b i - start n r a i) =
      min l a * (n-r) + min l (b*c) * c + (l-b*c)*(c+1) := by
  induction l with
  | zero => simp [sumN]
  | succ l ih =>
    rw [sumN_succ, ih (by omega), goal_at hl, start_at p (by omega : l ≤ r)]
    have sz := p.sizes
    by_cases h : l < a
    · have h' : l < b*c := by omega
      rw [if_pos h,if_pos h',Nat.min_eq_left (by omega : l ≤ a),
          Nat.min_eq_left (by omega : l+1 ≤ a),Nat.min_eq_left (by omega : l ≤ b*c),
          Nat.min_eq_left (by omega : l+1 ≤ b*c),Nat.succ_mul,Nat.succ_mul,
          Nat.sub_eq_zero_of_le (by omega : l+1 ≤ b*c),Nat.sub_eq_zero_of_le (by omega : l ≤ b*c)]
      omega
    rw [if_neg h,Nat.min_eq_right (by omega : a ≤ l),Nat.min_eq_right (by omega : a ≤ l+1)]
    by_cases h' : l < b*c
    · rw [if_pos h', Nat.min_eq_left (by omega : l ≤ b*c),
          Nat.min_eq_left (by omega : l+1 ≤ b*c),Nat.succ_mul,
          Nat.sub_eq_zero_of_le (by omega : l+1 ≤ b*c),Nat.sub_eq_zero_of_le (by omega : l ≤ b*c)]
      omega
    rw [if_neg h',Nat.min_eq_right (by omega : b*c ≤ l),
        Nat.min_eq_right (by omega : b*c ≤ l+1),show l+1-b*c = (l-b*c)+1 by omega,Nat.succ_mul]
    omega

theorem cost (p : Plan n r a q c b) :
    sumN r (fun i => goal n r c b i - start n r a i) =
      a*(n-r) + b*c*c + (q-b)*(c+1)*(c+1) := by
  have sz := p.sizes
  have sum := p.sum
  have := Nat.mul_le_mul_right c p.hi
  have eq : r-b*c = (q-b)*(c+1) := by rw [Nat.mul_succ,Nat.sub_mul]; omega
  rw [distance_sum p (Nat.le_refl _),Nat.min_eq_right (by omega : a ≤ r),
      Nat.min_eq_right (by omega : b*c ≤ r),eq]
end Balanced

theorem individual_upper (hr : r < n) (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) :
    ∃ w, Full n w ∧ Rank n (run n w) r ∧ Profile n (run n w) a q ∧
      w.length = optimum n r a q := by
  have p := Balanced.plan hr ha hq hs
  have rp := Nat.lt_of_lt_of_le (Nat.mul_pos ha hq) hs
  have zero : Balanced.start n r a 0 = 0 := by
    rw [Balanced.start_at p (Nat.zero_le _),if_pos ha]
  obtain ⟨w,hw,hl,rk,act⟩ := route _ _ rp hr zero (Balanced.start_strict p)
    (Balanced.goal_strict p) (extend_per _ _ rp) (extend_per _ _ rp) (Balanced.reach p)
  refine ⟨w,hw,rk,Balanced.profile p act,hl.trans ?_⟩
  have cost := Balanced.cost p
  have := Nat.mod_lt r hq
  rw [show q-(q-r%q) = r%q by omega] at cost
  exact cost

/-- Feasibility at an exact budget, with the entire orbit signature prescribed. -/
theorem sharp (hr : r < n) (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) :
    (∃ w, Full n w ∧ Rank n (run n w) r ∧ Profile n (run n w) a q ∧ w.length = m)
       ↔ optimum n r a q ≤ m := by
  constructor
  · rintro ⟨w,hw,rk,prof,rfl⟩
    exact individual_lower hr ha hq hs hw rk (by rw [prof q hq,if_pos (Nat.dvd_refl q)])
  · intro hm
    obtain ⟨w,hw,rk,hp,hl⟩ := individual_upper hr ha hq hs
    obtain ⟨v,hv,len,h⟩ := pad (Nat.zero_lt_of_lt hr) hw (by omega : w.length ≤ m)
    exact ⟨v,hv,by rw [h]; exact rk,by rw [h]; exact hp,len⟩

end Census
