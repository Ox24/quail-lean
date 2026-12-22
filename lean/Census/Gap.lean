import Census.Sharp

/-! The feasible cut and the optimum coincide on the tight ambient cycle.
Away from it their difference factors into two independent slacks. -/
namespace Census

private theorem squares {q r c u : Nat} (hq : 0 < q) (hu : u < q)
    (s : r = q*c+u+1) :
    (q-r%q)*(r/q)*(r/q)+(r%q)*(r/q+1)*(r/q+1) =
      r*c + (u+1)*(c+1) := by
  by_cases e : u+1 = q
  · have eq : r = q*(c+1) := by rw [Nat.mul_succ]; omega
    rw [eq,Nat.mul_div_cancel_left _ hq,Nat.mul_mod_right,e]
    simp only [Nat.sub_zero,Nat.zero_mul,Nat.add_zero, Nat.mul_succ]
  · have eq : r = (u+1)+q*c := by omega
    have div : r/q = c := by
      rw [eq,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    have md := Nat.div_add_mod r q
    rw [div] at md
    have dc : (q-(u+1))*c + (u+1)*c = q*c := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have er : r = (q-(u+1))*c + (u+1)*(c+1) := by rw [Nat.mul_succ]; omega
    rw [div,show r%q = u+1 by omega,er,Nat.add_mul _ _ c,
        Nat.mul_succ ((u+1)*(c+1)),Nat.add_assoc]

theorem cut_gap {n r a q c u : Nat} (hn : r < n) (p : Params r a q c u) :
    (word n r c (threshold c u a)).length =
      optimum n r a q + (c+1-a)*(n-r-1) := by
  obtain ⟨hc,_,hle,hfull,_⟩ := p.bounds
  have sq := squares (Nat.zero_lt_of_lt p.short) p.short p.scale
  have l := (word_spec (Nat.zero_lt_of_lt hc) hn hc hle hfull).2.1
  have cap := p.cap
  have step : n*c = r*c + (n-r)*c := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  have split : (c+1-a)*(n-r-1) + (c+1-a) + a*(n-r) = (n-r)*c + (n-r) := by
    rw [← Nat.mul_succ, show (n-r-1).succ = n-r by omega,
        ← Nat.add_mul,Nat.sub_add_cancel cap,Nat.succ_mul,Nat.mul_comm c]
  unfold optimum threshold
  unfold threshold at l
  rw [Nat.succ_mul u (c+1)] at sq
  omega

end Census
