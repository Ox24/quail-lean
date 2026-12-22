import Census.Spectrum

/-! A rank-r restriction with a threshold at h. The small section 0,...,c
returns after q steps by the rule x ↦ x for x<a and x ↦ x-1 otherwise. -/
namespace Census

structure Params (r a q c u : Nat) : Prop where
  pos : 0 < a
  short : u < q
  scale : r = q*c + u + 1
  cap : a ≤ c + 1
  edge : a = c + 1 → q = u + 1

variable {n r a q c u x : Nat} {f : Nat → Nat}

theorem params_exist (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) :
    ∃ c u, Params r a q c u := by
  let c := (r-1)/q
  let u := (r-1)%q
  have div : q*c + u = r-1 := Nat.div_add_mod _ _
  have lt : u < q := Nat.mod_lt _ hq
  have rp := Nat.lt_of_lt_of_le (Nat.mul_pos ha hq) hs
  rw [Nat.mul_comm a q] at hs
  have cap : a ≤ c+1 := by
    by_cases h : a ≤ c+1
    · omega
    · have h' := Nat.mul_le_mul_left q (show c+2 ≤ a by omega)
      rw [Nat.mul_succ,Nat.mul_succ] at h'
      omega
  refine ⟨c,u,ha,lt,by omega,cap,?_⟩
  intro e
  rw [e,Nat.mul_succ] at hs
  omega

def threshold (c u a : Nat) := u*(c+1) + a

theorem Params.bounds (p : Params r a q c u) :
    c < r ∧ 0 < threshold c u a ∧ threshold c u a ≤ r ∧
    (0 < c ∨ threshold c u a = r) ∧ (c > 0 ∨ a = 1) := by
  obtain ⟨ha,lt,s,cap,edge⟩ := p
  have b := Nat.mul_le_mul_right c lt
  rw [Nat.succ_mul] at b
  unfold threshold
  rw [Nat.mul_succ]
  by_cases e : c = 0
  · have eq := edge (by omega)
    simp only [e,Nat.mul_zero] at s ⊢
    omega
  · omega

def liftAt (a c u x i : Nat) :=
  x + i*c + min i (u + (if x < a then 1 else 0))

private theorem before (p : Params r a q c u) (hx : x ≤ c) {i : Nat} (hi : i < q) :
    liftAt a c u x i < r := by
  obtain ⟨_,lt,s,cap,edge⟩ := p
  have b := Nat.mul_le_mul_right c hi
  rw [Nat.succ_mul] at b
  unfold liftAt
  by_cases e : a = c+1
  · have := edge e
    split <;> omega
  · split <;> omega

private theorem next (p : Params r a q c u) (hx : x ≤ c) (i : Nat) :
    liftAt a c u x (i+1) = liftAt a c u x i + c +
      (if liftAt a c u x i < threshold c u a then 1 else 0) := by
  have ha := p.pos
  have cap := p.cap
  unfold liftAt threshold
  rw [Nat.mul_succ, Nat.succ_mul]
  by_cases e : i < u
  · have b := Nat.mul_le_mul_right c e
    rw [Nat.succ_mul] at b
    split <;> split <;> omega
  · by_cases eq : i = u
    · subst i; split <;> split <;> omega
    · have b := Nat.mul_le_mul_right c (show u+1 ≤ i by omega)
      rw [Nat.succ_mul] at b
      split <;> split <;> omega

def Acts (f : Nat → Nat) (r a c u : Nat) : Prop :=
  ∀ x, x < r → f x = cut r c (threshold c u a) x

theorem trace_cut (p : Params r a q c u) (hf : Acts f r a c u)
    (hx : x ≤ c) {i : Nat} (hi : i ≤ q) :
    it f i x = liftAt a c u x i % r := by
  induction i with
  | zero =>
    have : x < r := Nat.lt_of_le_of_lt hx p.bounds.1
    simp [it, liftAt, Nat.mod_eq_of_lt this]
  | succ i ih =>
    have h := before p hx (i := i) hi
    rw [it, ih (by omega), Nat.mod_eq_of_lt h, hf _ h, next p hx]
    rfl

theorem cut_return (p : Params r a q c u) (hf : Acts f r a c u) (hx : x ≤ c) :
    it f q x = if x < a then x else x-1 := by
  have hxr := Nat.lt_of_le_of_lt hx p.bounds.1
  have ha := p.pos
  have hu := p.short
  have s := p.scale
  rw [trace_cut p hf hx (Nat.le_refl q)]
  by_cases he : x < a
  · have e : liftAt a c u x q = x + r := by unfold liftAt; split <;> omega
    rw [if_pos he, e, Nat.add_mod_right, Nat.mod_eq_of_lt hxr]
  · have e : liftAt a c u x q = x-1 + r := by unfold liftAt; split <;> omega
    rw [if_neg he, e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem above_seed (p : Params r a q c u) (hf : Acts f r a c u) (hx : x < a)
    {i : Nat} (hi : 0 < i) (hl : i < q) : c < it f i x := by
  have le : x ≤ c := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hx p.cap)
  rw [trace_cut p hf le (by omega), Nat.mod_eq_of_lt (before p le hl)]
  have b := Nat.le_mul_of_pos_left c hi
  unfold liftAt
  rw [if_pos hx]
  omega

theorem seed_first (p : Params r a q c u) (hf : Acts f r a c u) (hx : x < a) :
    First f q x := by
  have le : x ≤ c := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hx p.cap)
  exact ⟨by rw [cut_return p hf le, if_pos hx], fun _ hi hl =>
    Nat.ne_of_gt (Nat.lt_of_le_of_lt le (above_seed p hf hx hi hl))⟩

theorem reaches_seed (p : Params r a q c u) (hf : Acts f r a c u) (hx : x < r) :
    ∃ j, it f j x < a := by
  have small : ∀ y, y ≤ c → ∃ j, it f j y < a := by
    intro y
    induction y with
    | zero => exact fun _ => ⟨0,p.pos⟩
    | succ y ih =>
      intro hy
      by_cases good : y+1 < a
      · exact ⟨0,good⟩
      obtain ⟨j,hj⟩ := ih (by omega)
      exact ⟨q+j,by rw [it_add, cut_return p hf hy, if_neg good]; exact hj⟩
  suffices ∀ b, r ≤ x+b → ∃ j, it f j x < a from this r (by omega)
  intro b
  induction b generalizing x with
  | zero => omega
  | succ b ih =>
    intro fuel
    by_cases h : x ≤ c
    · exact small x h
    have hc := p.bounds.1
    have len := p.bounds.2.2.2.1
    have progress : f x ≤ c ∨ (x < f x ∧ f x < r) := by
      rw [hf x hx]
      unfold cut
      split
      · by_cases bnd : x+c+1 < r
        · rw [Nat.mod_eq_of_lt bnd]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases bnd : x+c+0 < r
        · rw [Nat.mod_eq_of_lt bnd]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h' : ∃ j, it f j (f x) < a := by
      rcases progress with lo | ⟨lt,lt'⟩
      · exact small _ lo
      · exact ih lt' (by omega)
    obtain ⟨j,hj⟩ := h'
    exact ⟨j+1,by rw [it_step]; exact hj⟩

end Census
