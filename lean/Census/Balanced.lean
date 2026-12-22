import Census.Representatives
import Census.Realization

/-! A sharper construction. There are b short sectors followed by q-b long
ones. All the excess width n-r lies in the first sector. -/
namespace Census.Balanced

structure Plan (n r a q c b : Nat) : Prop where
  many : r < n
  pos : 0 < a
  fits : a ≤ c
  lo : 0 < b
  hi : b ≤ q
  sum : q*c + (q-b) = r

variable {n r a q c b i x j : Nat} {f : Nat → Nat}

theorem plan (hn : r < n) (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) :
    Plan n r a q (r/q) (q - r%q) := by
  have lt := Nat.mod_lt r hq
  exact ⟨hn,ha,(Nat.le_div_iff_mul_le hq).mpr hs,by omega,by omega,
    by have := Nat.div_add_mod r q; omega⟩

theorem Plan.sizes (p : Plan n r a q c b) :
    0 < a ∧ a ≤ c ∧ c ≤ b*c ∧ b*c ≤ r ∧ r < n ∧ 0 < q := by
  obtain ⟨hn,ha,fit,lo,hi,s⟩ := p
  have := Nat.mul_le_mul_right c hi
  exact ⟨ha,fit,Nat.le_mul_of_pos_left _ lo,by omega,hn,by omega⟩

/-- Left endpoint and lifted target of each fiber. -/
def start (n r a : Nat) := extend n r (fun i => if i < a then i else i + (n-r))
def goal (n r c b : Nat) :=
  extend n r (fun i => i + (n-r) + c + (if i < b*c then 0 else 1))

theorem start_at (p : Plan n r a q c b) (hi : i ≤ r) :
    start n r a i = if i < a then i else i + (n-r) := by
  have sz := p.sizes
  unfold start
  by_cases e : i = r
  · subst i
    have eq := extend_per n (fun i => if i < a then i else i + (n-r)) (by omega : 0 < r) 0
    rw [Nat.zero_add] at eq
    rw [eq,extend_small _ _ (by omega : 0 < r)]
    split <;> split <;> omega
  · exact extend_small _ _ (by omega)

theorem goal_at (hi : i < r) :
    goal n r c b i = i + (n-r) + c + (if i < b*c then 0 else 1) :=
  extend_small _ _ hi

theorem start_strict (p : Plan n r a q c b) : ∀ i, start n r a i < start n r a (i+1) := by
  have sz := p.sizes
  apply step_period (g := start n r a) (n := n) (by omega : 0 < r) (extend_per _ _ (by omega))
  intro i hi
  rw [start_at p (by omega : i ≤ r),start_at p hi]
  split <;> split <;> omega

theorem goal_strict (p : Plan n r a q c b) : ∀ i, goal n r c b i < goal n r c b (i+1) := by
  have sz := p.sizes
  apply step_period (g := goal n r c b) (n := n) (by omega : 0 < r) (extend_per _ _ (by omega))
  intro i hi
  by_cases e : i+1 = r
  · have eq : goal n r c b (0+r) = goal n r c b 0 + n := extend_per _ _ (by omega : 0 < r) 0
    rw [Nat.zero_add] at eq
    rw [goal_at hi,e,eq,goal_at (by omega : 0 < r)]
    split <;> split <;> omega
  · rw [goal_at hi,goal_at (by omega : i+1 < r)]
    split <;> split <;> omega

theorem reach (p : Plan n r a q c b) : ∀ i, start n r a (i+1) ≤ goal n r c b i := by
  have sz := p.sizes
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < r
    · rw [start_at p h,goal_at h]; split <;> split <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have rec := ih k (by omega)
    rw [Nat.add_comm r k,Nat.add_right_comm k r 1]
    unfold start goal at *
    rw [extend_per _ _ (by omega : 0 < r),extend_per _ _ (by omega : 0 < r)]
    omega

def Routes (f : Nat → Nat) (n r a c b : Nat) : Prop :=
  ∀ i, i < r → ∀ x, start n r a i ≤ x → x < start n r a (i+1) →
    f x = goal n r c b i % n

/-- Convert a state to its fiber index, collapsing the surplus positions. -/
def index (n r a x : Nat) :=
  if x < a then x else max (a-1) (x - (n-r))

theorem index_bounds (p : Plan n r a q c b) (hx : x < n) :
    index n r a x < r ∧ start n r a (index n r a x) ≤ x ∧
    x < start n r a (index n r a x+1) := by
  have sz := p.sizes
  have hi : index n r a x < r := by unfold index; split <;> omega
  refine ⟨hi,?_⟩
  rw [start_at p hi,start_at p (Nat.le_of_lt hi)]
  unfold index
  split <;> split <;> try split
  all_goals omega

theorem action (p : Plan n r a q c b) (hf : Routes f n r a c b) (hx : x < n) :
    f x = (index n r a x + (n-r) + c + (if index n r a x < b*c then 0 else 1)) % n := by
  obtain ⟨hi,h₁,h₂⟩ := index_bounds p hx
  rw [hf _ hi _ h₁ h₂,goal_at hi]

def arc (c b j : Nat) := j*c + (j-b)

private theorem at_arc (p : Plan n r a q c b) (hj : j < q) {t : Nat} (ht : t < c) :
    arc c b j + t < r ∧ (arc c b j + t < b*c ↔ j < b) := by
  have sum := p.sum
  have le := Nat.mul_le_mul_right c hj
  rw [Nat.succ_mul] at le
  unfold arc
  by_cases h : j < b
  · have := Nat.mul_le_mul_right c h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right c (Nat.le_of_not_gt h)
    omega

private theorem next_arc (c b j : Nat) :
    arc c b (j+1) = arc c b j + c + (if j < b then 0 else 1) := by
  unfold arc
  rw [Nat.succ_mul]
  split <;> omega

private theorem small_index (p : Plan n r a q c b) (hx : x ≤ c) :
    index n r a x < c := by
  have sz := p.sizes
  unfold index; split <;> omega

theorem tour (p : Plan n r a q c b) (hf : Routes f n r a c b)
    (hx : x ≤ c) (hj : j < q) :
    it f (j+1) x = (arc c b (j+1) + index n r a x + (n-r)) % n := by
  have sz := p.sizes
  have ht := small_index p hx
  induction j with
  | zero =>
    rw [it_step,show it f 0 (f x) = f x from rfl,action p hf (by omega : x < n),
        next_arc,if_pos p.lo,if_pos (by omega : index n r a x < b*c)]
    simp only [arc,Nat.zero_mul,Nat.zero_sub]
    congr 1; omega
  | succ j ih =>
    have prev := ih (by omega)
    obtain ⟨lt,iff⟩ := at_arc p hj ht
    let z := arc c b (j+1) + index n r a x
    have hz : z + (n-r) < n := by unfold z; omega
    have ge : c ≤ z := by
      unfold z arc
      rw [Nat.succ_mul]
      omega
    have idx : index n r a (z+(n-r)) = z := by
      unfold index; split <;> omega
    rw [it,prev,Nat.mod_eq_of_lt hz,action p hf hz,idx,next_arc c b (j+1)]
    unfold z
    simp only [iff]
    congr 1; omega

theorem returns (p : Plan n r a q c b) (hf : Routes f n r a c b)
    (hx : x ≤ c) : it f q x = index n r a x := by
  have sz := p.sizes
  have h := tour p hf hx (j := q-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q),show arc c b q = r from p.sum] at h
  have lt := small_index p hx
  rw [h,show r + index n r a x + (n-r) = index n r a x + n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem firsts (p : Plan n r a q c b) (hf : Routes f n r a c b) :
    Section n a q f := by
  have sz := p.sizes
  have away : ∀ {x j}, x < a → 0 < j → j < q → a ≤ it f j x := by
    intro x j hx hj lt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have h := (at_arc p (j := k+1) lt (small_index p (by omega : x ≤ c))).1
    rw [tour p hf (by omega : x ≤ c) (by omega),Nat.mod_eq_of_lt (by omega)]
    unfold arc
    rw [Nat.succ_mul]
    omega
  refine ⟨by omega,by omega,?_,away⟩
  intro x hx
  refine ⟨?_,fun j hj lt => Nat.ne_of_gt (Nat.lt_of_lt_of_le hx (away hx hj lt))⟩
  rw [returns p hf (by omega : x ≤ c)]
  exact if_pos hx

theorem enters (p : Plan n r a q c b) (hf : Routes f n r a c b)
    (hx : x < n) : ∃ i, it f i x < a := by
  have sz := p.sizes
  have initial : ∀ z, z ≤ c → ∃ i, it f i z < a := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro h
      by_cases good : z < a
      · exact ⟨0,good⟩
      have decr : index n r a z < z := by unfold index; split <;> omega
      obtain ⟨i,hi⟩ := ih _ decr (by omega)
      exact ⟨q+i,by rw [it_add,returns p hf h]; exact hi⟩
  suffices ∀ d, n ≤ x + d → ∃ i, it f i x < a from this n (by omega)
  intro d
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    intro fuel
    by_cases small : x ≤ c
    · exact initial x small
    have progress : f x ≤ c ∨ (x < f x ∧ f x < n) := by
      obtain ⟨hi,_,h₁⟩ := index_bounds p hx
      rw [start_at p hi] at h₁
      let z := index n r a x + (n-r) + c + (if index n r a x < b*c then 0 else 1)
      have lo : x < z := by unfold z; split at h₁ <;> split <;> omega
      have up : z ≤ n+c := by unfold z; split <;> omega
      rw [action p hf hx]
      change z % n ≤ c ∨ (x < z % n ∧ z % n < n)
      by_cases lt : z < n
      · exact Or.inr (by rw [Nat.mod_eq_of_lt lt]; exact ⟨lo,lt⟩)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    have next : ∃ i, it f i (f x) < a := by
      rcases progress with lo | ⟨lt,lt'⟩
      · exact initial _ lo
      · exact ih lt' (by omega)
    obtain ⟨i,h⟩ := next
    exact ⟨i+1,by rw [it_step]; exact h⟩

theorem profile {w : List Nat} (p : Plan n r a q c b) (hf : Routes (run n w) n r a c b) :
    Profile n (run n w) a q := by
  have sz := p.sizes
  have sec := firsts p hf
  have count := section_count sec (fun _ => run_lt w) (fun _ hy _ => enters p hf hy)
  exact profile_of_count (by omega : 0 < n) sec.pos (sec.first p.pos) count

end Census.Balanced
