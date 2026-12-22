import Census.MapCost
import Census.Route

/-! Extract periodic fibre boundaries from the lift of any nonempty word.
The first generator guarantees at least one adjacent equality. -/
namespace Census.MapCost

variable {n r : Nat} {B F : Nat → Nat} {w : List Nat}

theorem least {P : Nat → Prop} (existsP : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨x,hx⟩ := existsP
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases earlier : ∃ y, y < x ∧ P y
    · obtain ⟨y,hy,py⟩ := earlier
      exact ih y hy py
    exact ⟨x,hx,fun y py => Nat.le_of_not_gt (fun e => earlier ⟨y,e,py⟩)⟩

private theorem growth (bs : ∀ i, B i < B (i+1)) {i j : Nat} (h : i ≤ j) :
    B i + j ≤ B j + i := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => have h : B k < B k.succ := bs k; omega

theorem block_index {x : Nat} (lo : B 0 ≤ x) (hi : x < B r) :
    ∃ i, i < r ∧ B i ≤ x ∧ x < B (i+1) := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases lt : x < B k
    · obtain ⟨i,hi,hl,hu⟩ := ih lt
      exact ⟨i,by omega,hl,hu⟩
    exact ⟨k,by omega,by omega,hi⟩

structure Blocks (n r : Nat) (B F : Nat → Nat) : Prop where
  pos : 0 < r
  spare : r < n
  origin : B 0 ≤ n
  inc : ∀ i, B i < B (i+1)
  periodic : ∀ i, B (i+r) = B i+n
  rises : ∀ i, F (B i) < F (B (i+1))
  constant : ∀ i x, B i ≤ x → x < B (i+1) → F x = F (B i)

theorem boundaries (hn : 0 < n) (mono : ∀ {i j}, i ≤ j → F i ≤ F j)
    (periodic : ∀ i, F (i+n) = F i+n)
    (flat : ∃ x, x < n ∧ F x = F (x+1)) :
    ∃ r B, Blocks n r B F := by
  have later (x : Nat) : ∃ y, F x < F y ∧ ∀ z, F x < F z → y ≤ z :=
    least (P := fun y => F x < F y) ⟨x+n,by change F x < F (x+n); rw [periodic]; omega⟩
  let next := fun x => Classical.choose (later x)
  have change (x : Nat) : F x < F (next x) := (Classical.choose_spec (later x)).1
  have first (x y : Nat) : F x < F y → next x ≤ y :=
    (Classical.choose_spec (later x)).2 y
  have grow (x : Nat) : x < next x :=
    Nat.lt_of_not_ge (fun e => (Nat.not_le_of_lt (change x)) (mono e))
  have before (x y : Nat) (h : y < next x) : F y ≤ F x :=
    Nat.le_of_not_gt fun e => (Nat.not_le_of_lt h) (first x y e)
  have shift (x : Nat) : next (x+n) = next x+n := by
    have le := first (x+n) (next x+n) (by rw [periodic,periodic]; have := change x; omega)
    have gt := grow (x+n)
    have lt := change (x+n)
    have ey : F (next (x+n)-n) + n = F (next (x+n)) := by
      rw [← periodic,Nat.sub_add_cancel (by omega)]
    rw [periodic] at lt
    have := first x (next (x+n)-n) (by omega)
    omega
  let b := fun i : Nat => Nat.rec (motive:=fun _ => Nat) (next 0) (fun _ z => next z) i
  have bs (i : Nat) : b i < b (i+1) := grow (b i)
  have b0 : b 0 ≤ n := first 0 n (by have := periodic 0; rw [Nat.zero_add] at this; omega)
  have endlt : ∃ i, b 0 + n ≤ b i := ⟨n,by have := growth bs (Nat.zero_le n); omega⟩
  obtain ⟨r,reach,early⟩ := least endlt
  have hr : 0 < r := by
    by_cases eq : r = 0
    · subst r; omega
    omega
  have endeq : b r = b 0+n := by
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    subst r
    have lt : b j < b 0+n := Nat.lt_of_not_ge fun e => Nat.not_succ_le_self j (early j e)
    have bn : next n = b 0+n := by simpa [b] using shift 0
    have prev := before n (b j) (by omega)
    have up := first (b j) (next n) (Nat.lt_of_le_of_lt prev (change n))
    change b 0 + n ≤ next (b j) at reach
    change next (b j) = _
    omega
  have bp (i : Nat) : b (i+r) = b i+n := by
    induction i with
    | zero => simpa using endeq
    | succ i ih =>
      rw [Nat.succ_add]
      change next (b (i+r)) = next (b i)+n
      rw [ih,shift]
  have spare : r < n := by
    have nt := growth bs (Nat.zero_le r)
    by_cases rn : r = n
    · subst r
      obtain ⟨x,hx,flatx⟩ := flat
      have inside : ∃ y, b 0 ≤ y ∧ y < b 0+n ∧ F y = F (y+1) := by
        by_cases e : b 0 ≤ x
        · exact ⟨x,e,by omega,flatx⟩
        refine ⟨x+n,by omega,by omega,?_⟩
        rw [show x+n+1 = x+1+n by omega,periodic,periodic,flatx]
      obtain ⟨y,lo,hi,fy⟩ := inside
      obtain ⟨i,hi',low,high⟩ := block_index lo (show y < b n by omega)
      have := growth bs (Nat.zero_le i)
      have := growth bs (show i+1 ≤ n by omega)
      have left : b i = y := by omega
      have right : b (i+1) = y+1 := by omega
      have inc : F (b i) < F (b (i+1)) := change (b i)
      rw [left,right,fy] at inc
      omega
    omega
  refine ⟨r,b,hr,spare,b0,bs,bp,fun i => change (b i),?_⟩
  intro i x lo hi
  exact Nat.le_antisymm (before (b i) x hi) (mono lo)

theorem word_blocks (hn : 1 < n) (ne : w ≠ []) (valid : ∀ i ∈ w, i < n) :
    ∃ r B, Blocks n r B (lift n w) := by
  apply boundaries (by omega) (fun h => lift_mono n w h) (lift_period n w)
  cases w with
  | nil => contradiction
  | cons i w =>
    have hi := valid i (by simp)
    have diff : (i+1)%n ≠ i := by
      by_cases h : i+1 < n
      · rw [Nat.mod_eq_of_lt h]; omega
      rw [show i+1 = n by omega,Nat.mod_self]; omega
    refine ⟨i,hi,?_⟩
    simp [lift_cons, Nat.mod_eq_of_lt hi, diff]

end Census.MapCost
