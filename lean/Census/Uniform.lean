import Census.Basic

/-! Every return time of one periodic state is a return time of every other.
We work on the natural numbers so that crossing zero preserves order. -/
namespace Census

private structure CircleLift (n : Nat) (f F : Nat → Nat) : Prop where
  mono : ∀ {x y}, x ≤ y → F x ≤ F y
  shift : ∀ x, F (x+n) = F x + n
  proj : ∀ x, F x % n = f (x % n)

private theorem CircleLift.comp {n : Nat} {f F g G : Nat → Nat}
    (hg : CircleLift n g G) (hf : CircleLift n f F) :
    CircleLift n (fun x => g (f x)) (fun x => G (F x)) where
  mono h := hg.mono (hf.mono h)
  shift x := by rw [hf.shift, hg.shift]
  proj x := by rw [hg.proj, hf.proj]

private def upStep (n i x : Nat) := if x % n = i then x+1 else x

private theorem step_lift (n i : Nat) : CircleLift n (step n i) (upStep n i) where
  mono := by
    intro x y h
    by_cases he : x = y
    · exact he ▸ Nat.le_refl _
    unfold upStep
    split <;> split <;> omega
  shift x := by
    simp only [upStep, Nat.add_mod_right]
    split <;> omega
  proj x := by
    unfold upStep step
    split
    · exact (Nat.mod_add_mod x n 1).symm
    · rfl

private theorem word_lift (n : Nat) (w : List Nat) : ∃ F, CircleLift n (run n w) F := by
  induction w with
  | nil => exact ⟨id, fun h => h, fun _ => rfl, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨_, hF.comp (step_lift n i)⟩

private theorem CircleLift.iter {n : Nat} {f F : Nat → Nat} (h : CircleLift n f F)
    (k : Nat) : CircleLift n (it f k) (it F k) := by
  induction k with
  | zero => exact ⟨fun h => h, fun _ => rfl, fun _ => rfl⟩
  | succ k ih => exact h.comp ih

private theorem CircleLift.shift_mul {n : Nat} {f F : Nat → Nat} (h : CircleLift n f F)
    (x a : Nat) : F (x + n*a) = F x + n*a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.shift, ih, Nat.add_assoc]

private theorem CircleLift.turns {n x : Nat} {f F : Nat → Nat} (h : CircleLift n f F)
    (hx : x < n) (hf : f x = x) : ∃ a, F x = x + n*a := by
  have hp := h.proj x
  rw [Nat.mod_eq_of_lt hx, hf] at hp
  refine ⟨F x / n, ?_⟩
  have hd := Nat.mod_add_div (F x) n
  rw [hp] at hd
  exact hd.symm

-- A full turn of separation is impossible for two fixed residues.
private theorem CircleLift.turns_le {n x y a b : Nat} {f F : Nat → Nat}
    (h : CircleLift n f F) (hx : x < n) (hy : y < n)
    (ha : F x = x + n*a) (hb : F y = y + n*b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  have hm := Nat.mul_le_mul_left n (show b+1 ≤ a by omega)
  rw [Nat.mul_succ] at hm
  rcases Nat.lt_or_ge y x with hxy | hxy
  · have hh := h.mono (show x ≤ y+n by omega)
    rw [h.shift] at hh
    omega
  · have hh := h.mono hxy
    omega

private theorem CircleLift.turns_iter {n x a : Nat} {f F : Nat → Nat}
    (h : CircleLift n f F) (ha : F x = x + n*a) (k : Nat) :
    it F k x = x + n*(a*k) := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    rw [it, ih, h.shift_mul, ha, Nat.mul_succ, Nat.mul_add]
    omega

-- A strict deviation from a translation persists under further iterations.
private theorem CircleLift.drift {n : Nat} {f F : Nat → Nat}
    (h : CircleLift n f F) (y a k : Nat) :
    (F y < y + n*a → it F (k+1) y < y + n*(a*(k+1))) ∧
    (F y > y + n*a → it F (k+1) y > y + n*(a*(k+1))) := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    rw [it, Nat.mul_succ a (k+1), Nat.mul_add]
    constructor
    · intro hl
      have hh := h.mono (Nat.le_of_lt (ih.1 hl))
      rw [h.shift_mul] at hh
      omega
    · intro hg
      have hh := h.mono (Nat.le_of_lt (ih.2 hg))
      rw [h.shift_mul] at hh
      omega

private theorem iter_blocks (f : Nat → Nat) (p q x : Nat) :
    it (it f p) q x = it f (p*q) x := by
  induction q with
  | zero => simp [it]
  | succ q ih => rw [it, ih, Nat.mul_succ, it_add]

theorem uniform {n x y p : Nat} (w : List Nat) (hx : x < n) (hy : y < n)
    (hp : it (run n w) p x = x) (hper : Periodic (run n w) y) :
    it (run n w) p y = y := by
  obtain ⟨F, hF⟩ := word_lift n w
  have h := hF.iter p
  obtain ⟨a, ha⟩ := h.turns hx hp
  obtain ⟨q, hq, hret⟩ := hper
  have hfix : it (it (run n w) p) q y = y := by
    rw [iter_blocks, Nat.mul_comm]
    exact it_repeats hret p
  have hqLift := h.iter q
  obtain ⟨b, hb⟩ := hqLift.turns hy hfix
  have hax := h.turns_iter ha q
  have heq : b = a*q := Nat.le_antisymm (hqLift.turns_le hy hx hb hax)
    (hqLift.turns_le hx hy hax hb)
  rw [heq] at hb
  have htrans : it F p y = y + n*a := by
    cases q with
    | zero => omega
    | succ k =>
      have hd := h.drift y a k
      omega
  have hproj := h.proj y
  rw [htrans, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy] at hproj
  exact hproj.symm

end Census
