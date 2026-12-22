import Census.Orbits

/-! Extract the starts fixed by a power and bound how far each advances
in the ordered list of their lifts. -/
namespace Census

variable {n r s a q : Nat} {X Z B : Nat → Nat}

private theorem anchor_gap (lt : ∀ i, X i < X (i+1)) {i j : Nat} (le : i ≤ j) :
    X i + j ≤ X j + i := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    change X i + (j+1) ≤ X (j+1) + i
    have := lt j
    omega

private theorem anchor_lt (lt : ∀ i, X i < X (i+1)) {i j : Nat} :
    X i < X j ↔ i < j := by
  constructor
  · intro h
    by_cases e : j ≤ i
    · have := anchor_gap lt e
      omega
    · omega
  · intro h
    have := anchor_gap lt (Nat.le_of_lt h)
    omega

private theorem anchor_period (p : ∀ i, X (i+s) = X i+n) (i k : Nat) :
    X (i+s*k) = X i+n*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, p, ih, Nat.mul_succ, Nat.add_assoc]

-- Pick the unique index of each listed start, then repeat those indices
-- with a shift by r every s entries.
private theorem anchor_indices (L : List Nat) (len : L.length = s) (hp : 0 < s)
    (sorted : L.Pairwise (· < ·)) (xlt : ∀ i, X i < X (i+1))
    (sub : ∀ x, x ∈ L → ∃ j, j < r ∧ X j = x) :
    ∃ U : Nat → Nat, (∀ i, U i < U (i+1)) ∧ (∀ i, U (i+s) = U i+r) ∧
      (∀ i, i < s → U i < r ∧ X (U i) ∈ L) ∧
      (∀ x, x ∈ L → ∃ i, i < s ∧ X (U i) = x) := by
  subst s
  have pick : ∀ i, ∃ j, ∀ hi : i < L.length, j < r ∧ X j = L[i] := by
    intro i
    by_cases hi : i < L.length
    · obtain ⟨j,hj,h⟩ := sub _ (List.getElem_mem hi)
      exact ⟨j, fun _ => ⟨hj,h⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  obtain ⟨V,hV⟩ := Classical.skolem.mp pick
  let U := fun i => V (i % L.length) + r * (i / L.length)
  have per : ∀ i, U (i+L.length) = U i+r := by
    intro i
    dsimp [U]
    rw [Nat.add_mod_right, Nat.add_div_right i hp, Nat.mul_succ, Nat.add_assoc]
  have get : ∀ i, ∀ hi : i < L.length, U i < r ∧ X (U i) = L[i] := by
    intro i hi
    simpa [U, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi] using hV i hi
  refine ⟨U, ?_, per, ?_, ?_⟩
  · intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < L.length
      · by_cases hj : i+1 < L.length
        · apply (anchor_lt xlt).mp
          rw [(get i hi).2, (get (i+1) hj).2]
          exact List.pairwise_iff_getElem.mp sorted _ _ hi hj (Nat.lt_succ_self _)
        · rw [show i+1 = 0+L.length by omega, per]
          have := (get i hi).1
          omega
      · let j := i-L.length
        have he : i = j+L.length := by dsimp [j]; omega
        have h := ih j (by omega)
        rw [he, per, show j+L.length+1 = j+1+L.length by omega, per]
        exact Nat.add_lt_add_right h _
  · intro i hi
    exact ⟨(get i hi).1, by rw [(get i hi).2]; exact List.getElem_mem hi⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,(get i hi).2.trans he⟩

-- A strictly increasing map of indices that commutes with translation
-- by s must have constant displacement.
private theorem anchor_shift (hp : 0 < s)
    (zlt : ∀ i, Z i < Z (i+1)) (blt : ∀ i, B i < B (i+1))
    (zp : ∀ i, Z (i+s) = Z i+n) (bp : ∀ i, B (i+s) = B i+n)
    (image : ∀ i, ∃ j, Z j = B i) : ∃ b, ∀ i, Z (i+b) = B i := by
  obtain ⟨G,hG⟩ := Classical.skolem.mp image
  have glt : ∀ i, G i < G (i+1) := by
    intro i
    apply (anchor_lt zlt).mp
    rw [hG, hG]
    exact blt i
  have gp : ∀ i, G (i+s) = G i+s := by
    intro i
    have eq : Z (G (i+s)) = Z (G i+s) := by rw [hG, bp, zp, hG]
    have h₁ := anchor_lt zlt (i := G (i+s)) (j := G i+s)
    have h₂ := anchor_lt zlt (i := G i+s) (j := G (i+s))
    omega
  refine ⟨G 0, fun i => ?_⟩
  have h₁ := anchor_gap glt (Nat.zero_le i)
  have h₂ := anchor_gap glt (Nat.le_mul_of_pos_left i hp)
  have he := anchor_period gp 0 i
  rw [Nat.zero_add] at he
  rw [show i+G 0 = G i by omega, hG]

-- A positive shift b repeated q times must reach at least the next
-- copy of the first start, which is a*q places away.
private theorem anchor_return {b : Nat} {f : Nat → Nat} (hq : 0 < q) (hb : 0 < b)
    (zlt : ∀ i, Z i < Z (i+1)) (small : ∀ i, i < a*q → Z i < n)
    (stepB : ∀ i, Z (i+b) % n = f (Z i % n))
    (ret : it f q (Z 0 % n) = Z 0 % n) : a ≤ b := by
  have hit : ∀ k, Z (b*k) % n = it f k (Z 0 % n) := by
    intro k
    induction k with
    | zero => simp [it]
    | succ k ih => rw [Nat.mul_succ, stepB, ih, it]
  apply Nat.le_of_not_gt
  intro h
  have lt := Nat.mul_lt_mul_of_pos_right h hq
  have pos := Nat.mul_pos hb hq
  have eq := hit q
  rw [ret, Nat.mod_eq_of_lt (small _ lt), Nat.mod_eq_of_lt (small 0 (by omega))] at eq
  have := (anchor_lt zlt).mpr pos
  omega

theorem anchors {n r a q : Nat} {f : Nat → Nat} (X Y : Nat → Nat)
    (ha : 0 < a) (hq : 0 < q) (hs : a*q ≤ r) (hr : r < n)
    (xlt : ∀ i, X i < X (i+1)) (ylt : ∀ i, Y i < Y (i+1))
    (xper : ∀ i, X (i+r) = X i+n) (yper : ∀ i, Y (i+r) = Y i+n)
    (xsmall : ∀ i, i < r → X i < n) (pos : ∀ i, X i < Y i)
    (proj : ∀ i, Y i % n = f (X i % n)) (hc : Closed n f)
    (cnt : sig n f q = a*q) (sub : ∀ x, x ∈ fixed n f q → ∃ i, i < r ∧ X i = x) :
    ∃ U : Nat → Nat, (∀ i, U i < U (i+1)) ∧ (∀ i, U (i+a*q) = U i+r) ∧
      (∀ i, X (U (i+a)) ≤ Y (U i)) := by
  have hp := Nat.mul_pos ha hq
  have hn : 0 < n := by omega
  have sorted : (fixed n f q).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  obtain ⟨U,ult,up,first,cover⟩ := anchor_indices (fixed n f q) cnt hp sorted xlt sub
  refine ⟨U,ult,up,?_⟩
  let Z := fun i => X (U i)
  let B := fun i => Y (U i)
  have zlt : ∀ i, Z i < Z (i+1) := fun i => (anchor_lt xlt).mpr (ult i)
  have blt : ∀ i, B i < B (i+1) := fun i => (anchor_lt ylt).mpr (ult i)
  have zp : ∀ i, Z (i+a*q) = Z i+n := by intro i; dsimp [Z]; rw [up, xper]
  have bp : ∀ i, B (i+a*q) = B i+n := by intro i; dsimp [B]; rw [up, yper]
  have small : ∀ i, i < a*q → Z i < n := fun i hi => xsmall _ (first i hi).1
  have zmem : ∀ i, Z i % n ∈ fixed n f q := by
    intro i
    have eq := anchor_period zp (i % (a*q)) (i / (a*q))
    rw [Nat.mod_add_div] at eq
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small _ (Nat.mod_lt i hp))]
    exact (first _ (Nat.mod_lt i hp)).2
  have bproj : ∀ i, B i % n = f (Z i % n) := fun i => proj (U i)
  have image : ∀ i, ∃ j, Z j = B i := by
    intro i
    have mem : B i % n ∈ fixed n f q := by
      rw [bproj]
      refine mem_fixed.mpr ⟨hc _ (Nat.mod_lt _ hn),?_⟩
      rw [← it_step, it, (mem_fixed.mp (zmem i)).2]
    obtain ⟨j,_,hj⟩ := cover _ mem
    change Z j = B i % n at hj
    refine ⟨j + a*q*(B i/n),?_⟩
    rw [anchor_period zp, hj, Nat.mod_add_div]
  obtain ⟨b,shift⟩ := anchor_shift hp zlt blt zp bp image
  have hb : 0 < b := by
    have h : Z 0 < Z (0+b) := by rw [shift]; exact pos (U 0)
    simpa using (anchor_lt zlt).mp h
  have le := anchor_return hq hb zlt small
    (fun i => (congrArg (· % n) (shift i)).trans (bproj i)) (mem_fixed.mp (zmem 0)).2
  intro i
  change Z (i+a) ≤ B i
  rw [← shift]
  have := anchor_gap zlt (Nat.add_le_add_left le i)
  omega

end Census
