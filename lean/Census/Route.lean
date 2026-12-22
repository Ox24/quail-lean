import Census.Lower

/-! Routing ordered representatives around a cycle with at least one free site.
The positions and targets are increasing lifts. Letters act on their residues. -/
namespace Census

namespace Routing

private theorem mono {Z : Nat → Nat} (zs : ∀ i, Z i < Z (i+1))
    {i j : Nat} (h : i ≤ j) : Z i ≤ Z j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (zs j))

private theorem strict {Z : Nat → Nat} (zs : ∀ i, Z i < Z (i+1))
    {i j : Nat} (h : i < j) : Z i < Z j :=
  Nat.lt_of_lt_of_le (zs i) (mono zs h)

private theorem window {n a x y : Nat} (hx : a ≤ x) (hX : x < a+n)
    (hy : a ≤ y) (hY : y < a+n) (he : x % n = y % n) : x = y := by
  have mx := Nat.mod_add_div x n
  have my := Nat.mod_add_div y n
  rcases Nat.lt_trichotomy (x / n) (y / n) with h | h | h
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega
  · rw [h] at mx
    omega
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega

private theorem inside {n r : Nat} {Z : Nat → Nat} (zs : ∀ i, Z i < Z (i+1))
    (zp : ∀ i, Z (i+r) = Z i+n) {i : Nat} (hi : i < r) :
    Z 0 ≤ Z i ∧ Z i < Z 0 + n := by
  have h := strict zs hi
  have h0 := zp 0
  rw [Nat.zero_add] at h0
  exact ⟨mono zs (Nat.zero_le _), h0 ▸ h⟩

private theorem inject {n r : Nat} {Z : Nat → Nat} (zs : ∀ i, Z i < Z (i+1))
    (zp : ∀ i, Z (i+r) = Z i+n) {i j : Nat} (hi : i < r) (hj : j < r)
    (he : Z i % n = Z j % n) : i = j := by
  obtain ⟨hli, hui⟩ := inside zs zp hi
  obtain ⟨hlj, huj⟩ := inside zs zp hj
  have eq := window hli hui hlj huj he
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim ((Nat.ne_of_lt (strict zs h)) eq)
  · exact h
  · exact False.elim ((Nat.ne_of_lt (strict zs h)) eq.symm)

private def Ready (Z T : Nat → Nat) (i : Nat) : Prop :=
  Z i < T i ∧ Z i + 1 < Z (i+1)

private theorem ready_mod {n r : Nat} {Z T : Nat → Nat}
    (zp : ∀ i, Z (i+r) = Z i+n) (tp : ∀ i, T (i+r) = T i+n) (i : Nat) :
    Ready Z T (i % r) ↔ Ready Z T i := by
  have hp (j k : Nat) : Ready Z T (j+r*k) ↔ Ready Z T j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      refine Iff.trans ?_ ih
      unfold Ready
      rw [show j+r*k+r+1 = j+r*k+1+r by omega, zp, zp, tp]
      omega
  simpa only [Nat.mod_add_div] using (hp (i % r) (i / r)).symm

/- If an unfinished representative is blocked, the next one is unfinished too.
Following a whole period of blocked representatives would force n = r. -/
private theorem choose {n r : Nat} {Z T : Nat → Nat} (hr : 0 < r) (hn : r < n)
    (zs : ∀ i, Z i < Z (i+1)) (ts : ∀ i, T i < T (i+1))
    (zp : ∀ i, Z (i+r) = Z i+n) (tp : ∀ i, T (i+r) = T i+n)
    (zt : ∀ i, Z i ≤ T i) (h : ¬ ∀ i, i < r → Z i = T i) :
    ∃ k, k < r ∧ Ready Z T k := by
  apply Classical.byContradiction
  intro hno
  have blocked (i : Nat) : ¬ Ready Z T i :=
    fun hi => hno ⟨i % r, Nat.mod_lt _ hr, (ready_mod zp tp i).mpr hi⟩
  apply h
  intro i _
  apply Classical.byContradiction
  intro he
  have chain (k : Nat) : Z (i+k) = Z i + k ∧ Z (i+k) < T (i+k) := by
    induction k with
    | zero => exact ⟨rfl, Nat.lt_of_le_of_ne (zt i) he⟩
    | succ k ih =>
      have hgap := blocked (i+k)
      unfold Ready at hgap
      have hz := zs (i+k)
      have ht := ts (i+k)
      rw [← Nat.add_assoc]
      omega
  have hlast := (chain r).1
  rw [zp] at hlast
  omega

private def advance (r k : Nat) (Z : Nat → Nat) (i : Nat) :=
  if i % r = k then Z i + 1 else Z i

private theorem advance_ok {n r k : Nat} {Z T : Nat → Nat}
    (zs : ∀ i, Z i < Z (i+1)) (zp : ∀ i, Z (i+r) = Z i+n)
    (tp : ∀ i, T (i+r) = T i+n) (zt : ∀ i, Z i ≤ T i) (hk : Ready Z T k) :
    (∀ i, advance r k Z i < advance r k Z (i+1)) ∧
    (∀ i, advance r k Z (i+r) = advance r k Z i + n) ∧
    (∀ i, Z i ≤ advance r k Z i) ∧ (∀ i, advance r k Z i ≤ T i) := by
  have hmove (i : Nat) (h : i % r = k) : Ready Z T i := by
    apply (ready_mod zp tp i).mp
    rwa [h]
  have hlo (i : Nat) : Z i ≤ advance r k Z i := by
    unfold advance
    split <;> omega
  refine ⟨?_, ?_, hlo, ?_⟩
  · intro i
    apply Nat.lt_of_lt_of_le _ (hlo (i+1))
    unfold advance
    split
    next h => exact (hmove i h).2
    next => exact zs i
  · intro i
    unfold advance
    rw [Nat.add_mod_right, zp]
    split <;> omega
  · intro i
    unfold advance
    split
    next h => exact (hmove i h).1
    next => exact zt i

/- A state that started at x waits until its representative reaches it.
While waiting, it lies strictly between neighboring representatives. -/
private theorem move_fiber {n r i k x : Nat} {Z : Nat → Nat}
    (zs : ∀ i, Z i < Z (i+1)) (zp : ∀ i, Z (i+r) = Z i+n)
    (hi : i < r) (hk : k < r) (hx : x < Z (i+1)) :
    max x (Z i) + (if max x (Z i) % n = Z k % n then 1 else 0) =
      max x (advance r k Z i) := by
  have hl : Z i ≤ advance r k Z i := by
    unfold advance
    split <;> omega
  by_cases h : x ≤ Z i
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.le_trans h hl)]
    unfold advance
    rw [Nat.mod_eq_of_lt hi]
    by_cases he : i = k
    · subst k
      simp
    · have hne : Z i % n ≠ Z k % n := fun eq => he (inject zs zp hi hk eq)
      simp only [if_neg hne, if_neg he, Nat.add_zero]
  · have hu : advance r k Z i ≤ x := by
      unfold advance
      split <;> omega
    rw [Nat.max_eq_left (Nat.le_of_not_ge h), Nat.max_eq_left hu]
    have hne : x % n ≠ Z k % n := by
      intro eq
      obtain ⟨hlk, huk⟩ := inside zs zp hk
      have hli := (inside zs zp hi).1
      have hup := mono zs (show i + 1 ≤ r from hi)
      have h0 := zp 0
      rw [Nat.zero_add] at h0
      have ex := window (a := Z 0) (x := x) (by omega) (by omega) hlk huk eq
      by_cases hki : k ≤ i
      · have := mono zs hki
        omega
      · have := mono zs (show i + 1 ≤ k by omega)
        omega
    rw [if_neg hne, Nat.add_zero]

private theorem step_lift (n i x : Nat) :
    step n i (x % n) = (x + (if x % n = i then 1 else 0)) % n := by
  unfold step
  split
  · exact Nat.mod_add_mod _ _ _
  · rfl

private theorem sum_one {f g : Nat → Nat} {k : Nat} (xs : List Nat)
    (hd : xs.Nodup) (hk : k ∈ xs) (h1 : f k = g k + 1)
    (h0 : ∀ i ∈ xs, i ≠ k → f i = g i) :
    (xs.map f).sum = (xs.map g).sum + 1 := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have rest (j : Nat) (hj : j ∈ xs) : j ≠ k → f j = g j :=
      h0 j (List.mem_cons_of_mem _ hj)
    by_cases he : i = k
    · subst i
      have hm : xs.map f = xs.map g := List.map_congr_left fun j hj =>
        rest j hj (fun e => hi (e ▸ hj))
      rw [hm, h1]
      omega
    · rw [h0 i (List.mem_cons_self ..) he,
          ih ht ((List.mem_cons.mp hk).resolve_left (Ne.symm he)) rest, Nat.add_assoc]

private def cost (r : Nat) (Z T : Nat → Nat) :=
  ((List.range r).map (fun i => T i - Z i)).sum

private theorem cost_done {r : Nat} {Z T : Nat → Nat}
    (h : ∀ i, i < r → Z i = T i) : cost r Z T = 0 := by
  have hs (xs : List Nat) : (xs.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]
  unfold cost
  have eq : (List.range r).map (fun i => T i - Z i) =
      (List.range r).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    rw [h i (List.mem_range.mp hi), Nat.sub_self]
  rw [eq, hs]

private theorem cost_move {r k : Nat} {Z T : Nat → Nat}
    (hk : k < r) (h : Ready Z T k) :
    cost r Z T = cost r (advance r k Z) T + 1 := by
  apply sum_one (List.range r) List.nodup_range (List.mem_range.mpr hk)
  · simp only [advance, Nat.mod_eq_of_lt hk, if_true]
    have := h.1
    omega
  · intro j hj hne
    simp only [advance, Nat.mod_eq_of_lt (List.mem_range.mp hj), if_neg hne]

/- The suffix has one letter per remaining representative step. Tracking
the lift for every input also records full turns and stationary endpoints. -/
private theorem finish {n r : Nat} {B T : Nat → Nat} (hr : 0 < r) (hn : r < n)
    (ts : ∀ i, T i < T (i+1)) (tp : ∀ i, T (i+r) = T i+n)
    (dom : ∀ i, B (i+1) ≤ T i + 1) (m : Nat) (Z : Nat → Nat)
    (zs : ∀ i, Z i < Z (i+1)) (zp : ∀ i, Z (i+r) = Z i+n)
    (bz : ∀ i, B i ≤ Z i) (zt : ∀ i, Z i ≤ T i) (hc : cost r Z T = m) :
    ∃ w : List Nat, w.length = m ∧ (∀ a ∈ w, a < n) ∧
      (∀ i, i < r → ∀ x, B i ≤ x → x < B (i+1) →
        max x (Z i) + moves n w (max x (Z i) % n) = T i) := by
  induction m using Nat.strongRecOn generalizing Z with
  | ind m ih =>
    by_cases h : ∀ i, i < r → Z i = T i
    · refine ⟨[], (cost_done h).symm.trans hc, ?_, ?_⟩
      · simp
      · intro i hi x _ hx
        have hxt : x ≤ T i := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hx (dom i))
        rw [h i hi, Nat.max_eq_right hxt]
        rfl
    · obtain ⟨k, hk, hmove⟩ := choose hr hn zs ts zp tp zt h
      obtain ⟨us, up, zu, ut⟩ := advance_ok zs zp tp zt hmove
      have bu (i : Nat) : B i ≤ advance r k Z i := Nat.le_trans (bz i) (zu i)
      have hcost := cost_move hk hmove
      obtain ⟨w, hw, hvalid, hreach⟩ :=
        ih (cost r (advance r k Z) T) (by omega) (advance r k Z) us up bu ut rfl
      refine ⟨(Z k % n) :: w, ?_, ?_, ?_⟩
      · rw [List.length_cons, hw, ← hcost, hc]
      · intro a ha
        rcases List.mem_cons.mp ha with he | hm
        · exact he.symm ▸ Nat.mod_lt _ (Nat.lt_trans hr hn)
        · exact hvalid a hm
      · intro i hi x hlo hhi
        rw [moves, ← Nat.add_assoc, step_lift,
          move_fiber zs zp hi hk (Nat.lt_of_lt_of_le hhi (bz (i+1)))]
        exact hreach i hi x hlo hhi

private theorem used {n x : Nat} {w : List Nat} (h : 0 < moves n w x) : x ∈ w := by
  induction w with
  | nil => exact False.elim (Nat.lt_irrefl _ h)
  | cons a w ih =>
    by_cases he : x = a
    · exact List.mem_cons.mpr (Or.inl he)
    · simp only [moves, step, if_neg he, Nat.zero_add] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem block {B : Nat → Nat} (zero : B 0 = 0)
    {x r : Nat} (hx : x < B r) : ∃ i, i < r ∧ B i ≤ x ∧ x < B (i+1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : x < B r
    · obtain ⟨i, hi, hlo, hhi⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
    · exact ⟨r, Nat.lt_succ_self _, Nat.le_of_not_gt h, hx⟩

end Routing

/-- Targets within one period have distinct residues. -/
theorem route_injective {n r : Nat} {T : Nat → Nat}
    (ts : ∀ i, T i < T (i+1)) (tp : ∀ i, T (i+r) = T i+n)
    {i j : Nat} (hi : i < r) (hj : j < r) (eq : T i % n = T j % n) : i = j :=
  Routing.inject ts tp hi hj eq

open Routing in
/-- Route blocks from any origin. A target may equal the last site of its block,
in which case that site is stationary. Every input has its exact lifted cost. -/
theorem route_blocks {n r : Nat} (B T : Nat → Nat) (hr : 0 < r) (hn : r < n)
    (bs : ∀ i, B i < B (i+1)) (ts : ∀ i, T i < T (i+1))
    (bp : ∀ i, B (i+r) = B i+n) (tp : ∀ i, T (i+r) = T i+n)
    (dom : ∀ i, B (i+1) ≤ T i + 1) :
    ∃ w : List Nat, (∀ a ∈ w, a < n) ∧
      w.length = ((List.range r).map (fun i => T i - B i)).sum ∧
      (∀ i, i < r → ∀ x, B i ≤ x → x < B (i+1) → run n w (x%n) = T i % n) ∧
      (∀ i, i < r → ∀ x, B i ≤ x → x < B (i+1) → moves n w (x%n) = T i - x) := by
  have bt (i : Nat) : B i ≤ T i := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (bs i) (dom i))
  obtain ⟨w, hw, hvalid, hlift⟩ :=
    finish hr hn ts tp dom (cost r B T) B bs bp (fun _ => Nat.le_refl _) bt rfl
  have reach (i : Nat) (hi : i < r) (x : Nat) (hlo : B i ≤ x) (hhi : x < B (i+1)) :
      x + moves n w (x % n) = T i := by
    have he := hlift i hi x hlo hhi
    rwa [Nat.max_eq_left hlo] at he
  refine ⟨w, hvalid, hw, ?_, ?_⟩
  · intro i hi x hlo hhi
    have pos := Nat.lt_trans hr hn
    rw [run_eq_mod pos w (Nat.mod_lt x pos), Nat.mod_add_mod, reach i hi x hlo hhi]
  · intro i hi x hlo hhi
    have := reach i hi x hlo hhi
    omega

open Routing in
/-- Realize a periodic family of ordered fibers and targets. Each representative
moves forward exactly its lifted displacement, paying one letter per step. -/
theorem route {n r : Nat} (B T : Nat → Nat) (hr : 0 < r) (hn : r < n)
    (zero : B 0 = 0) (bs : ∀ i, B i < B (i+1)) (ts : ∀ i, T i < T (i+1))
    (bp : ∀ i, B (i+r) = B i+n) (tp : ∀ i, T (i+r) = T i+n)
    (dom : ∀ i, B (i+1) ≤ T i) :
    ∃ w, Full n w ∧ w.length = ((List.range r).map (fun i => T i - B i)).sum ∧
      Rank n (run n w) r ∧
      ∀ i, i < r → ∀ x, B i ≤ x → x < B (i+1) → run n w x = T i % n := by
  have br : B r = n := by simpa [zero] using bp 0
  obtain ⟨w, hvalid, hw, hrun, hmoves⟩ :=
    route_blocks B T hr hn bs ts bp tp (fun i => Nat.le_succ_of_le (dom i))
  have fiber (i : Nat) (hi : i < r) (x : Nat) (hlo : B i ≤ x) (hhi : x < B (i+1)) :
      run n w x = T i % n := by
    have hx : x < n := by
      rw [← br]
      exact Nat.lt_of_lt_of_le hhi (mono bs hi)
    have he := hrun i hi x hlo hhi
    rwa [Nat.mod_eq_of_lt hx] at he
  refine ⟨w, ?_, hw, ?_, fiber⟩
  · intro x
    refine ⟨hvalid x, ?_⟩
    intro hx
    obtain ⟨i, hi, hlo, hhi⟩ := block zero (show x < B r by rwa [br])
    have hm := hmoves i hi x hlo hhi
    rw [Nat.mod_eq_of_lt hx] at hm
    exact used (n := n) (hm.symm ▸ Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hhi (dom i)))
  · refine ⟨(List.range r).map (fun i => T i % n), ?_, by simp, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj hne he
      exact hne (route_injective ts tp (List.mem_range.mp hi) (List.mem_range.mp hj) he)
    · intro y
      rw [List.mem_map]
      constructor
      · rintro ⟨i, hi, he⟩
        have hir := List.mem_range.mp hi
        have hb : B i < n := by rw [← br]; exact strict bs hir
        exact ⟨B i, hb, (fiber i hir _ (Nat.le_refl _) (bs i)).trans he⟩
      · rintro ⟨x, hx, he⟩
        obtain ⟨i, hi, hlo, hhi⟩ := block zero (show x < B r by rwa [br])
        exact ⟨i, List.mem_range.mpr hi, (fiber i hi x hlo hhi).symm.trans he⟩

end Census
