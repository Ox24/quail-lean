import Std

/-! The three pilot submissions in A, B, C order. The origin remains fixed. -/
namespace Census.Deadline

def proposals : List (List (Nat × List Nat)) := [
  [(0,[4,4,4]), (1,[4,4,4]), (0,[3,3,3,3]), (2,[1,3,4,4]),
   (0,[4,2,4,2]), (5,[1,2,4,2,3]), (0,[2,2,2,2,2,2]), (11,[1,1,1,2,3,4])],
  [(0,[4,4,4]), (1,[3,3,3,3]), (0,[1,3,4,4]), (2,[2,4,2,4]),
   (4,[4,1,1,2,4]), (3,[2,3,1,3,3]), (1,[2,2,2,2,2,2]), (11,[1,1,1,1,4,4])],
  [(0,[4,4,4]), (1,[4,4,4]), (2,[3,3,3,3]), (11,[1,4,3,4]),
   (3,[1,2,4,1,4]), (6,[2,3,1,3,3]), (0,[2,2,2,2,2,2]), (9,[1,1,1,4,2,3])]
]

abbrev Proposal := Nat × List Nat

abbrev Valid (p : Proposal) : Prop :=
  p.1 < 12 ∧ 3 ≤ p.2.length ∧ p.2.length ≤ 6 ∧
  (∀ g ∈ p.2, 1 ≤ g ∧ g ≤ 4) ∧ p.2.sum = 12

/-- Record each left endpoint, omitting the repeated endpoint after the last gap. -/
def residues (r : Nat) : List Nat → List Nat
  | [] => []
  | g :: gs => (r % 12) :: residues (r + g) gs

abbrev Due (p : Proposal) (n : Nat) : Prop := n % 12 ∈ residues p.1 p.2

/-- Search the next k positions, including n. Return k if all tests fail. -/
def firstWait (p : Proposal) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if Due p n then 0 else firstWait p (n + 1) k + 1

def slack (p : Proposal) (n : Nat) := firstWait p n 4
def deadline (p : Proposal) (n : Nat) := n + slack p n

abbrev Covers (p : Proposal) : Prop := ∀ n ∈ List.range 12, slack p n ≤ 3

private theorem wait_congr (p : Proposal) {m n : Nat} (h : m % 12 = n % 12) (k : Nat) :
    firstWait p m k = firstWait p n k := by
  induction k generalizing m n with
  | zero => rfl
  | succ k ih =>
    have hs : (m + 1) % 12 = (n + 1) % 12 := by
      rw [← Nat.mod_add_mod m 12 1, ← Nat.mod_add_mod n 12 1, h]
    simp only [firstWait, Due, h, ih hs]

private theorem wait_hits (p : Proposal) (n k : Nat) (h : firstWait p n k < k) :
    Due p (n + firstWait p n k) := by
  induction k generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    by_cases hd : Due p n
    · simpa only [firstWait, if_pos hd, Nat.add_zero] using hd
    · simp only [firstWait, if_neg hd, Nat.succ_lt_succ_iff] at h ⊢
      rw [Nat.add_comm (firstWait p (n + 1) k), ← Nat.add_assoc]
      exact ih _ h

private theorem wait_min (p : Proposal) (n d k : Nat) (h : Due p (n + d)) :
    firstWait p n k ≤ d := by
  induction k generalizing n d with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [firstWait]
    split
    · exact Nat.zero_le _
    next hd =>
      cases d with
      | zero => exact False.elim (hd h)
      | succ d =>
        apply Nat.succ_le_succ
        apply ih
        rwa [show n + 1 + d = n + (d + 1) by omega]

theorem slack_mod (p : Proposal) (n : Nat) : slack p (n % 12) = slack p n :=
  wait_congr p (Nat.mod_mod n 12) 4

theorem translation (p : Proposal) (n : Nat) :
    deadline p (n + 12) = deadline p n + 12 := by
  have h : slack p (n + 12) = slack p n := wait_congr p (Nat.add_mod_right n 12) 4
  unfold deadline
  rw [h]
  omega

structure Rounder (p : Proposal) : Prop where
  bound : ∀ n, n ≤ deadline p n ∧ deadline p n ≤ n + 3
  due : ∀ n, Due p (deadline p n)
  earliest : ∀ n m, n ≤ m → Due p m → deadline p n ≤ m
  idempotent : ∀ n, deadline p (deadline p n) = deadline p n
  monotone : ∀ n m, n ≤ m → deadline p n ≤ deadline p m
  period : ∀ n, deadline p (n + 12) = deadline p n + 12

theorem covers_rounder {p : Proposal} (hc : Covers p) : Rounder p := by
  have hs (n : Nat) : slack p n ≤ 3 := by
    rw [← slack_mod p n]
    exact hc _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hb (n : Nat) : n ≤ deadline p n ∧ deadline p n ≤ n + 3 :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hs n) _⟩
  have hd (n : Nat) : Due p (deadline p n) := wait_hits p n 4 (Nat.lt_succ_of_le (hs n))
  have he (n m : Nat) (h : n ≤ m) (hm : Due p m) : deadline p n ≤ m := by
    have hw : slack p n ≤ m - n := wait_min p n (m - n) 4 (by rwa [Nat.add_sub_of_le h])
    unfold deadline
    omega
  refine ⟨hb, hd, he, ?_, ?_, translation p⟩
  · intro n
    exact Nat.le_antisymm (he _ _ (Nat.le_refl _) (hd n)) (hb _).1
  · intro n m h
    exact he _ _ (Nat.le_trans h (hb m).1) (hd m)

/-- The twelve probes are the values at times 0 through 11, in that order. -/
def signature (p : Proposal) := (List.range 12).map (deadline p)

theorem signature_iff (p q : Proposal) :
    signature p = signature q ↔ deadline p = deadline q := by
  constructor
  · intro h
    funext n
    have he := List.map_inj_left.mp h (n % 12) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    unfold deadline at he ⊢
    rw [slack_mod, slack_mod] at he
    exact congrArg (n + ·) (Nat.add_left_cancel he)
  · intro h
    simp only [signature, h]

/-- Storing waits instead of absolute outputs gives the same comparison. -/
theorem slack_signature_iff (p q : Proposal) :
    (List.range 12).map (slack p) = (List.range 12).map (slack q) ↔
      deadline p = deadline q := by
  rw [← signature_iff p q]
  simp only [signature, List.map_inj_left, deadline, Nat.add_left_cancel_iff]

theorem all_valid : ∀ p ∈ proposals.flatten, Valid p := by decide

theorem all_cover : ∀ p ∈ proposals.flatten, Covers p := by decide

theorem all_rounders : ∀ p ∈ proposals.flatten, Valid p ∧ Rounder p :=
  fun p hp => ⟨all_valid p hp, covers_rounder (all_cover p hp)⟩

theorem source_checks : proposals.length = 3 ∧ proposals.flatten.length = 24 ∧
    ∀ row ∈ proposals, row.length = 8 ∧ (row.map signature).Nodup := by decide

/- Keep one copy of each signature and prove that none were lost. -/
private def unique : List (List Nat) → List (List Nat)
  | [] => []
  | s :: ss => if s ∈ ss then unique ss else s :: unique ss

private theorem mem_unique (s : List Nat) (ss : List (List Nat)) :
    s ∈ unique ss ↔ s ∈ ss := by
  induction ss with
  | nil => simp [unique]
  | cons t ts ih =>
    rw [unique]
    split
    · rename_i ht
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ ht) id⟩
    · simp only [List.mem_cons, ih]

private theorem unique_nodup (ss : List (List Nat)) : (unique ss).Nodup := by
  induction ss with
  | nil => simp [unique]
  | cons s ss ih =>
    rw [unique]
    split
    · exact ih
    next h => exact List.nodup_cons.mpr ⟨fun hm => h ((mem_unique _ _).mp hm), ih⟩

def distinctKeys := unique (proposals.flatten.map signature)

/-- Filtering the outer list counts each source at most once per function. -/
def sourcesOf (s : List Nat) :=
  proposals.filter (fun row => decide (s ∈ row.map signature))

def sharedKeys := distinctKeys.filter (fun s => decide (2 ≤ (sourcesOf s).length))

theorem keys_nodup : distinctKeys.Nodup ∧ sharedKeys.Nodup :=
  ⟨unique_nodup _, List.Pairwise.filter _ (unique_nodup _)⟩

theorem key_iff (s : List Nat) :
    s ∈ distinctKeys ↔ ∃ p ∈ proposals.flatten, signature p = s := by
  rw [distinctKeys, mem_unique, List.mem_map]

theorem distinct_iff (p : Proposal) :
    signature p ∈ distinctKeys ↔ ∃ q ∈ proposals.flatten, deadline q = deadline p := by
  simp only [key_iff, signature_iff]

theorem sources_iff (p : Proposal) (row : List Proposal) :
    row ∈ sourcesOf (signature p) ↔
      row ∈ proposals ∧ ∃ q ∈ row, deadline q = deadline p := by
  simp only [sourcesOf, List.mem_filter, decide_eq_true_eq, List.mem_map, signature_iff]

private theorem two_iff {α : Type} {xs : List α} (hd : xs.Nodup) :
    2 ≤ xs.length ↔ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
  match xs with
  | [] => simp
  | [_] => simp
  | x :: y :: ys =>
    constructor
    · intro _
      refine ⟨x, by simp, y, by simp, ?_⟩
      intro e
      exact (List.nodup_cons.mp hd).1 (by simp [e])
    · intro _
      simp

theorem shared_iff (p : Proposal) :
    signature p ∈ sharedKeys ↔
      ∃ a ∈ proposals, ∃ b ∈ proposals, a ≠ b ∧
        (∃ q ∈ a, deadline q = deadline p) ∧ (∃ q ∈ b, deadline q = deadline p) := by
  have hr : proposals.Nodup := by decide
  have hd : (sourcesOf (signature p)).Nodup := List.Pairwise.filter _ hr
  rw [sharedKeys, List.mem_filter, decide_eq_true_eq, two_iff hd]
  constructor
  · rintro ⟨_, a, ha, b, hb, hne⟩
    obtain ⟨ha', hqa⟩ := (sources_iff p a).mp ha
    obtain ⟨hb', hqb⟩ := (sources_iff p b).mp hb
    exact ⟨a, ha', b, hb', hne, hqa, hqb⟩
  · rintro ⟨a, ha, b, hb, hne, hqa, hqb⟩
    refine ⟨?_, a, (sources_iff p a).mpr ⟨ha, hqa⟩, b, (sources_iff p b).mpr ⟨hb, hqb⟩, hne⟩
    obtain ⟨q, hq, he⟩ := hqa
    exact (distinct_iff p).mpr ⟨q, List.mem_flatten.mpr ⟨a, ha, hq⟩, he⟩

theorem census_counts : distinctKeys.length = 20 ∧ sharedKeys.length = 3 := by decide

theorem shared_details :
    sharedKeys = [(0,[4,4,4]), (1,[4,4,4]), (0,[2,2,2,2,2,2])].map signature ∧
    sharedKeys.map (fun s => (sourcesOf s).length) = [3,2,2] := by decide

end Census.Deadline
