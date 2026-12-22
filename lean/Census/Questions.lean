import Census.Realization
import Census.Lower

/-! Wójcik (2024), §1, P4 and P5. Equality concerns *all* positive iterates.
Every word in the exact-length statement must use the entire alphabet. -/
namespace Census

def Shows (n r : Nat) (s : Nat → Nat) (w : List Nat) : Prop :=
  Full n w ∧ Rank n (run n w) r ∧ ∀ k, 0 < k → sig n (run n w) k = s k

def UniversalLength (n r m : Nat) : Prop :=
  ∀ s, (∃ w, Shows n r s w) → ∃ v, Shows n r s v ∧ v.length = m

variable {n r m : Nat}

theorem p4 (hn : r < n) (s : Nat → Nat) :
    (∃ w, Shows n r s w) ↔
      ∃ a q, 0 < a ∧ 0 < q ∧ a*q ≤ r ∧
        ∀ k, 0 < k → s k = if q ∣ k then a*q else 0 := by
  constructor
  · rintro ⟨w,_,rank,eq⟩
    obtain ⟨a,q,ha,hq,hs,h⟩ := necessary (Nat.zero_lt_of_lt hn) rank
    exact ⟨a,q,ha,hq,hs,fun k hk => (eq k hk).symm.trans (h k hk)⟩
  · rintro ⟨a,q,ha,hq,hs,h⟩
    obtain ⟨w,full,rank,_,p⟩ := sufficient hn ha hq hs
    exact ⟨w,full,rank,fun k hk => (p k hk).trans (h k hk).symm⟩

theorem p5 (hr : 0 < r) (hn : r < n) :
    UniversalLength n r m ↔ n*r ≤ m := by
  have pos := Nat.zero_lt_of_lt hn
  constructor
  · intro h
    have e : ∃ w, Shows n r (fun _ => r) w := by
      exact (p4 hn _).mpr ⟨r,1,hr,by decide,by simp,by simp⟩
    obtain ⟨v,⟨full,_,eq⟩,hl⟩ := h _ e
    have l := lower_bound pos full
    rw [eq 1 (by decide),hl] at l
    exact l
  · intro le s existsWord
    obtain ⟨a,q,ha,hq,hs,h⟩ := (p4 hn s).mp existsWord
    obtain ⟨w,full,rank,hl,p⟩ := sufficient hn ha hq hs
    obtain ⟨v,hv,len,eq⟩ := pad pos full (Nat.le_trans hl le)
    refine ⟨v,⟨hv,by rw [eq]; exact rank,?_⟩,len⟩
    rw [eq]
    exact fun k hk => (p k hk).trans (h k hk).symm

end Census
