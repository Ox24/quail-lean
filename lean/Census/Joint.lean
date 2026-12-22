import Census.Cell

/-! The sum of independent observation cells. The projection onto shared answers
at a fixed total need not be an interval, even with two sources. -/
namespace Census

abbrev Cell := Nat × List Nat

def SumWith (P : Nat → List Nat → Nat → Nat → Prop) : List Cell → Nat → Nat → Prop
  | [], d, b => d = 0 ∧ b = 0
  | (m,xs)::cs, d, b => ∃ i j k l, P m xs i j ∧ SumWith P cs k l ∧ i+k = d ∧ j+l = b

theorem joint_iff (cs : List Cell) (d b : Nat) :
    SumWith Real cs d b ↔ SumWith CellBounds cs d b := by
  induction cs generalizing d b with
  | nil => rfl
  | cons c cs ih => cases c; simp only [SumWith,real_iff,ih]

private theorem mixed_two {k l : Nat} (h : Real 2 [] k l) :
    k = l ∧ 0 < k ∧ k ≤ 2 := by
  have b := h.bounds
  simp only [CellBounds,List.length_nil] at b
  omega

private theorem pure_two {i j : Nat} (h : Real 0 [0,1] i j) :
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  rcases h.bounds with ⟨rfl,_,le,ys,b,sub⟩ | ⟨pos,lo,_,hi,_⟩
  · have u : [0,1].length ≤ ys.length := size_mono (by decide) sub
    change 2 ≤ ys.length at u
    change i ≤ 2 at le
    exact Or.inr ⟨by omega,rfl⟩
  · simp only [List.length_cons,List.length_nil] at *
    omega

theorem hole (b : Nat) :
    SumWith Real [(0,[0,1]),(2,[])] 3 b ↔ b = 1 ∨ b = 3 := by
  simp only [SumWith]
  constructor
  · rintro ⟨i,j,k,l,p,⟨s,t,v,w,m,⟨rfl,rfl⟩,_,_⟩,_,_⟩
    have := pure_two p
    have := mixed_two m
    omega
  · rintro (rfl | rfl)
    · exact ⟨2,0,1,1,.done,⟨1,1,0,0,.join .done,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    · exact ⟨1,1,2,2,.mix (by decide) .done,⟨2,2,0,0,.done,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

end Census
