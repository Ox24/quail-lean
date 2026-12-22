import Census.Receipt
import Census.Quota

/-! A finite receipt for an entire budget. Check rows supplied as data, prove
their number, and quantify over every other full word of the given length. -/
namespace Census.Catalogue

abbrev Code := Nat × Nat
abbrev Row := Code × List Nat

def column (q size : Nat) : List Code :=
  (List.range size).map fun i => (i+1, q)

def codes (n r m : Nat) : Nat → List Code
  | 0 => []
  | k+1 => codes n r m k ++ column (k+1) (quota n r m (k+1))

variable {n r m k a q : Nat} {xs : List Row}

theorem mem_column {s : Nat} :
    (a,q) ∈ column k s ↔ 0 < a ∧ a ≤ s ∧ q = k := by
  simp only [column,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    omega
  · rintro ⟨ha,h,rfl⟩
    exact ⟨a-1,by omega,by omega,rfl⟩

theorem mem_codes :
    (a,q) ∈ codes n r m k ↔ 0 < q ∧ q ≤ k ∧ 0 < a ∧ a ≤ quota n r m q := by
  induction k with
  | zero =>
    constructor
    · simp [codes]
    · rintro ⟨hq,hk,_⟩
      omega
  | succ k ih =>
    rw [codes,List.mem_append,ih,mem_column]
    by_cases h : q = k+1
    · subst q; omega
    · omega

theorem codes_nodup (n r m k : Nat) : (codes n r m k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [codes,List.Nodup,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · unfold column
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Nat.succ.inj (congrArg Prod.fst e)))
        List.nodup_range
    · rintro ⟨a,q⟩ h b hb rfl
      have := (mem_codes.mp h).2.1
      have := (mem_column.mp hb).2.2
      omega

theorem codes_length (n r m k : Nat) :
    (codes n r m k).length = sumN k (fun i => quota n r m (i+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codes,List.length_append,ih,sumN_succ]
    simp [column]

def test (n r m : Nat) (x : Row) : Bool :=
  feasible n r x.1.1 x.1.2 x.2 && decide (x.2.length = m)

def accept (n r m : Nat) (xs : List Row) : Bool :=
  decide (r < n ∧ xs.map Prod.fst = codes n r m r) && xs.all (test n r m)

def Matches (n : Nat) (x : Row) (s : Nat → Nat) : Prop :=
  ∀ k, 0 < k → sig n (run n x.2) k = s k

structure Complete (n r m : Nat) (xs : List Row) : Prop where
  count : xs.length = sumN r (fun i => quota n r m (i+1))
  sound : ∀ x ∈ xs, Valid n r x.1.1 x.1.2 x.2 ∧ x.2.length = m
  separate : xs.Pairwise (fun x y => ¬ Matches n x (sig n (run n y.2)))
  exhaustive : ∀ s, (∃ w, Shows n r s w ∧ w.length = m) ↔ ∃ x ∈ xs, Matches n x s

theorem certify (checked : accept n r m xs = true) : Complete n r m xs := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,test] at checked
  obtain ⟨⟨hr,keys⟩,ok⟩ := checked
  have good (x : Row) (h : x ∈ xs) :
      Valid n r x.1.1 x.1.2 x.2 ∧ x.2.length = m :=
    ⟨(verify_word (ok x h).1).1,(ok x h).2⟩
  have pos (x : Row) (h : x ∈ xs) : 0 < x.1.1 ∧ 0 < x.1.2 := by
    have mem : (x.1.1,x.1.2) ∈ codes n r m r := keys ▸ List.mem_map.mpr ⟨x,h,rfl⟩
    have b := mem_codes.mp mem
    exact ⟨b.2.2.1,b.1⟩
  refine ⟨?_,good,?_,?_⟩
  · have l := congrArg List.length keys
    rw [List.length_map,codes_length] at l
    exact l
  · have nd : (xs.map Prod.fst).Nodup := keys.symm ▸ codes_nodup n r m r
    rw [List.Nodup,List.pairwise_map] at nd
    refine nd.imp_of_mem ?_
    intro x y hx hy distinct same
    have inj := returns_injective (pos x hx).1 (pos x hx).2 (pos y hy).1 (pos y hy).2
      (fun k hk => ((good x hx).1.2.2 k hk).symm.trans
        ((same k hk).trans ((good y hy).1.2.2 k hk)))
    exact distinct (Prod.ext inj.1 inj.2)
  · intro s
    constructor
    · intro realizable
      obtain ⟨q,a,hq,hqr,ha,bound,eq⟩ := (spectrum_at hr s).mp realizable
      have mem : (a,q) ∈ xs.map Prod.fst := by
        rw [keys]
        exact mem_codes.mpr ⟨hq,hqr,ha,bound⟩
      obtain ⟨⟨⟨a',q'⟩,w⟩,hx,heq⟩ := List.mem_map.mp mem
      change (a',q') = (a,q) at heq
      cases heq
      exact ⟨_,hx,fun k hk => ((good _ hx).1.2.2 k hk).trans (eq k hk).symm⟩
    · rintro ⟨x,hx,he⟩
      obtain ⟨⟨full,rank,_⟩,len⟩ := good x hx
      exact ⟨x.2,⟨full,rank,he⟩,len⟩

/-- The expected size is two. A short catalogue, two different words with
the same answer and a mislabeled copy all fail. -/
theorem controls :
    let x : Row := ((1,1),[0,1,3,0,2,3])
    let y : Row := ((1,1),[0,1,3,2,0,3])
    let z : Row := ((1,2),[0,0,0,1,3,2])
    accept 4 2 6 [x,z] = true ∧ accept 4 2 6 [x] = false ∧
    accept 4 2 6 [x,y] = false ∧ accept 4 2 6 [x,((1,2),y.2)] = false := by
  decide

end Census.Catalogue
