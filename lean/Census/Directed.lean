import Census.TourCore

/-! Exact shortest words and their multiplicities for supplied finite digraphs.
A node describes *all* completions of a projected vector within a bound.
The verifier needs only a shared proof tree, never the list of all answers. -/
namespace Census.Directed
open Tournament

abbrev State := List Nat
def Edges (ars w : Word) : Prop := ∀ e ∈ w, e ∈ ars

def Forms (ars : Word) (t : State) (w : Word) : Prop :=
  Edges ars w ∧ (List.range t.length).map (play w) = t

/-- Count distinct shortest arc words, allowing the empty word for identity. -/
def Optimum (ars : Word) (t : State) (w : Word) (c : Nat) : Prop :=
  Forms ars t w ∧ (∀ v, Forms ars t v → w.length ≤ v.length) ∧
  ∃ ws : List Word, ws.Nodup ∧ ws.length = c ∧
    ∀ v, v ∈ ws ↔ Forms ars t v ∧ v.length = w.length

def mark (t : State) (i : Nat) := if i ∈ t then i+1 else 0
def initial (t : State) := (List.range t.length).map (mark t)
def goal (t : State) := t.map Nat.succ
def pull (s : State) (e : Arc) := s.set e.1 (s.getD e.2 0)
def walk (s : State) (w : Word) := w.foldl pull s

def Valid (ars : Word) (t : State) :=
  decide (ars.Nodup ∧ ∀ e ∈ ars, e.1 < t.length ∧ e.2 < t.length)

variable {ars u v w es : Word} {s t : State} {c k : Nat} {e : Arc}

@[simp] theorem edges_nil : Edges ars [] := by simp [Edges]
@[simp] theorem edges_cons : Edges ars (e::w) ↔ e ∈ ars ∧ Edges ars w := by simp [Edges]
@[simp] theorem edges_rev : Edges ars w.reverse ↔ Edges ars w := by simp [Edges]

private theorem action (good : Valid ars t = true) (ok : Edges ars w) :
    (walk (initial t) w.reverse).length = t.length ∧
    ∀ i, i < t.length → (walk (initial t) w.reverse).getD i 0 = mark t (play w i) := by
  induction w with
  | nil =>
    refine ⟨by simp [initial,walk],?_⟩
    intro i hi
    simp [initial,walk,List.getD_eq_getElem?_getD,List.getElem?_range hi,play]
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨mem,ok⟩ := edges_cons.mp ok
    obtain ⟨len,act⟩ := ih ok
    unfold Valid at good
    have hy := ((of_decide_eq_true good).2 (x,y) mem).2
    have h : walk (initial t) ((x,y)::w).reverse =
        pull (walk (initial t) w.reverse) (x,y) := by
      simp [walk]
    rw [h]
    refine ⟨by simp [pull,len],?_⟩
    intro i hi
    rw [pull,List.getD_eq_getElem?_getD,List.getElem?_set]
    by_cases xi : i = x
    · subst i
      simp only [len,hi,if_pos,Option.getD_some,act _ hy,play]
    · simpa [Ne.symm xi,xi,play,List.getD_eq_getElem?_getD] using act _ hi

theorem finish (good : Valid ars t = true) (ok : Edges ars w) :
    walk (initial t) w.reverse = goal t ↔ (List.range t.length).map (play w) = t := by
  obtain ⟨len,act⟩ := action good ok
  have g : (goal t).length = t.length := by simp [goal]
  have r : ((List.range t.length).map (play w)).length = t.length := by simp
  have atGoal (i) (hi : i < t.length) : (goal t).getD i 0 = t[i]+1 := by
    simp [goal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have atMap (i) (hi : i < t.length) :
      ((List.range t.length).map (play w)).getD i 0 = play w i := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_range hi]
  constructor
  · intro eq
    refine List.ext_getElem r ?_
    intro i hi hj
    have h := act i hj
    rw [eq,atGoal _ hj] at h
    have m : play w i = t[i] := by
      unfold mark at h
      split at h <;> omega
    simp [List.getElem_map,List.getElem_range,m]
  · intro eq
    refine List.ext_getElem (len.trans g.symm) ?_
    intro i hi hj
    have hi' : i < t.length := by omega
    have z := atMap i hi'
    rw [eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some] at z
    have h := act i hi'
    rw [← z,mark,if_pos (List.getElem_mem hi'),← atGoal i hi'] at h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h

def wrong : State → State → Nat
  | a::s, b::t => (if a = b then 0 else 1) + wrong s t
  | _, _ => 0

private theorem wrong_self (s : State) : wrong s s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [wrong,ih]

private theorem wrong_step (s t : State) (i y : Nat) :
    wrong s t ≤ wrong (s.set i y) t + 1 := by
  induction s generalizing i t with
  | nil => simp [wrong]
  | cons x s ih =>
    cases t with
    | nil => cases i <;> simp [wrong]
    | cons z t =>
      cases i with
      | zero => simp only [List.set_cons_zero,wrong]; split <;> omega
      | succ i =>
        have := ih t i
        simp only [List.set_cons_succ,wrong]
        omega

theorem mismatch (h : walk s w = t) : wrong s t ≤ w.length := by
  induction w generalizing s with
  | nil =>
    change s = t at h
    subst t; simp [wrong_self]
  | cons a w ih =>
    have step := wrong_step s t a.1 (s.getD a.2 0)
    have le := ih (s:=pull s a) h
    rw [List.length_cons]
    exact Nat.le_trans step (Nat.add_le_add_right le 1)

/-- The list may be implicit. It must contain exactly the admissible
words of length at most k, with none strictly shorter. -/
def Answers (P : Word → Prop) (k c : Nat) : Prop :=
  ∃ ws : List Word, ws.Nodup ∧ ws.length = c ∧
    (∀ v, v ∈ ws ↔ P v ∧ v.length ≤ k) ∧ ∀ v ∈ ws, v.length = k

def Task (ars : Word) (t s : State) (w : Word) : Prop := Edges ars w ∧ walk s w = t
def Node (ars : Word) (t s : State) (k c : Nat) := Answers (Task ars t s) k c

def Starts (ars : Word) (t s : State) (es : Word) (w : Word) : Prop :=
  ∃ e ∈ es, ∃ v, w = e::v ∧ Task ars t (pull s e) v

def Row (ars : Word) (t s : State) (k : Nat) (es : Word) (c : Nat) :=
  Answers (Starts ars t s es) (k+1) c

theorem none (h : k < wrong s t) : Node ars t s k 0 := by
  refine ⟨[],by simp,rfl,?_,by simp⟩
  intro v
  constructor
  · simp
  rintro ⟨⟨_,fin⟩,le⟩
  exact False.elim ((Nat.not_le_of_lt h) (Nat.le_trans (mismatch fin) le))

theorem zero (h : s = t) : Node ars t s 0 1 := by
  subst s
  refine ⟨[[]],by simp,rfl,?_,by simp⟩
  intro v
  cases v <;> simp [Task,walk]

theorem miss (h : s ≠ t) : Node ars t s 0 0 := by
  refine ⟨[],by simp,rfl,?_,by simp⟩
  intro v
  cases v <;> simp [Task,walk,h]

theorem tail_nil : Row ars t s k [] 0 :=
  ⟨[],by simp,rfl,by simp [Starts],by simp⟩

theorem tail_cons {a b : Nat} (first : Node ars t (pull s e) k a)
    (rest : Row ars t s k es b) (ne : e ∉ es) : Row ars t s k (e::es) (a+b) := by
  obtain ⟨xs,nx,lx,mx,dx⟩ := first
  obtain ⟨ys,ny,ly,my,dy⟩ := rest
  refine ⟨xs.map (List.cons e) ++ ys,?_,by simp [lx,ly],?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (nx.imp (by intro i j d h; exact d (List.cons.inj h).2)),ny,?_⟩
    intro x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨b,hb,v,rfl,_⟩,_⟩ := (my y).mp hy
    exact ne ((List.cons.inj eq).1.symm ▸ hb)
  · intro v
    rw [List.mem_append,List.mem_map,my]
    constructor
    · rintro (⟨u,hu,rfl⟩ | ⟨⟨a,ha,u,rfl,ok⟩,le⟩)
      · obtain ⟨ok,le⟩ := (mx u).mp hu
        exact ⟨⟨e,by simp,u,rfl,ok⟩,by simp [le]⟩
      · exact ⟨⟨a,List.mem_cons_of_mem _ ha,u,rfl,ok⟩,le⟩
    rintro ⟨⟨a,ha,u,rfl,ok⟩,le⟩
    rcases List.mem_cons.mp ha with rfl | m
    · exact Or.inl ⟨u,(mx u).mpr ⟨ok,by simpa using le⟩,rfl⟩
    · exact Or.inr ⟨⟨a,m,u,rfl,ok⟩,le⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      simp [dx u hu]
    · exact dy v h

theorem branch (ne : s ≠ t) (r : Row ars t s k ars c) : Node ars t s (k+1) c := by
  have eq : Starts ars t s ars = Task ars t s := by
    funext w
    apply propext
    cases w with
    | nil => simp [Starts,Task,walk,ne]
    | cons e v =>
      constructor
      · rintro ⟨a,ha,w,eq,⟨hw,good⟩⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨edges_cons.mpr ⟨ha,hw⟩,good⟩
      · rintro ⟨h,hw⟩
        exact ⟨e,(edges_cons.mp h).1,v,rfl,(edges_cons.mp h).2,hw⟩
  unfold Row at r
  rw [eq] at r
  exact r

theorem receipt (good : Valid ars t = true)
    (hit : decide ((∀ e ∈ w, e ∈ ars) ∧ (List.range t.length).map (play w) = t) = true)
    (root : Node ars (goal t) (initial t) w.length c) : Optimum ars t w c := by
  obtain ⟨ws,nd,len,mem,depth⟩ := root
  have iff (v : Word) : v.reverse ∈ ws ↔ Forms ars t v ∧ v.length ≤ w.length := by
    rw [mem,Task,edges_rev,List.length_reverse,Forms]
    by_cases ok : Edges ars v
    · rw [finish good ok]
    · simp [ok]
  have low (v : Word) (hv : Forms ars t v) : w.length ≤ v.length := by
    by_cases le : v.length ≤ w.length
    · have h := depth v.reverse ((iff v).mpr ⟨hv,le⟩)
      rw [List.length_reverse] at h; omega
    · omega
  have found := of_decide_eq_true hit
  refine ⟨found,low,ws.map List.reverse,?_,by simp [len],?_⟩
  · apply List.pairwise_map.mpr
    apply nd.imp
    intro i j h e
    exact h (by simpa using congrArg List.reverse e)
  intro v
  rw [List.mem_map]
  constructor
  · rintro ⟨u,m,rfl⟩
    have m' : u.reverse.reverse ∈ ws := by simpa
    obtain ⟨hv,le⟩ := (iff u.reverse).mp m'
    exact ⟨hv,Nat.le_antisymm le (low _ hv)⟩
  · rintro ⟨hv,eq⟩
    exact ⟨_,(iff v).mpr ⟨hv,Nat.le_of_eq eq⟩,by simp⟩

private theorem mono (s : State) (e : Arc) {i : Nat} (hi : 0 < i)
    (h : i ∈ pull s e) : i ∈ s := by
  by_cases eq : i = s.getD e.2 0
  · rw [List.getD_eq_getElem?_getD] at eq
    by_cases small : e.2 < s.length
    · rw [List.getElem?_eq_getElem small, Option.getD_some] at eq
      rw [eq]; exact List.getElem_mem small
    rw [List.getElem?_eq_none (by omega),Option.getD_none] at eq
    omega
  unfold pull at h
  obtain ⟨j,hj,aj⟩ := List.getElem_of_mem h
  rw [List.getElem_set] at aj
  split at aj
  · exact False.elim (eq aj.symm)
  · rw [← aj]; exact List.getElem_mem _

def Has (s t : State) : Prop := ∀ i ∈ t, 0 < i → i ∈ s

private theorem need (h : walk s w = t) : Has s t := by
  induction w generalizing s with
  | nil => change s = t at h; subst s; exact fun _ m _ => m
  | cons a w ih => exact fun _ m hi => mono s a hi (ih (s:=pull s a) h _ m hi)

theorem dead (i : Nat) (h : decide (i ∈ t ∧ 0 < i ∧ i ∉ s) = true) :
    Node ars t s k 0 := by
  obtain ⟨m,hi,miss⟩ := of_decide_eq_true h
  refine ⟨[],by simp,rfl,?_,by simp⟩
  intro v
  constructor
  · simp
  rintro ⟨⟨_,fin⟩,_⟩
  exact False.elim (miss (need fin i m hi))

def closed (ars : Word) (t : State) (ss : List State) : Bool :=
  decide (initial t ∈ ss ∧ goal t ∉ ss ∧ ∀ s ∈ ss, ∀ e ∈ ars,
    ((∀ i ∈ goal t, 0 < i → i ∈ pull s e) → pull s e ∈ ss))

theorem exclude (good : Valid ars t = true) (ss : List State) (ok : closed ars t ss = true) :
    ¬ ∃ w c, Optimum ars t w c := by
  unfold closed at ok
  obtain ⟨start,miss,step⟩ := of_decide_eq_true ok
  have inv (s : State) (v : Word) (mem : s ∈ ss) (edges : Edges ars v)
      (fin : walk s v = goal t) : False := by
    induction v generalizing s with
    | nil =>
      change s = goal t at fin
      exact miss (fin ▸ mem)
    | cons a v ih =>
      have hit : walk (pull s a) v = goal t := fin
      obtain ⟨here,rest⟩ := edges_cons.mp edges
      exact ih _ (step _ mem _ here (need hit)) rest hit
  rintro ⟨w,_,⟨edges,h⟩,_⟩
  exact inv _ _ start (edges_rev.mpr edges) ((finish good edges).mpr h)

end Census.Directed
