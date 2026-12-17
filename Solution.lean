import Triples

/- Same rules and statements as Challenge.lean, followed by proofs from the archived sources. -/
namespace Paper
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {V : Type}

-- Lines are unordered for play. A list supplies one orientation of each.
abbrev Line (V : Type) := V × V × V
def onLine (l : Line V) (i : V) := i = l.1 ∨ i = l.2.1 ∨ i = l.2.2
def three (l : Line V) := l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2

structure System (V : Type) where
  points : List V
  lines : List (Line V)
  distinct : points.Nodup
  covers : ∀ i, i ∈ points
  large : 7 ≤ points.length
  triples : ∀ l ∈ lines, three l
  linear : ∀ l ∈ lines, ∀ k ∈ lines, ∀ x y, x ≠ y →
    onLine l x → onLine k x → onLine l y → onLine k y → l = k

def containsLine (L : List (Line V)) (S : V → Prop) :=
  ∃ l ∈ L, ∀ i, onLine l i → S i

-- A move (i,j) marks spot j of field i. true denotes X.
structure Board (V : Type) where
  mark : Bool → V → V → Prop
  owner : Bool → V → Prop
  due : Option V

def start : Board V := ⟨fun _ _ _ => False, fun _ _ => False, none⟩

def vacant (s : Board V) (i j : V) := ¬ s.mark true i j ∧ ¬ s.mark false i j
def legal (s : Board V) (m : V × V) :=
  (s.due = none ∨ s.due = some m.1) ∧ vacant s m.1 m.2

def play (L : List (Line V)) (s : Board V) (x : Bool) (m : V × V) : Board V :=
  let marks := fun y i j => s.mark y i j ∨ (y = x ∧ i = m.1 ∧ j = m.2)
  let stillEmpty := fun i j => vacant s i j ∧ ¬ (i = m.1 ∧ j = m.2)
  { mark := marks
    owner := fun y i => s.owner y i ∨
      (y = x ∧ i = m.1 ∧ ¬ s.owner (!y) i ∧ containsLine L (marks y i))
    due := if ∀ j, ¬ stillEmpty m.2 j then none else some m.2 }

-- X needs one winning choice. At an O node every legal reply must work.
-- Requiring a legal move keeps a full drawn board from counting as a win.
def win (L : List (Line V)) : Nat → Bool → Board V → Prop
  | 0, _, s => containsLine L (s.owner true)
  | t+1, x, s => containsLine L (s.owner true) ∨
    (¬ containsLine L (s.owner false) ∧ (∃ m, legal s m) ∧
      if x then ∃ m, legal s m ∧ win L t false (play L s true m)
      else ∀ m, legal s m → win L t true (play L s false m))

def exactTime (L : List (Line V)) (t : Nat) :=
  win L t true start ∧ ∀ k, k < t → ¬ win L k true start

def opens (L : List (Line V)) (t : Nat) (m : V × V) :=
  0 < t ∧ win L (t-1) false (play L start true m)

abbrev ordinary : List (Line (Fin 9)) :=
  [(0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6)]

def count (B : System V) (S : V → Prop) :=
  (B.points.map (fun i => if S i then 1 else 0 : V → Nat)).sum

def independent (B : System V) (S : V → Prop) :=
  ∀ l ∈ B.lines, ¬ ∀ i, onLine l i → S i

def alpha (B : System V) (m : Nat) :=
  (∃ S, independent B S ∧ count B S = m) ∧
  ∀ S, independent B S → count B S ≤ m

def lineThrough (B : System V) (a b d : V) :=
  a ≠ b ∧ d ≠ a ∧ d ≠ b ∧ ∃ l ∈ B.lines, onLine l a ∧ onLine l b ∧ onLine l d

def universal (B : System V) (a : V) := ∀ b, a ≠ b → ∃ d, lineThrough B a b d
def uncovered (B : System V) :=
  ∀ a b : V, a ≠ b → containsLine B.lines (fun i => i ≠ a ∧ i ≠ b)

-- A split pair through a has b outside the set and d inside it.
def splits (B : System V) (a : V) (T : V → Prop) :=
  independent B T ∧ ¬ T a ∧ ∃ b d, lineThrough B a b d ∧ ¬ T b ∧ T d
def beta (B : System V) (a : V) (h : Nat) :=
  (∃ T, splits B a T ∧ count B T = h) ∧
  ∀ T, splits B a T → count B T ≤ h

def time (n h : Nat) := 4*n - 3 + 2*h

def transitive (B : System V) :=
  ∀ x y, ∃ f : V → V, (Function.Injective f ∧
    ∀ a b c, lineThrough B a b c → lineThrough B (f a) (f b) (f c)) ∧ f x = y


-- This direction need not import the compiled challenge. It can be built first or last.
@[instance_reducible] def table (B : System V) : Triples.Table V where
  points := B.points
  nodup := B.distinct
  mem := B.covers
  extra := B.points.length - 7
  order := (Nat.sub_add_cancel B.large).symm
  lines := B.lines
  three := B.triples
  unique := B.linear

def position (s : Board V) : Triples.Position V := ⟨s.mark, s.owner, s.due⟩

section Transfer
variable [Triples.Table V]
local notation "L" => (Triples.Table.lines (V:=V))

theorem sameWin (t : Nat) (x : Bool) (s : Board V) :
    win L t x s ↔ Triples.Force t x (position s) := by
  induction t generalizing x s with
  | zero => rw [win, Triples.Force]; exact Iff.rfl
  | succ n ih =>
    rw [win, Triples.Force]
    cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, ih] <;> exact Iff.rfl

theorem sameExact (t : Nat) : exactTime L t ↔ Triples.Exact V t := by
  unfold exactTime Triples.Exact
  simp only [sameWin]
  exact Iff.rfl

theorem sameOpen (t : Nat) (m : V × V) :
    opens L t m ↔ 0 < t ∧ Triples.first t m := by
  unfold opens Triples.first
  rw [sameWin]
  exact Iff.rfl

def systemOf (V : Type) [Triples.Table V] : System V where
  points := Triples.Table.points
  lines := Triples.Table.lines
  distinct := Triples.Table.nodup
  covers := Triples.Table.mem
  large := by rw [Triples.Table.order]; omega
  triples := Triples.Table.three
  linear := Triples.Table.unique

theorem splitBound (a : V) (h : Nat) :
    Triples.SplitsAt a h ↔
      ∃ T, splits (systemOf V) a T ∧ h ≤ count (systemOf V) T := by
  constructor
  · rintro ⟨b,d,line,T,avoid,inside,num,ok⟩
    exact ⟨T,⟨ok,fun ha => (avoid a ha).1 rfl,b,d,line,fun hb => (avoid b hb).2 rfl,inside⟩,num⟩
  rintro ⟨T,⟨ok,na,b,d,line,nb,inside⟩,num⟩
  exact ⟨b,d,line,T,fun i hi => ⟨fun e => na (e ▸ hi),fun e => nb (e ▸ hi)⟩,inside,num,ok⟩

theorem betaIndex {m : Nat} (I : Triples.Independence V m) (a : V)
    (full : Triples.Universal a) :
    beta (systemOf V) a (Triples.localIndex a m) := by
  obtain ⟨yes,no⟩ := Triples.local_max I full
  have limit : ∀ T, splits (systemOf V) a T →
      count (systemOf V) T ≤ Triples.localIndex a m :=
    fun T ht => Nat.le_of_not_gt fun hi => no ((splitBound _ _).mpr ⟨T,ht,hi⟩)
  obtain ⟨T,ok,le⟩ := (splitBound _ _).mp yes
  exact ⟨⟨T,ok,Nat.le_antisymm (limit T ok) le⟩,limit⟩

theorem deadline_pos (h : Nat) : 0 < Triples.deadline V h := by
  unfold Triples.deadline
  rw [Triples.Table.order]
  omega

end Transfer

theorem uniqueBeta {B : System V} {a : V} {h k : Nat}
    (p : beta B a h) (q : beta B a k) : h = k := by
  obtain ⟨⟨S,hS,rfl⟩,s⟩ := p
  obtain ⟨⟨T,hT,rfl⟩,t⟩ := q
  exact Nat.le_antisymm (t S hS) (s T hT)

/-- Theorem 1. The quantifier covers all 81 physical first moves. -/
theorem usual : exactTime ordinary 43 ∧
    ∀ m : Fin 9 × Fin 9, opens ordinary 45 m ↔ m = (4,4) := by
  letI : Triples.Table (Fin 9) := Triples.Nine.table
  refine ⟨(sameExact (V:=Fin 9) 43).mpr Triples.Nine.nine.1, fun m => ?_⟩
  exact (sameOpen (V:=Fin 9) 45 m).trans
    ((and_iff_right (by decide : 0 < 45)).trans (Triples.Nine.by45 m))

/-- Theorem 2(1), including systems with no universal point. -/
theorem cutoff (B : System V) (u : uncovered B) (x y : V) :
    opens B.lines (6*B.points.length - 9) (x,y) ↔ x = y ∧ universal B x := by
  letI := table B
  have size := B.large
  let h := B.points.length - 3
  have eq : 6*B.points.length-9 = Triples.deadline V h := by
    change 6*B.points.length-9 = 4*B.points.length-3+2*(B.points.length-3)
    omega
  rw [eq]
  refine (sameOpen (V:=V) _ _).trans ((and_iff_right (deadline_pos (V:=V) h)).trans ?_)
  refine (Triples.first_iff (h:=h) (Sq:=V) u (Nat.le_refl _) x y).trans ?_
  refine ⟨fun z => ⟨z.1,z.2.1⟩, ?_⟩
  rintro ⟨xy,univ⟩
  refine ⟨xy,univ,?_⟩
  rintro ⟨b,w⟩
  have bound := w.bound (u x b w.choose_spec.1.1)
  change B.points.length - 3 + 1 ≤ B.points.length - 7 + 4 at bound
  omega

/-- Theorem 2(2) and the two possibilities for beta. -/
theorem fixed (B : System V) (u : uncovered B) (a : V) (full : universal B a) :
    ∃ m h : Nat, alpha B m ∧ beta B a h ∧ (h = m-1 ∨ h = m) ∧
      ∀ t, opens B.lines t (a,a) ↔ time B.points.length h ≤ t := by
  letI := table B
  obtain ⟨m,I⟩ := Triples.independence_exists (Sq:=V)
  refine ⟨m,Triples.localIndex a m,I,betaIndex I a full,?_,?_⟩
  · unfold Triples.localIndex
    split <;> simp
  intro t
  refine (sameOpen (V:=V) _ _).trans ?_
  have eq := Triples.fixed_double I u (a:=a) full t
  exact ⟨fun z => eq.mp z.2, fun le => ⟨Nat.lt_of_lt_of_le (deadline_pos (V:=V) _) le,eq.mpr le⟩⟩

/-- Theorem 2(3). The minimum h is attained and no universal point has smaller beta. -/
theorem minimum (B : System V) (u : uncovered B) (existsPoint : ∃ a, universal B a) :
    ∃ h, (∃ a, universal B a ∧ beta B a h) ∧
      (∀ a j, universal B a → beta B a j → h ≤ j) ∧
      exactTime B.lines (time B.points.length h) ∧
      ∀ x y, opens B.lines (time B.points.length h) (x,y) ↔
        x = y ∧ universal B x ∧ beta B x h := by
  letI := table B
  obtain ⟨p,hp⟩ := existsPoint
  obtain ⟨m,I,exactly,best⟩ := Triples.classification (Sq:=V) (p:=p) u hp
  let h := Triples.index V m
  have low : ∀ a : V, Triples.Universal a → h ≤ Triples.localIndex a m := by
    intro a ua
    unfold h Triples.index Triples.localIndex
    by_cases ok : Triples.AllSplit V m
    · simp [ok,ok a ua]
    simp only [ite_eq_right ok]
    split <;> omega
  refine ⟨h,?_,?_,(sameExact (V:=V) _).mpr exactly,?_⟩
  · by_cases ok : Triples.AllSplit V m
    · have eq : Triples.localIndex p m = h := by
        simp [h, Triples.index,Triples.localIndex,ok,ok p hp]
      exact ⟨p,hp,eq ▸ betaIndex I p hp⟩
    obtain ⟨a,ua,no⟩ := Triples.split_witness ok
    have eq : Triples.localIndex a m = h := by
      simp [h,Triples.index,Triples.localIndex,ok,no]
    exact ⟨a,ua,eq ▸ betaIndex I a ua⟩
  · intro a j ua bj
    exact (uniqueBeta (betaIndex I a ua) bj) ▸ low a ua
  intro x y
  refine (sameOpen (V:=V) _ _).trans ((and_iff_right (deadline_pos (V:=V) h)).trans ?_)
  refine (best x y).trans ⟨?_,?_⟩
  · rintro ⟨e,ux,v⟩
    change Triples.localIndex x m = h at v
    exact ⟨e,ux,v ▸ betaIndex I x ux⟩
  rintro ⟨e,ux,v⟩
  exact ⟨e,ux,uniqueBeta (betaIndex I x ux) v⟩

/-- Theorem 7. Point-transitive Steiner systems. -/
theorem symmetric (B : System V) (all : ∀ a, universal B a)
    (sym : transitive B) (m : Nat) (I : alpha B m) :
    let t := time B.points.length (min m ((B.points.length - 1)/2))
    exactTime B.lines t ∧ ∀ x y, opens B.lines t (x,y) ↔ x = y := by
  letI := table B
  obtain ⟨ex,op⟩ := Triples.design (Sq:=V) (m:=m) all sym I
  refine ⟨(sameExact (V:=V) _).mpr ex, fun x y => ?_⟩
  exact (sameOpen (V:=V) _ (x,y)).trans
    ((and_iff_right (deadline_pos (V:=V) (Triples.threshold V m))).trans (op (x,y)))

end
end Paper
