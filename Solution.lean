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

-- Two coordinatisations of the finite geometries in Section 7.
abbrev Affine (k : Nat) := Fin (k+2) → Fin 3
abbrev Projective (k : Nat) := {x : Fin (k+3) → Bool // x ≠ fun _ => false}
def cap {k : Nat} (S : Affine k → Prop) :=
  ∀ x y z, S x → S y → S z → (∀ i, x i + y i + z i = 0) → x = y

-- Routing without field wins. A player spends one directed arc per move.
abbrev Arcs (V : Type) := V → V → Prop
def removeArc (e : Arcs V) (i j : V) : Arcs V :=
  fun a b => e a b ∧ ¬ (a = i ∧ b = j)
def live (e : Arcs V) (i : V) := ∃ j, e i j
def mayStart (e : Arcs V) (d : Option V) (i : V) :=
  d = none ∨ d = some i ∨ ∃ j, d = some j ∧ ¬ live e j

-- nextX n ... A says O can ensure the next n X sources exist and satisfy A.
def nextX : Nat → Arcs V → Option V → (List V → Prop) → Prop
  | 0, _, _, A => A []
  | n+1, e, d, A =>
    (∃ i j, mayStart e d i ∧ e i j) ∧
    ∀ i j, mayStart e d i → e i j →
      (n = 0 ∧ A [i]) ∨
      ∃ q r, mayStart (removeArc e i j) (some j) q ∧ removeArc e i j q r ∧
        nextX n (removeArc (removeArc e i j) q r) (some r) (fun l => A (i::l))

def nextO (n : Nat) (e : Arcs V) (d : Option V) (A : List V → Prop) :=
  (n = 0 ∧ A []) ∨
  ∃ i j, mayStart e d i ∧ e i j ∧ nextX n (removeArc e i j) (some j) A

def inside (G l : List V) := l.Nodup ∧ ∀ i ∈ l, i ∈ G
def selected (P : V → Prop) (l : List V) := l.filter (fun i => decide (P i))
def once (p : V) (G l : List V) := inside G (selected (fun i => i ≠ p) l)

-- Graph input for the two reductions. The last field says no single
-- vertex meets all edges. A graph containing a triangle has this property.
structure Graph (V E : Type) where
  vertices : List V
  edges : List E
  ndV : vertices.Nodup
  ndE : edges.Nodup
  allV : ∀ v, v ∈ vertices
  allE : ∀ e, e ∈ edges
  enough : 3 ≤ vertices.length
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e
  simple : ∀ e f, (left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f) → e = f
  apart : ∀ v, ∃ e, v ≠ left e ∧ v ≠ right e

variable {E : Type}
def order (G : Graph V E) := G.vertices.length + G.edges.length
def subcubic (G : Graph V E) :=
  ∀ v : V, (G.edges.filter (fun e => decide (v = G.left e ∨ v = G.right e))).length ≤ 3
def covers (G : Graph V E) (C : List V) :=
  ∀ e, G.left e ∈ C ∨ G.right e ∈ C
def minCover (G : Graph V E) (t : Nat) :=
  (∃ C, covers G C ∧ C.length = t) ∧ ∀ C, covers G C → t ≤ C.length
def inSome (G : Graph V E) (t : Nat) (v : V) :=
  ∃ C, covers G C ∧ C.length = t ∧ v ∈ C

def valency (B : System V) (p : V) :=
  (B.lines.filter (fun l => decide (onLine l p))).length
def hits (B : System V) (C : V → Prop) :=
  ∀ l ∈ B.lines, ∃ i, onLine l i ∧ C i
def transversalNumber (B : System V) (k : Nat) :=
  (∃ C, hits B C ∧ count B C = k) ∧ ∀ C, hits B C → k ≤ count B C

def near (target estimate : Nat) :=
  999999 * target ≤ 1000000 * estimate ∧ 1000000 * estimate ≤ 1000001 * target

-- Counts of visits are counts of X's sources. The list order is chronological.
def visitsOf : List V → V → Nat
  | [], _ => 0
  | i::L, x => visitsOf L x + (if x = i then 1 else 0)

-- In the low-degree case a matching pairs inner lines sharing an allowed point.
def inner (B : System V) (a b : V) :=
  B.lines.filter (fun l => decide (∀ x, onLine l x → x ≠ a ∧ x ≠ b))

inductive Pairing (d : V) : List (Line V) → Nat → Prop
  | nil : Pairing d [] 0
  | single {L k} (x) : Pairing d L k → Pairing d (x::L) k
  | pair {L k x y p} : (onLine x p ∧ p ≠ d) → (onLine y p ∧ p ≠ d) →
      Pairing d L k → Pairing d (x::y::L) (k+1)
  | reorder {A B : List (Line V)} {k} : A.Perm B → Pairing d A k → Pairing d B k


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

theorem openCorrect (t : Nat) (m : V × V) :
    opens L t m ↔ Triples.first t m := by
  rw [sameOpen]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  cases t with
  | succ k => exact Nat.succ_pos k
  | zero =>
    change Triples.Force 0 false (Triples.empty.play true m) at h
    rw [Triples.Force] at h
    obtain ⟨l,hl,won⟩ := h
    have one : ∀ i, Triples.touches l i → i=m.1 := by
      intro i hi
      rcases won i hi with impossible | claim
      · exact False.elim impossible
      · exact claim.2.1
    exact False.elim ((Triples.Table.three l hl).1
      ((one _ (.inl rfl)).trans (one _ (.inr (.inl rfl))).symm))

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

open scoped Triples.Quasigroup Triples.Switch Triples.Ternary Triples.Binary Triples.Twist


theorem sameX (n : Nat) (e : Arcs V) (d : Option V) (A : List V → Prop) :
    nextX n e d A ↔ VisitControl.Keep n e d A := by
  induction n generalizing e d A with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [nextX,VisitControl.Keep]
    simp only [ih]
    exact Iff.rfl

theorem sameO (n : Nat) (e : Arcs V) (d : Option V) (A : List V → Prop) :
    nextO n e d A ↔ VisitControl.Send n e d A := by
  unfold nextO VisitControl.Send
  simp only [sameX]
  exact Iff.rfl

def graph (G : Graph V E) : Triples.Cone.Graph V E :=
  ⟨G.vertices,G.edges,G.ndV,G.ndE,G.allV,G.allE,G.enough,G.left,G.right,
    G.loopless,G.simple,G.apart⟩

open Triples.Quasigroup Triples.Twist Triples.Packing


theorem balance (P Q : V → Prop) (L : List V) :
    (VisitControl.select P L).length + (VisitControl.select Q L).length +
      (VisitControl.select (fun i => ¬ P i ∧ ¬ Q i) L).length =
    L.length + (VisitControl.select (fun i => P i ∧ Q i) L).length := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    by_cases a : P i <;> by_cases b : Q i <;>
      simp [VisitControl.select_cons,a,b] <;> omega

theorem packing (d : V) (L : List (Line V)) (k : Nat) :
    Pairing d L k ↔ Triples.Matching.Pack (Triples.Matching.allowed d) L k := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | single x _ ih => exact .single x ih
    | pair a b _ ih => exact .pair a b ih
    | reorder perm _ ih => exact .reorder perm ih
  intro h
  induction h with
  | nil => exact .nil
  | single x _ ih => exact .single x ih
  | pair a b _ ih => exact .pair a b ih
  | reorder perm _ ih => exact .reorder perm ih


-- A finite supply of moves converts the dual stopping game in Bonus.lean
-- to the list-of-visits statement in the paper.
section Duration
variable [Triples.Table V]
open Triples

def mass (e : Arcs V) := tally (fun i => size (e i))

theorem dropMass (e : Arcs V) (i j : V) :
    mass e ≤ mass (erase e i j) + 1 := by
  have h : ∀ x, size (e x) ≤ size (erase e i j x) + bit (x=i) := by
    intro x
    by_cases eq : x=i
    · subst x
      rw [bit_true rfl]
      exact Nat.le_trans (drop_le (e i) j) (Nat.add_le_add_right
        (size_mono fun _ h => ⟨h.1,fun p => h.2 p.2⟩) _)
    exact Nat.le_trans (size_mono (S:=e x) (T:=erase e i j x)
      fun _ h => ⟨h,fun p => eq p.1⟩) (Nat.le_add_right _ _)
  exact Nat.le_trans (tally_le h) (by rw [tally_plus,bit_unit]; exact Nat.le_refl _)

theorem cliqueMass (e : Arcs V) (Z : V → Prop)
    (cl : ∀ i j, Z i → Z j → e i j) : size Z * size Z ≤ mass e := by
  have scale (L : List V) :
      (L.map (fun i => bit (Z i))).sum * size Z =
      (L.map (fun i => bit (Z i) * size Z)).sum := by
    induction L with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]
  refine Nat.le_trans (Nat.le_of_eq (scale (Table.points (V:=V)))) (tally_le ?_)
  intro i
  by_cases z : Z i
  · rw [bit_true z,Nat.one_mul]
    exact size_mono (fun j h => cl i j z h)
  rw [bit_false z,Nat.zero_mul]
  exact Nat.zero_le _

theorem moveExists (e : Arcs V) (d : Option V) (pos : 0 < mass e) :
    ∃ i j, mayStart e d i ∧ e i j := by
  have any : ∃ i j, e i j := by
    apply Classical.byContradiction
    intro no
    have h : ∀ i, size (e i) ≤ bit False := by
      intro i
      rw [size_zero (fun j h => no ⟨i,j,h⟩)]
      exact Nat.zero_le _
    exact (Nat.not_le_of_gt pos) (Nat.le_trans (tally_le h) (Nat.le_of_eq (size_none (Sq:=V))))
  obtain ⟨a,b,ab⟩ := any
  cases d with
  | none => exact ⟨a,b,.inl rfl,ab⟩
  | some i =>
    by_cases l : live e i
    · obtain ⟨j,h⟩ := l
      exact ⟨i,j,.inr (.inl rfl),h⟩
    exact ⟨a,b,.inr (.inr ⟨i,rfl,l⟩),ab⟩

def normal (e : Arcs V) : Option V → Option V
  | none => none
  | some i => aim e i

theorem mayEq (e : Arcs V) (d : Option V) (i : V) :
    mayStart e d i ↔ allows (normal e d) i := by
  cases d with
  | none => simp [mayStart,normal]
  | some j =>
    by_cases h : live e j
    · have hn : ¬ emptyRow e j := fun z => h.elim (fun k hk => z k hk)
      simp [mayStart,h,normal,aim,hn]
    have he : emptyRow e j := fun k hk => h ⟨k,hk⟩
    simp [mayStart,h,normal,aim,he]

theorem counterRace (n : Nat) (e : Arcs V) (d : Option V) (P : (V → Nat) → Prop)
    (room : 2*n ≤ mass e)
    (bad : ¬ nextX n e d (fun l => P (visitsOf l))) :
    Race n e (normal e d) (fun v => ¬ P v) := by
  induction n generalizing e d P with
  | zero => exact bad
  | succ n ih =>
    rw [nextX] at bad
    have fail := fun h => bad ⟨moveExists e d (by omega),h⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp fail
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
    obtain ⟨may,z⟩ := Classical.not_imp.mp hj
    obtain ⟨arc,no⟩ := Classical.not_imp.mp z
    rw [Race]
    refine .inr ⟨i,j,(mayEq _ _ _).mp may,arc,?_,?_⟩
    · intro zero yes
      exact no (.inl ⟨zero,yes⟩)
    intro q r free next
    have rest := dropMass e i j
    have rest' := dropMass (erase e i j) q r
    refine ih (erase (erase e i j) q r) (some r) (fun v => P (add i v)) (by omega) ?_
    intro go
    exact no (.inr ⟨q,r,(mayEq _ (some j) q).mpr free,next,go⟩)
end Duration

/-- The numerical inputs used in Section 2 to deduce Theorem 1. -/
theorem centralCounts :
    ∃ B : System (Fin 9), B.lines = ordinary ∧ B.points.length = 9 ∧ uncovered B ∧
      (∀ a, universal B a ↔ a = 4) ∧ alpha B 6 ∧ beta B 4 5 := by
  letI : Triples.Table (Fin 9) := Triples.Nine.table
  let B := systemOf (Fin 9)
  have unc : Triples.Uncovered (Fin 9) := by
    change ∀ a b : Fin 9, a≠b → ∃ l ∈ ordinary, ∀ i, onLine l i → i≠a ∧ i≠b
    unfold onLine
    decide +kernel
  have center : Triples.Universal (4 : Fin 9) :=
    Triples.universal_of_attack Triples.Nine.threat
  have alone : ∀ a : Fin 9, Triples.Universal a ↔ a = 4 := by
    intro a
    exact ⟨Triples.Nine.centre a,fun h => h.symm ▸ center⟩
  have ind : Triples.Independence (Fin 9) 6 := by
    let S := fun i : Fin 9 => i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 8
    have ok : Triples.noLine S := by
      change ∀ l ∈ ordinary, ¬∀ i, onLine l i → S i
      unfold onLine S
      decide +kernel
    have size : Triples.size S = 6 := by
      change (([0,1,2,3,4,5,6,7,8] : List (Fin 9)).map (fun i => Triples.bit (S i))).sum = 6
      simp [S,Triples.bit]
    obtain ⟨m,I⟩ := Triples.independence_exists (Sq:=Fin 9)
    have le := (Triples.uncovered_iff I).mp unc
    change m ≤ 6 at le
    exact ⟨⟨S,ok,size⟩,fun T hT => Nat.le_trans (I.2 T hT) le⟩
  have limit : ∀ T, splits B 4 T → count B T ≤ 5 := by
    rintro T ⟨ok,na,b,d,line,nb,td⟩
    obtain ⟨j,ln,strong⟩ := Triples.Nine.threat b line.1
    have eq : j=d := Triples.small_iff.mp (Triples.one_third (4 : Fin 9) b) _ _ ln line
    exact strong T (fun i hi => ⟨fun e => na (e ▸ hi),fun e => nb (e ▸ hi)⟩) (eq.symm ▸ td) ok
  obtain ⟨b,_,_,w⟩ := Triples.Nine.defence 4 center
  obtain ⟨T,ok,num⟩ := (splitBound (4 : Fin 9) 5).mp ⟨b,w⟩
  exact ⟨B,rfl,rfl,unc,alone,ind,⟨T,ok,Nat.le_antisymm (limit T ok) num⟩,limit⟩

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

/-- Lemma 3. The first visit can be prescribed in G or left to O. -/
theorem distinctVisits (e : Arcs V) (G : List V) (nd : G.Nodup)
    (reach : ∀ i g, live e i → g ∈ G → e i g)
    (fresh : ∀ g ∈ G, e g g ∧ ∃ j, j ≠ g ∧ e g j) :
    (∀ d, nextO G.length e d (inside G)) ∧
    (∀ p ∈ G, nextX G.length e (some p) (inside G)) := by
  let T := fun i => i ∈ G
  have sup : VisitControl.Supply e T none := ⟨fresh,fun i g h a _ => reach i g h a⟩
  have num : VisitControl.Many G.length T := ⟨G,nd,Nat.le_refl _,fun _ h => h⟩
  refine ⟨fun d => (sameO _ _ _ _).mpr (VisitControl.scatter sup num d),?_⟩
  intro p hp
  have pos := List.length_pos_of_mem hp
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hk] at num ⊢
  exact (sameX _ _ _ _).mpr (VisitControl.scatter_first sup num hp)

/-- Theorem 4. R enumerates the nonloop exits of p and G the single-visit targets. -/
theorem visits (e : Arcs V) (p : V) (R G : List V) (loop : e p p)
    (exits : ∀ q, (e p q ∧ q ≠ p) ↔ q ∈ R)
    (rdis : R.Nodup) (pos : 0 < R.length) (back : ∀ q ∈ R, e q p)
    (gdis : G.Nodup) (out : p ∉ G) (loops : ∀ g ∈ G, e g g)
    (reach : ∀ i g, i ≠ p → live e i → g ∈ G → e i g) :
    (∀ n, nextO n e none (once p G) ↔ n ≤ R.length + G.length) ∧
    (∀ n d, nextO n e d (once p G) → n ≤ R.length + G.length) := by
  have fan : VisitControl.Fan (VisitControl.useArc e p p) p R :=
    ⟨rdis,fun h => ((exits p).mpr h).2 rfl,fun q => by
      simpa [VisitControl.useArc] using exits q,
      fun q h => ⟨back q h,fun z => ((exits q).mpr h).2 z.1⟩⟩
  have res : VisitControl.Reserve e p (fun i => i ∈ G) := ⟨out,loops,reach⟩
  refine ⟨fun n => (sameO _ _ _ _).trans
    (VisitControl.visit_iff loop fan pos res gdis (fun _ => Iff.rfl)),?_⟩
  intro n d ok
  exact (VisitControl.visit_bound loop fan pos res gdis (fun _ => Iff.rfl)).2 n d
    ((sameO _ _ _ _).mp ok)

/-- Lemma 5. W lists the clique except for p. Count every spare vertex. -/
theorem surplus (e : Arcs V) (p b c : V) (W : List V)
    (nd : (b::c::p::W).Nodup) (large : 1 ≤ W.length)
    (symm : ∀ i j, e i j ↔ e j i)
    (clique : ∀ i ∈ p::W, ∀ j ∈ p::W, e i j)
    (closed : ∀ i j, e i j → i ∈ b::c::p::W) :
    let s := (selected (e b) (p::W)).length
    let t := (selected (e c) (p::W)).length
    let spare := (selected (fun i => ¬ e b i ∧ ¬ e c i) W).length
    ∀ n, nextO n e none (fun l =>
      let rest := selected (fun i => i ≠ p) l
      rest.Nodup ∧ ∀ i ∈ rest, i ∈ W ∧ e b i ∧ e c i) ↔ n ≤ s+t+spare := by
  have layout : VisitControl.Layout e p b c W := ⟨nd,large,symm,clique,closed⟩
  have all : VisitControl.select (e p) W = W := by
    apply List.filter_eq_self.mpr
    intro i mem
    exact decide_eq_true (clique p (by simp) i (by simp [mem]))
  have eq : VisitControl.cap e p b c W =
      VisitControl.degree e b (p::W) + VisitControl.degree e c (p::W) +
        (VisitControl.select (fun i => ¬ e b i ∧ ¬ e c i) W).length := by
    have h := balance (e b) (e c) W
    have sb := symm b p
    have sc := symm c p
    unfold VisitControl.cap VisitControl.degree
    by_cases x : e p b <;> by_cases y : e p c <;>
      simp only [VisitControl.select_cons, all, sb, sc, x, y, ite_true, ite_false, List.length_cons] <;> omega
  intro s t spare n
  have result := VisitControl.capacity (n:=n) layout
  rw [eq] at result
  exact (sameO _ _ _ _).trans result

theorem extraTable (B : System V) (e : Arcs V) (Z : V → Prop)
    (wide : 3 ≤ count B Z) (cl : ∀ i j, Z i → Z j → e i j)
    (symm : ∀ i j, e i j ↔ e j i) (external : ∀ y x, ¬ Z y → e y x → Z x)
    (single : ∀ y x z w, ¬ Z y → e y x → ¬ Z z → e z w → y = z ∧ x = w) :
    nextX (count B Z + 1) e none
      (fun l => ∃ p : V, ∀ x, visitsOf l x ≤ 1 + (if x = p then 1 else 0)) := by
  letI := table B
  have pool : Triples.Pool e Z Z := ⟨wide,fun _ h => h,cl,cl⟩
  have pend : Triples.Pendant e Z := by
    intro y x ny yx
    exact ⟨fun r ry => (single y r y x ny ((symm r y).mp ry) ny yx).2,
      fun z w nz zw => single z w y x nz zw ny yx⟩
  let m := Triples.size Z
  have room : 2*(m+1) ≤ mass e := by
    have big : 3 ≤ m := wide
    have p : 3*m ≤ m*m := Nat.mul_le_mul_right m big
    exact Nat.le_trans (by omega : 2*(m+1) ≤ m*m) (cliqueMass e Z cl)
  let P := fun v : V → Nat => ∃ p : V, ∀ x, v x ≤ 1 + Triples.bit (x=p)
  apply Classical.byContradiction
  intro no
  have race := counterRace (m+1) e none P room no
  obtain ⟨v,bad,ok⟩ := Triples.bonus_clique pool pend external (Nat.le_refl (m+1)) _ race
  exact bad ok

-- Only endpoints of arcs can affect routing. Embed that finite support
-- in a table, leave all padding isolated, and pull the strategy back.
section Relabel
variable {W : Type} (f : V → W)

def faithful (e : Arcs V) := ∀ i j, e i j →
  (∀ x, f i = f x → i = x) ∧ (∀ x, f j = f x → j = x)

def imageE (e : Arcs V) : Arcs W :=
  fun u v => ∃ i j, e i j ∧ f i = u ∧ f j = v

theorem restrictE (e : Arcs V) (h : faithful f e) (i j : V) :
    faithful f (removeArc e i j) ∧
    imageE f (removeArc e i j) = removeArc (imageE f e) (f i) (f j) := by
  refine ⟨fun x y r => h x y r.1,?_⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨a,b,⟨ab,other⟩,rfl,rfl⟩
    exact ⟨⟨a,b,ab,rfl,rfl⟩,fun eq => other ⟨(h a b ab).1 i eq.1,(h a b ab).2 j eq.2⟩⟩
  rintro ⟨⟨a,b,ab,rfl,rfl⟩,other⟩
  exact ⟨a,b,⟨ab,fun eq => other ⟨congrArg f eq.1,congrArg f eq.2⟩⟩,rfl,rfl⟩

theorem allowedE (e : Arcs V) (h : faithful f e) (d : Option V) (i j : V) (ij : e i j) :
    mayStart (imageE f e) (d.map f) (f i) ↔ mayStart e d i := by
  cases d with
  | none => simp [mayStart]
  | some a =>
    have act : live (imageE f e) (f a) ↔ live e a := by
      constructor
      · rintro ⟨_,x,y,xy,xa,_⟩
        exact ⟨y,(h x y xy).1 a xa ▸ xy⟩
      rintro ⟨b,ab⟩
      exact ⟨f b,a,b,ab,rfl,rfl⟩
    have eq : f a = f i ↔ a=i :=
      ⟨fun z => ((h i j ij).1 a z.symm).symm,congrArg f⟩
    simp [mayStart,eq,act]

theorem pullVisits (n : Nat) (e : Arcs V) (ok : faithful f e) (d : Option V)
    (A : List W → Prop) (B : List V → Prop)
    (pull : ∀ l, (∀ x ∈ l, ∀ y, f x = f y → x=y) → A (l.map f) → B l)
    (won : nextX n (imageE f e) (d.map f) A) : nextX n e d B := by
  induction n generalizing e d A B with
  | zero => exact pull [] (by simp) won
  | succ n ih =>
    rw [nextX] at won ⊢
    refine ⟨?_,?_⟩
    · obtain ⟨_,_,may,x,y,xy,rfl,rfl⟩ := won.1
      exact ⟨x,y,(allowedE f e ok d x y xy).mp may,xy⟩
    intro i j may ij
    have step := won.2 _ _ ((allowedE f e ok d i j ij).mpr may) ⟨i,j,ij,rfl,rfl⟩
    obtain ⟨ok',erase⟩ := restrictE f e ok i j
    rw [←erase] at step
    rcases step with ⟨zero,done⟩|⟨_,_,free,⟨x,y,arc,rfl,rfl⟩,rest⟩
    · exact .inl ⟨zero,pull [i] (by simpa using (ok i j ij).1) done⟩
    have mv := (allowedE f _ ok' (some j) x y arc).mp free
    obtain ⟨ok'',erase'⟩ := restrictE f _ ok' x y
    rw [←erase'] at rest
    refine .inr ⟨x,y,mv,arc,ih _ ok'' (some y) (fun t => A (f i::t)) _ ?_ rest⟩
    intro l good yes
    refine pull (i::l) ?_ yes
    intro z mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact (ok _ j ij).1
    exact good z m
end Relabel

/-- Lemma 6. The ambient vertex type need not be finite. Outside Z
there is at most one pendant pair. Visits include the last X move. -/
theorem extra (e : Arcs V) (Z : List V) (nd : Z.Nodup)
    (wide : 3 ≤ Z.length) (cl : ∀ i j, i ∈ Z → j ∈ Z → e i j)
    (symm : ∀ i j, e i j ↔ e j i) (external : ∀ y x, y ∉ Z → e y x → x ∈ Z)
    (single : ∀ y x z w, y ∉ Z → e y x → z ∉ Z → e z w → y = z ∧ x = w) :
    nextX (Z.length + 1) e none
      (fun l => ∃ p : V, ∀ x, visitsOf l x ≤ 1 + (if x = p then 1 else 0)) := by
  obtain ⟨L,clean,sub,active⟩ : ∃ L : List V, L.Nodup ∧ Z ⊆ L ∧ ∀ x y, e x y → x ∈ L := by
    by_cases h : ∃ x y, x ∉ Z ∧ e x y
    · obtain ⟨x,y,nx,xy⟩ := h
      refine ⟨x::Z,List.nodup_cons.mpr ⟨nx,nd⟩,fun _ m => List.mem_cons_of_mem _ m,?_⟩
      intro a b ab
      by_cases m : a ∈ Z
      · exact List.mem_cons_of_mem _ m
      exact List.mem_cons.mpr (.inl (single a b x y m ab nx xy).1)
    exact ⟨Z,nd,fun _ m => m,fun a b ab =>
      Classical.byContradiction fun na => h ⟨a,b,na,ab⟩⟩
  let W := Sum {x : V // x ∈ L} (Fin 7)
  let f : V → W := fun x => if h : x ∈ L then .inl ⟨x,h⟩ else .inr 0
  have ident (x : V) (hx : x ∈ L) (y : V) (eq : f x = f y) : x=y := by
    by_cases hy : y ∈ L
    · have same : (⟨x,hx⟩ : {i // i ∈ L}) = ⟨y,hy⟩ :=
        Sum.inl.inj (α:={i // i ∈ L}) (β:=Fin 7) (by simpa only [f,dite_eq_left hx,dite_eq_left hy] using eq)
      exact congrArg Subtype.val same
    simp [f,hx,hy] at eq
  have inj : faithful f e :=
    fun x y xy => ⟨ident x (active x y xy),ident y (active y x ((symm x y).mp xy))⟩
  have lifted (A : List V) (d : A.Nodup) (s : A ⊆ L) : (A.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hx _ ne eq => ne (ident _ (s hx) _ eq)) d
  let places := L.map f ++ (List.finRange 7).map (Sum.inr : Fin 7 → W)
  have clean' : places.Nodup := by
    refine List.nodup_append.mpr ⟨lifted L clean (fun _ h => h),?_,?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne eq => ne (Sum.inr.inj eq)) (List.nodup_finRange 7)
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simp [f,hx]
  have covers' : ∀ u, u ∈ places := by
    rintro (⟨x,hx⟩|i)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx,by simp [f,hx]⟩))
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  let B : System W := ⟨places,[],clean',covers',by simp [places],by simp,by simp⟩
  let T := fun x => x ∈ Z.map f
  have mem (x : V) : T (f x) ↔ x ∈ Z := by
    constructor
    · intro a
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp a
      exact ident y (sub hy) x eq ▸ hy
    exact fun h => List.mem_map.mpr ⟨x,h,rfl⟩
  have num : count B T = Z.length := by
    letI := table B
    change Triples.size T = _
    rw [← Triples.members_size]
    have eq : (Triples.members T).length = (Z.map f).length :=
      Nat.le_antisymm ((Triples.members_nodup T).length_le_of_subset
        (fun _ h => (Triples.mem_members T _).mp h))
        ((lifted Z nd sub).length_le_of_subset (fun _ h => (Triples.mem_members T _).mpr h))
    exact eq.trans (List.length_map f)
  letI : DecidableEq W := fun _ _ => Classical.propDecidable _
  have win : nextX (Z.length+1) (imageE f e) none
      (fun l => ∃ p : W, ∀ x, visitsOf l x ≤ 1 + (if x = p then 1 else 0)) := by
    rw [←num]
    refine extraTable B _ T (num.symm ▸ wide) ?_ ?_ ?_ ?_
    · intro a b m n
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp n
      exact ⟨x,y,cl _ _ hx hy,rfl,rfl⟩
    · intro a b
      constructor <;> rintro ⟨x,y,xy,rfl,rfl⟩ <;> exact ⟨y,x,(symm x y).mp xy,rfl,rfl⟩
    · rintro a b na ⟨x,y,xy,rfl,rfl⟩
      exact (mem y).mpr (external x y (fun h => na ((mem x).mpr h)) xy)
    rintro a b c d na ⟨x,y,xy,rfl,rfl⟩ nc ⟨u,v,uv,rfl,rfl⟩
    obtain ⟨eq,eq'⟩ := single x y u v (fun h => na ((mem x).mpr h)) xy
      (fun h => nc ((mem u).mpr h)) uv
    exact ⟨congrArg f eq,congrArg f eq'⟩
  refine pullVisits f _ e inj none
    (fun l => ∃ p : W, ∀ x, visitsOf l x ≤ 1 + (if x = p then 1 else 0)) _ ?_ win
  rintro l good ⟨a,cap⟩
  have eq (x : V) : visitsOf (l.map f) (f x) = visitsOf l x := by
    clear cap
    induction l with
    | nil => rfl
    | cons i L ih =>
      have same : f x = f i ↔ x=i :=
        ⟨fun z => (good i (List.mem_cons_self) x z.symm).symm,congrArg f⟩
      simp only [List.map_cons,visitsOf,ih (fun j hj => good j (List.mem_cons_of_mem _ hj)),same]
  obtain ⟨p,one⟩ : ∃ p, ∀ x ∈ l, f x = a → x=p := by
    by_cases seen : ∃ x ∈ l, f x = a
    · obtain ⟨p,_,hp⟩ := seen
      exact ⟨p,fun x hx e' => good x hx p (e'.trans hp.symm)⟩
    obtain ⟨p,_⟩ := List.exists_mem_of_ne_nil Z (by intro z; rw [z] at wide; simp at wide)
    exact ⟨p,fun x hx e' => False.elim (seen ⟨x,hx,e'⟩)⟩
  refine ⟨p,fun x => ?_⟩
  by_cases hx : x ∈ l
  · have le := cap (f x)
    rw [eq] at le
    have same := one x hx
    split <;> split at le <;> grind
  have zero (L : List V) (no : x ∉ L) : visitsOf L x = 0 := by
    induction L with
    | nil => rfl
    | cons i L ih => simp at no; simp [visitsOf,ih no.2,no.1]
  rw [zero l hx]
  exact Nat.zero_le _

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

/-- Corollary 8. The maximum cap size determines the deadline. -/
theorem affine (k : Nat) :
    ∃ (B : System (Affine k)) (m : Nat), B.points.length = 3^(k+2) ∧
      (∀ x y z, lineThrough B x y z ↔ x ≠ y ∧ ∀ i, x i + y i + z i = 0) ∧
      ((∃ S, cap S ∧ count B S = m) ∧ (∀ S, cap S → count B S ≤ m)) ∧
      exactTime B.lines (4*3^(k+2)-3+2*m) ∧
      ∀ x y, opens B.lines (4*3^(k+2)-3+2*m) (x,y) ↔ x = y := by
  obtain ⟨m,I⟩ := Triples.independence_exists (Sq:=Triples.Ternary.Point k)
  have largest : Triples.Ternary.Largest k m := by
    unfold Triples.Ternary.Largest
    simp only [← Triples.Ternary.cap_iff_free]
    exact I
  obtain ⟨S,ok,num⟩ := I.1
  have bound := Triples.Ternary.secant_bound (k:=k) ok
  have big : 7 ≤ 3^(k+2) := by
    rw [← Triples.Ternary.count, Triples.Table.order]
    omega
  have th : Triples.threshold (Triples.Ternary.Point k) m = m := by
    rw [Triples.threshold,Triples.Ternary.count,Nat.min_def]
    split <;> omega
  have sol := Triples.design Triples.Quasigroup.sts (Triples.Ternary.transitive k) I
  rw [th,Triples.deadline,Triples.Ternary.count] at sol
  obtain ⟨ex,op⟩ := sol
  refine ⟨systemOf (Triples.Ternary.Point k),m,Triples.Ternary.count k,?_,largest,
    (sameExact (V:=Triples.Ternary.Point k) _).mpr ex,?_⟩
  · exact fun _ _ _ => Triples.Ternary.lines
  exact fun x y => (openCorrect (V:=Triples.Ternary.Point k) _ (x,y)).trans (op (x,y))

/-- Corollary 9. Binary projective lines use bitwise addition. -/
theorem binary (k : Nat) :
    ∃ B : System (Projective k), B.points.length = 2^(k+3)-1 ∧
      (∀ x y z, lineThrough B x y z ↔ x ≠ y ∧ (fun i => Bool.xor (x.val i) (y.val i)) = z.val) ∧
      exactTime B.lines (5*(2^(k+3)-1)-4) ∧
      ∀ x y, opens B.lines (5*(2^(k+3)-1)-4) (x,y) ↔ x = y := by
  obtain ⟨ex,op⟩ := Triples.Binary.projective_time k
  refine ⟨systemOf (Triples.Binary.Point k),Triples.Binary.count k,?_,
    (sameExact (V:=Triples.Binary.Point k) _).mpr ex,?_⟩
  · exact fun _ _ _ => Triples.Binary.lines
  exact fun x y => (openCorrect (V:=Triples.Binary.Point k) _ (x,y)).trans (op (x,y))

/-- Theorem 10. Existence, number of minimisers and both exact times. -/
theorem exceptional (k : Nat) :
    let q := 3^(k+3)
    ∃ (W : Type) (B : System W) (good : W → Prop), (∀ a, universal B a) ∧
      B.points.length = 2*q+1 ∧ exactTime B.lines (10*q-1) ∧
      (∀ x y, opens B.lines (10*q-1) (x,y) ↔ x = y ∧ good x) ∧
      count B good = q-2 ∧
      (∀ x t, opens B.lines t (x,x) ↔ (if good x then 10*q-1 else 10*q+1) ≤ t) := by
  obtain ⟨all,n,ex,op,num,dead⟩ := Triples.Switch.family k
  refine ⟨Triples.Switch.Example k,systemOf (Triples.Switch.Example k),
    Triples.Switch.regular (D:=Triples.Switch.exampleSeed k),all,n,
    (sameExact (V:=Triples.Switch.Example k) _).mpr ex,?_,num,?_⟩
  · exact fun x y => (openCorrect (V:=Triples.Switch.Example k) _ (x,y)).trans (op x y)
  exact fun x t => (openCorrect (V:=Triples.Switch.Example k) t (x,x)).trans (dead x t)

/-- Theorem 11. The matching identity, with one specified pair b,d. -/
theorem degreeThree (B : System V) (nd : B.lines.Nodup)
    (a b d : V) (full : universal B a) (line : lineThrough B a b d)
    (bound : ∀ x, x ≠ a → valency B x ≤ 3) (k h : Nat)
    (best : Pairing d (inner B a b) k ∧ ∀ j, Pairing d (inner B a b) j → j ≤ k) :
    (∃ T, independent B T ∧ ¬ T a ∧ ¬ T b ∧ T d ∧ h ≤ count B T) ↔
      h + (inner B a b).length ≤ B.points.length - 2 + k := by
  letI := table B
  have maxPair : Triples.Matching.Maximum (Triples.Matching.allowed d)
      (Triples.Matching.inner a b) k :=
    ⟨(packing _ _ _).mp best.1,fun j h => best.2 j ((packing _ _ _).mpr h)⟩
  refine Iff.trans ?_ (Triples.Matching.matching_formula (a:=a) (b:=b) (d:=d)
    nd full bound line maxPair h)
  constructor
  · rintro ⟨T,ok,na,nb,td,num⟩
    exact ⟨d,line,T,fun i hi => ⟨fun e => na (e ▸ hi),fun e => nb (e ▸ hi)⟩,td,num,ok⟩
  rintro ⟨x,ln,T,out,tx,num,ok⟩
  have eq : x=d := Triples.small_iff.mp (Triples.one_third a b) _ _ ln line
  exact ⟨T,ok,fun ha => (out a ha).1 rfl,fun hb => (out b hb).2 rfl,eq ▸ tx,num⟩

/-- Theorem 11. The subcubic reduction, including the degree bound. -/
theorem degreeFour (G : Graph V E) (deg : subcubic G) :
    ∃ (W : Type) (B : System W) (a : W), B.points.length = 2*order G+1 ∧
      B.lines.Nodup ∧ (∀ x, x ≠ a → valency B x ≤ 4) ∧
      ∀ t, minCover G t → uncovered B ∧ (∀ x, universal B x ↔ x = a) ∧
        exactTime B.lines (6*B.points.length-5-2*t) ∧
        ∀ m, opens B.lines (6*B.points.length-5-2*t) m ↔ m = (a,a) := by
  let g := graph G
  let W := Triples.Cone.Point g
  refine ⟨W,systemOf W,Triples.Cone.Point.hub,?_,Triples.Cone.blocks_nd g,?_,?_⟩
  · exact Triples.Cone.points_len g
  · intro x hx
    exact Triples.Cone.degree_four (G:=g) deg x hx
  intro t c
  obtain ⟨u,univ,ex,op⟩ := Triples.Cone.vertex_cover (G:=g) (k:=t) c
  have n : (systemOf W).points.length = Triples.Cone.order g := Triples.Cone.points_len g
  rw [n]
  exact ⟨u,univ,(sameExact (V:=W) _).mpr ex,fun m => (openCorrect _ m).trans (op m)⟩

/-- Theorems 12 and 14. One system, chosen before t, with simultaneous values
and both membership tests. No assertion about the running time of the reduction. -/
theorem encoding (G : Graph V E) (deg : subcubic G) :
    ∃ (W : Type) (B : System W) (a : W) (point : V → W) (k : Nat),
      let q := 3^(k+2)
      (∀ x, universal B x) ∧ B.points.length = 2*q+1 ∧
      16*(order G+1) ≤ q ∧ 2*q+1 < 96*(order G+1) ∧
      ∀ t, minCover G t →
        alpha B (q+1-t) ∧ transversalNumber B (q+t) ∧
        exactTime B.lines (10*q+1-2*t) ∧ opens B.lines (10*q+1-2*t) (a,a) ∧
        ∀ v, (opens B.lines (10*q+1-2*t) (point v,point v) ↔ ¬ inSome G t v) ∧
          (inSome G t v ↔ ∃ S, independent B S ∧ count B S = q+1-t ∧ ¬ S (point v)) ∧
          (∀ h, opens B.lines h (point v,point v) ↔
            10*q+1-2*t + (if inSome G t v then 2 else 0) ≤ h) := by
  let g := graph G
  obtain ⟨k,lo,hi⟩ := scale (16*Triples.Packing.order g+7)
  have card := Triples.Ternary.count k
  let X := Triples.Ternary.Point k
  have width : 16*(Triples.Packing.order g+1) ≤ (Triples.Table.points (V:=X)).length := by
    unfold X
    omega
  obtain ⟨f,inj⟩ := greedy (X:=X) (G:=g) deg (by omega)
  have sp : Sparse X := by
    intro T ok
    rw [card]
    exact Triples.Ternary.secant_bound ok
  let W := Triples.Packing.Board g f
  have n := Triples.Twist.count (code g f)
  rw [card] at n
  refine ⟨W,systemOf W,Triples.Twist.Point.star,query g f,k,sts,n,?_,?_,?_⟩
  · change 16*(Triples.Packing.order g+1) ≤ 3^(k+2)
    omega
  · change 2*3^(k+2)+1 < 96*(Triples.Packing.order g+1)
    omega
  intro t c
  rw [←card]
  have min : Triples.Cone.Minimum g t := c
  obtain ⟨_,ex,star,tests⟩ := Triples.Packing.compare sp width inj min
  have I := (realised sp width inj min).1
  have duality := dual I
  rw [Triples.Twist.count] at duality
  have bound := min.2 g.vertices (fun e => .inl (g.memV (g.left e)))
  unfold Triples.Packing.order at width
  let q := (Triples.Table.points (V:=X)).length
  have eq : 2*q+1-(q+1-t) = q+t := by unfold q; omega
  rw [eq] at duality
  refine ⟨I,duality,(sameExact (V:=W) _).mpr ex,(openCorrect (V:=W) _ _).mpr star,?_⟩
  intro v
  exact ⟨(openCorrect (V:=W) _ _).trans (tests v).1,(tests v).2,
    fun h => (openCorrect (V:=W) h _).trans (delay sp width inj min v h)⟩

/-- Corollary 13. The three numerical tests with a common positive denominator d,
conditional on the input gap. This does not assert the external hardness result. -/
theorem separation (r d q s a t : Nat) (rp : 0 < r) (dp : 0 < d)
    (size : s ≤ 710*r+6) (limit : q < 48*(s+1))
    (bound : t ≤ q) (pad : t+a = 284*r+2)
    (gap : 559*r ≤ 4*a ∨ 4*a ≤ 557*r) :
    (∀ u, near (d*(q+1-t)) u → (559*r ≤ 4*a ↔ 2*(d*q) < 2*u+289*(d*r)+2*d)) ∧
    (∀ w, near (d*(q+t)) w → (559*r ≤ 4*a ↔ 2*w < 2*(d*q)+289*(d*r)+4*d)) ∧
    (∀ z, near (d*(10*q+1-2*t)) z → (559*r ≤ 4*a ↔ 10*(d*q) < z+289*(d*r)+3*d)) := by
  exact rational_gap rp dp size limit bound pad gap

/-- Theorem 1. The quantifier covers all 81 physical first moves. -/
theorem usual : exactTime ordinary 43 ∧
    ∀ m : Fin 9 × Fin 9, opens ordinary 45 m ↔ m = (4,4) := by
  obtain ⟨B,lines,n,u,alone,_,five⟩ := centralCounts
  obtain ⟨h,⟨a,ua,bh⟩,_,ex,_⟩ := minimum B u ⟨4,(alone 4).mpr rfl⟩
  have centre := (alone a).mp ua
  subst a
  have eq := uniqueBeta bh five
  rw [lines,n,eq] at ex
  refine ⟨ex,?_⟩
  rintro ⟨x,y⟩
  have game := cutoff B u x y
  rw [lines,n,alone] at game
  exact game.trans ⟨fun ⟨a,b⟩ => by subst y; subst x; rfl,
    fun h => by cases h; exact ⟨rfl,rfl⟩⟩

end
end Paper
