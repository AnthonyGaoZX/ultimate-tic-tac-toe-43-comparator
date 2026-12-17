import Init

/-!
An independent statement for the Diderot preprint OA:d8b81bd0, v1.
The challenge imports only Lean's Init. In particular, the board, move
rules and time bounds below do not come from the solution library.
-/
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

/-- Theorem 1. The quantifier covers all 81 physical first moves. -/
theorem usual : exactTime ordinary 43 ∧
    ∀ m : Fin 9 × Fin 9, opens ordinary 45 m ↔ m = (4,4) := by sorry

/-- Theorem 2(1), including systems with no universal point. -/
theorem cutoff (B : System V) (u : uncovered B) (x y : V) :
    opens B.lines (6*B.points.length - 9) (x,y) ↔ x = y ∧ universal B x := by sorry

/-- Theorem 2(2) and the two possibilities for beta. -/
theorem fixed (B : System V) (u : uncovered B) (a : V) (full : universal B a) :
    ∃ m h : Nat, alpha B m ∧ beta B a h ∧ (h = m-1 ∨ h = m) ∧
      ∀ t, opens B.lines t (a,a) ↔ time B.points.length h ≤ t := by sorry

/-- Theorem 2(3). The minimum h is attained and no universal point has smaller beta. -/
theorem minimum (B : System V) (u : uncovered B) (existsPoint : ∃ a, universal B a) :
    ∃ h, (∃ a, universal B a ∧ beta B a h) ∧
      (∀ a j, universal B a → beta B a j → h ≤ j) ∧
      exactTime B.lines (time B.points.length h) ∧
      ∀ x y, opens B.lines (time B.points.length h) (x,y) ↔
        x = y ∧ universal B x ∧ beta B x h := by sorry

/-- Theorem 7. Point-transitive Steiner systems. -/
theorem symmetric (B : System V) (all : ∀ a, universal B a)
    (sym : transitive B) (m : Nat) (I : alpha B m) :
    let t := time B.points.length (min m ((B.points.length - 1)/2))
    exactTime B.lines t ∧ ∀ x y, opens B.lines t (x,y) ↔ x = y := by sorry

end
end Paper
