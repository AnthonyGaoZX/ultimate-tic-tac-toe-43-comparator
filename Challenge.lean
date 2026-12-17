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

/-- Theorem 1. The quantifier covers all 81 physical first moves. -/
theorem usual : exactTime ordinary 43 ∧
    ∀ m : Fin 9 × Fin 9, opens ordinary 45 m ↔ m = (4,4) := by sorry

/-- The numerical inputs used in Section 2 to deduce Theorem 1. -/
theorem centralCounts :
    ∃ B : System (Fin 9), B.lines = ordinary ∧ B.points.length = 9 ∧ uncovered B ∧
      (∀ a, universal B a ↔ a = 4) ∧ alpha B 6 ∧ beta B 4 5 := by sorry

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

/-- Lemma 3. The first visit can be prescribed in G or left to O. -/
theorem distinctVisits (e : Arcs V) (G : List V) (nd : G.Nodup)
    (reach : ∀ i g, live e i → g ∈ G → e i g)
    (fresh : ∀ g ∈ G, e g g ∧ ∃ j, j ≠ g ∧ e g j) :
    (∀ d, nextO G.length e d (inside G)) ∧
    (∀ p ∈ G, nextX G.length e (some p) (inside G)) := by sorry

/-- Theorem 4. R enumerates the nonloop exits of p and G the single-visit targets. -/
theorem visits (e : Arcs V) (p : V) (R G : List V) (loop : e p p)
    (exits : ∀ q, (e p q ∧ q ≠ p) ↔ q ∈ R)
    (rdis : R.Nodup) (pos : 0 < R.length) (back : ∀ q ∈ R, e q p)
    (gdis : G.Nodup) (out : p ∉ G) (loops : ∀ g ∈ G, e g g)
    (reach : ∀ i g, i ≠ p → live e i → g ∈ G → e i g) :
    (∀ n, nextO n e none (once p G) ↔ n ≤ R.length + G.length) ∧
    (∀ n d, nextO n e d (once p G) → n ≤ R.length + G.length) := by sorry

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
      rest.Nodup ∧ ∀ i ∈ rest, i ∈ W ∧ e b i ∧ e c i) ↔ n ≤ s+t+spare := by sorry

/-- Lemma 6 on the finite boards of Section 2. Outside Z only one pendant
pair is allowed. The conclusion concerns actual visits, including the last. -/
theorem extra (B : System V) (e : Arcs V) (Z : V → Prop)
    (wide : 3 ≤ count B Z) (cl : ∀ i j, Z i → Z j → e i j)
    (symm : ∀ i j, e i j ↔ e j i) (external : ∀ y x, ¬ Z y → e y x → Z x)
    (single : ∀ y x z w, ¬ Z y → e y x → ¬ Z z → e z w → y = z ∧ x = w) :
    nextX (count B Z + 1) e none
      (fun l => ∃ p : V, ∀ x, visitsOf l x ≤ 1 + (if x = p then 1 else 0)) := by sorry

/-- Theorem 7. Point-transitive Steiner systems. -/
theorem symmetric (B : System V) (all : ∀ a, universal B a)
    (sym : transitive B) (m : Nat) (I : alpha B m) :
    let t := time B.points.length (min m ((B.points.length - 1)/2))
    exactTime B.lines t ∧ ∀ x y, opens B.lines t (x,y) ↔ x = y := by sorry

/-- Corollary 8. The maximum cap size determines the deadline. -/
theorem affine (k : Nat) :
    ∃ (B : System (Affine k)) (m : Nat), B.points.length = 3^(k+2) ∧
      (∀ x y z, lineThrough B x y z ↔ x ≠ y ∧ ∀ i, x i + y i + z i = 0) ∧
      ((∃ S, cap S ∧ count B S = m) ∧ (∀ S, cap S → count B S ≤ m)) ∧
      exactTime B.lines (4*3^(k+2)-3+2*m) ∧
      ∀ x y, opens B.lines (4*3^(k+2)-3+2*m) (x,y) ↔ x = y := by sorry

/-- Corollary 9. Binary projective lines use bitwise addition. -/
theorem binary (k : Nat) :
    ∃ B : System (Projective k), B.points.length = 2^(k+3)-1 ∧
      (∀ x y z, lineThrough B x y z ↔ x ≠ y ∧ (fun i => Bool.xor (x.val i) (y.val i)) = z.val) ∧
      exactTime B.lines (5*(2^(k+3)-1)-4) ∧
      ∀ x y, opens B.lines (5*(2^(k+3)-1)-4) (x,y) ↔ x = y := by sorry

/-- Theorem 10. Existence, number of minimisers and both exact times. -/
theorem exceptional (k : Nat) :
    let q := 3^(k+3)
    ∃ (W : Type) (B : System W) (good : W → Prop), (∀ a, universal B a) ∧
      B.points.length = 2*q+1 ∧ exactTime B.lines (10*q-1) ∧
      (∀ x y, opens B.lines (10*q-1) (x,y) ↔ x = y ∧ good x) ∧
      count B good = q-2 ∧
      (∀ x t, opens B.lines t (x,x) ↔ (if good x then 10*q-1 else 10*q+1) ≤ t) := by sorry

/-- Theorem 11. The matching identity, with one specified pair b,d. -/
theorem degreeThree (B : System V) (nd : B.lines.Nodup)
    (a b d : V) (full : universal B a) (line : lineThrough B a b d)
    (bound : ∀ x, x ≠ a → valency B x ≤ 3) (k h : Nat)
    (best : Pairing d (inner B a b) k ∧ ∀ j, Pairing d (inner B a b) j → j ≤ k) :
    (∃ T, independent B T ∧ ¬ T a ∧ ¬ T b ∧ T d ∧ h ≤ count B T) ↔
      h + (inner B a b).length ≤ B.points.length - 2 + k := by sorry

/-- Theorem 11. The subcubic reduction, including the degree bound. -/
theorem degreeFour (G : Graph V E) (deg : subcubic G) :
    ∃ (W : Type) (B : System W) (a : W), B.points.length = 2*order G+1 ∧
      B.lines.Nodup ∧ (∀ x, x ≠ a → valency B x ≤ 4) ∧
      ∀ t, minCover G t → uncovered B ∧ (∀ x, universal B x ↔ x = a) ∧
        exactTime B.lines (6*B.points.length-5-2*t) ∧
        ∀ m, opens B.lines (6*B.points.length-5-2*t) m ↔ m = (a,a) := by sorry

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
            10*q+1-2*t + (if inSome G t v then 2 else 0) ≤ h) := by sorry

/-- Corollary 13. The three numerical tests with a common positive denominator d,
conditional on the input gap. This does not assert the external hardness result. -/
theorem separation (r d q s a t : Nat) (rp : 0 < r) (dp : 0 < d)
    (size : s ≤ 710*r+6) (limit : q < 48*(s+1))
    (bound : t ≤ q) (pad : t+a = 284*r+2)
    (gap : 559*r ≤ 4*a ∨ 4*a ≤ 557*r) :
    (∀ u, near (d*(q+1-t)) u → (559*r ≤ 4*a ↔ 2*(d*q) < 2*u+289*(d*r)+2*d)) ∧
    (∀ w, near (d*(q+t)) w → (559*r ≤ 4*a ↔ 2*w < 2*(d*q)+289*(d*r)+4*d)) ∧
    (∀ z, near (d*(10*q+1-2*t)) z → (559*r ≤ 4*a ↔ 10*(d*q) < z+289*(d*r)+3*d)) := by sorry

end
end Paper
