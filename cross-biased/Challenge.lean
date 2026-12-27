module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Definitions and statement of the main theorem. The capitalized claims are propositions, not axioms. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace CrossBiased

abbrev Point (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Point n)
abbrev Rows (n : ℕ) := Family n × Family n
variable {n : ℕ}

def atom (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k)
def mu (p : ℝ) (A : Family n) := ∑ x ∈ A, atom n p x.card
def score (p q : ℝ) (R : Rows n) := mu p R.1 * mu q R.2
def Cross (t : ℕ) (R : Rows n) :=
  ∀ x ∈ R.1, ∀ y ∈ R.2, t ≤ (x ∩ y).card
def products (n t : ℕ) (p q : ℝ) : Set ℝ :=
  {w | ∃ R : Rows n, Cross t R ∧ score p q R = w}
def Wins (t : ℕ) (p q : ℝ) (R : Rows n) :=
  Cross t R ∧ IsGreatest (products n t p q) (score p q R)
def Domain (n t : ℕ) (p q : ℝ) :=
  1 ≤ t ∧ t ≤ n ∧ 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2

/-- Omission distribution, including negative budgets. -/
def H (m : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  ∑ k ∈ range (m+1), if (m : ℤ) - k ≤ i then (m.choose k : ℝ) * atom m p k else 0
def bp (t : ℕ) (p q : ℝ) (i j : ℕ) :=
  H (t+i+j) p i * H (t+i+j) q j
def blocks (n t : ℕ) (p q : ℝ) : Set ℝ :=
  {w | ∃ i j, t+i+j ≤ n ∧ bp t p q i j = w}
def row (S : Point n) (i : ℕ) : Family n :=
  univ.filter fun x => (S \ x).card ≤ i
def Block (t : ℕ) (R : Rows n) :=
  ∃ (S : Point n) (i j : ℕ), S.card = t+i+j ∧ R = (row S i, row S j)
def BlockRange (t : ℕ) (p q : ℝ) :=
  t = 1 ∨ min p q ≤ 2/5 ∨ p+q ≤ 7/8 ∨ (t : ℝ) ≥ 2+3/(28*(1-p-q))

def BlockTheorem : Prop :=
  ∀ (n t : ℕ) (p q : ℝ), Domain n t p q → BlockRange t p q →
    ∃ w, IsGreatest (blocks n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ R : Rows n, Wins t p q R ↔ Block t R ∧ score p q R = w

abbrev Heights (d : ℕ) := Point d → ℤ
variable {d : ℕ}

def Edges (f : Heights d) :=
  ∀ X a, a ∉ X → f X ≤ f (insert a X) ∧ f (insert a X) ≤ f X + 1

def Recorded (t L : ℕ) (f : Heights d) (Z : Point d) :=
  ∃ a : Fin d, a.val = 0 ∧ a ∉ Z ∧ f Z = f (insert a Z) ∧
    -(t : ℤ) < f Z ∧ f Z < L

def components (t L : ℕ) (f : Heights d) : ℕ :=
  let V := univ.filter (Recorded t L f)
  let adj := fun X Y : Point d => X ∈ V ∧ Y ∈ V ∧ f X = f Y ∧
    (X \ Y).card + (Y \ X).card = 1
  (V.image fun X => V.filter (Relation.ReflTransGen adj X)).card

def Allowed (n t L : ℕ) (p q : ℝ) (f : Heights d) :=
  let m := L+d
  let δ := 1-p-q
  3*t ≤ m ∧ m ≤ n ∧ (m : ℝ) < 3/(7*δ^2) ∧ 3*t-2 ≤ L ∧ L+2 ≤ m ∧
  -(t : ℤ) ≤ f ∅ ∧ (∀ X, f X ≤ L) ∧ Edges f ∧
  (∀ X u v, u < v → u ∉ X → v ∈ X → f X ≤ f (insert u (X.erase v))) ∧
  (∃ Z, Recorded t L f Z) ∧
  (∀ Z, Recorded t L f Z → (t : ℤ)-1 ≤ f Z ∧ f Z ≤ (L : ℤ)-t-(t-1 : ℤ)) ∧
  ∀ s : ℕ, L ≤ s → s ≤ m →
    s*δ + (components t L f : ℝ)*((t : ℝ)-1) ≤ 3*s/(Real.sqrt (21*s+7)-4)

def extra (t L : ℕ) (p q : ℝ) (f : Heights d) :=
  (∑ X : Point d, atom d p X.card * H L p (f X)) *
  (∑ X : Point d, atom d (1-q) X.card * H L q ((L : ℤ)-t-f X))

def table (n t : ℕ) (p q : ℝ) : Set ℝ :=
  blocks n t p q ∪ {w | ∃ (L d : ℕ) (f : Heights d), Allowed n t L p q f ∧ extra t L p q f = w}

def traceOn (e : Fin d ↪ Fin n) (x : Point n) : Point d :=
  univ.filter fun i => e i ∈ x

def layout (t : ℕ) (S : Point n) (e : Fin d ↪ Fin n) (f : Heights d) : Rows n :=
  (univ.filter fun x => (S.card : ℤ) - f (traceOn e x) ≤ (x ∩ S).card,
   univ.filter fun y => (t : ℤ) + f (traceOn e y)ᶜ ≤ (y ∩ S).card)

def Seed (t : ℕ) (p q w : ℝ) (R : Rows n) :=
  (Block t R ∧ score p q R = w) ∨
  ∃ (L d : ℕ) (f : Heights d) (S : Point n) (e : Fin d ↪ Fin n),
    Allowed n t L p q f ∧ extra t L p q f = w ∧ S.card = L ∧
    (∀ i, e i ∉ S) ∧ R = layout t S e f

def Vertex (u v : Fin n) (A : Family n) (S : Point n) :=
  u ∉ S ∧ v ∉ S ∧ insert u S ∈ A ∧ insert v S ∉ A

def Change (u v : Fin n) (A B : Family n) (flip : Point n → Prop) :=
  (∀ S : Point n, u ∉ S → v ∉ S → insert v S ∈ A → insert u S ∈ A) ∧
  (∀ S, flip S → Vertex u v A S) ∧
  ∀ x, x ∈ B ↔ (x ∈ A ∧ ¬ ∃ S, flip S ∧ x = insert u S) ∨
    ∃ S, flip S ∧ x = insert v S

/-- Agreement on every edge is equivalent to constancy on each component. -/
def Inverse (t : ℕ) (R T : Rows n) :=
  ∃ (u v : Fin n) (a b : Point n → Prop), u < v ∧
    Change u v R.1 T.1 a ∧ Change u v R.2 T.2 b ∧
    ∀ S U, Vertex u v R.1 S → Vertex u v R.2 U →
      (S ∩ U).card = t-1 → (a S ↔ b U)

def active (R : Rows n) : Point n :=
  univ.filter fun i => ∃ x : Point n,
    ¬ ((x ∈ R.1 ↔ insert i x ∈ R.1) ∧ (x ∈ R.2 ↔ insert i x ∈ R.2))

def TheoremOne : Prop := BlockTheorem ∧
  ∀ (n t : ℕ) (p q : ℝ), Domain n t p q → ¬ BlockRange t p q →
    (table n t p q).Finite ∧ ∃ w, IsGreatest (table n t p q) w ∧
      IsGreatest (products n t p q) w ∧
      (∀ T : Rows n, Wins t p q T ↔
        ∃ R, Seed t p q w R ∧ Relation.ReflTransGen (Inverse t) R T) ∧
      ∀ T : Rows n, Wins t p q T → ¬ Block t T →
        ((active T).card : ℝ) < 1/(2*(1-p-q)^2)

theorem theorem_one : TheoremOne := by sorry

/-- The two-label construction adapted from Bulgakov, Kozachinskiy and Vyalyi. -/
def witness (m t : ℕ) : Rows (m+2) :=
  let S : Point (m+2) := univ.filter fun i => i.val < m
  let h := (m+(t-1))/2
  (univ.filter fun x => h < (x ∩ S).card ∨ (h = (x ∩ S).card ∧ 1 ≤ (x \ S).card),
   univ.filter fun x => h < (x ∩ S).card ∨ (h = (x ∩ S).card ∧ 2 ≤ (x \ S).card))

def FiniteExample : Prop :=
  let p : ℝ := 14/29
  let q : ℝ := 1/2-1/10^7
  Cross 2 (witness 21 2) ∧
    ∃ b w, IsGreatest (blocks 23 2 p q) b ∧ IsGreatest (products 23 2 p q) w ∧
      b < score p q (witness 21 2) ∧ score p q (witness 21 2) ≤ w

def bias (t m : ℕ) (a : ℝ) : ℝ := 1/2 - (2*((t : ℝ)-1)+a)/(4*m)
def unrestricted (t : ℕ) (p q : ℝ) : Set ℝ := {w | ∃ i j, bp t p q i j = w}

/-- Epsilon form of the scaled gap along the specified parity subsequence. -/
def AsymptoticExample : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    m % 2 = (t-1) % 2 →
    let p := bias t m 1
    let q := bias t m (-1)
    let W := score p q (witness m t)
    Domain (m+2) t p q ∧ Cross t (witness m t) ∧
    ∃ b, IsGreatest (unrestricted t p q) b ∧ b < W ∧
      |(m : ℝ)*(W-b) - 1/(8*Real.pi)| < ε

def TheoremTwo : Prop := FiniteExample ∧ AsymptoticExample

theorem theorem_two : TheoremTwo := by sorry
end CrossBiased
