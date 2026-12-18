module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Independent statements. These propositions assert no results. -/
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

end EF


/-! Tokushige, Multiply-intersecting families revisited (22 February 2007),
pp. 1–3, and Intersecting families — uniform versus weighted, Conjecture 1.
Statements only. -/
open Finset
namespace NearHalf

variable {n : ℕ}

def Intersecting (r t : ℕ) (F : EF.Family n) : Prop :=
  EF.Cross t (fun _ : Fin r => F)

def Uniform (k : ℕ) (F : EF.Family n) : Prop := ∀ X ∈ F, X.card = k

def Antichain (F : EF.Family n) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y → X = Y

def layer (C : EF.PointSet n) (a k : ℕ) : EF.Family n :=
  (EF.omissions C a).filter fun X => X.card = k

/-- Choose the missing core points, then the tail. -/
def size (r t n k a : ℕ) : ℕ :=
  let h := t + r*a
  ∑ j ∈ range (a+1), if h-j ≤ k then h.choose j * (n-h).choose (k-(h-j)) else 0

def Model (r t a k : ℕ) (F : EF.Family n) : Prop :=
  ∃ C : EF.PointSet n, C.card = t+r*a ∧ F = layer C a k

def Realized (r t n k a : ℕ) : Prop :=
  t+r*a ≤ n ∧ ∀ C : EF.PointSet n, C.card = t+r*a →
    Intersecting r t (layer C a k) ∧ Uniform k (layer C a k) ∧
    Antichain (layer C a k) ∧ (layer C a k).card = size r t n k a

def Sharp (P Q : EF.Family n → Prop) (m : ℕ) : Prop :=
  (∃ F, P F ∧ F.card = m) ∧ (∀ F, P F → F.card ≤ m) ∧
  ∀ F, (P F ∧ F.card = m) ↔ Q F

noncomputable def V (r t a : ℕ) : ℝ :=
  (∑ j ∈ range (a+1), ((t+r*a).choose j : ℝ)) / 2^(t+r*a)

def Peaks (r t : ℕ) (I : Finset ℕ) : Prop :=
  I.Nonempty ∧ ∀ a, a ∈ I ↔ ∀ b, V r t b ≤ V r t a

def LocalBound (r t : ℕ) (I : Finset ℕ) (m : ℕ → ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ (∀ a ∈ I, t+r*a ≤ n₀) ∧
    ∀ n > n₀, ∀ k ≤ n, |(k : ℝ) / n - 1/2| < ε →
      (∀ a ∈ I, Realized r t n k a) ∧
      Sharp (n := n) (fun F => Intersecting r t F ∧ Uniform k F)
        (fun F => ∃ a ∈ I, size r t n k a = m n k ∧ Model r t a k F) (m n k)

def GeneralUniform : Prop :=
  ∀ r t : ℕ, 3 ≤ r → 1 ≤ t → ∃ I, Peaks r t I ∧
    LocalBound r t I (fun n k => I.sup (size r t n k))

def Conjecture1 : Prop :=
  ∀ r t : ℕ, 3 ≤ r → 1 ≤ t → t ≤ 2^(r+1)-3*r-1 →
    LocalBound r t {0,1} (fun n k => max (size r t n k 0) (size r t n k 1))

def threshold (r : ℕ) := 2^r-r-1
def lowerStar (n t : ℕ) := t + (n-t)/2
def upperStar (n t : ℕ) := t + (n-t+1)/2
def oneRank (n r t : ℕ) := t+r-1 + (n-t-r+1)/2

def Conjecture2 : Prop :=
  ∀ r t : ℕ, 4 ≤ r → r ≤ 6 → 1 ≤ t → t ≤ 2^(r+1)-3*r-1 →
    ∃ n₀ : ℕ, t+r ≤ n₀ ∧ ∀ n > n₀,
      Realized r t n (lowerStar n t) 0 ∧ Realized r t n (upperStar n t) 0 ∧
      Realized r t n (oneRank n r t) 1 ∧
      Sharp (n := n) (fun F => Intersecting r t F ∧ Antichain F)
        (fun F => if t < threshold r then
          Model r t 0 (lowerStar n t) F ∨ Model r t 0 (upperStar n t) F
        else Model r t 1 (oneRank n r t) F)
        (if t < threshold r then size r t n (lowerStar n t) 0
         else size r t n (oneRank n r t) 1)

end NearHalf

namespace NearHalf

theorem general_uniform : GeneralUniform := by sorry
theorem conjecture1 : Conjecture1 := by sorry
theorem conjecture2 : Conjecture2 := by sorry

end NearHalf
