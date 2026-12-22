module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section


/-! Statement primitives adapted from the Apache-2.0 erdos-frankl-cross EF.Challenge. New targets for common bias above half. -/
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

def Balanced (s : ℕ) (a : Fin r → ℕ) : Prop :=
  (∑ i, a i) = s ∧ ∀ i j, a i ≤ a j + 1

def Block (t l : ℕ) (F : Fin r → Family n) : Prop :=
  ∃ C : PointSet n, C.card = n-l ∧ ∃ a : Fin r → ℕ,
    Balanced (n-t-l) a ∧ ∀ i, F i = omissions C (a i)

def S {R : Type} [CommSemiring R] (w : R) (m a : ℕ) : R :=
  ∑ j ∈ range (a+1), (m.choose j : R) * w^j

def score {R : Type} [CommSemiring R] (w : R) (r n t l : ℕ) : R :=
  let a := (n-t-l)/r
  let h := (n-t-l)%r
  (1+w)^(r*l) * S w (n-l) a ^ (r-h) * S w (n-l) (a+1) ^ h

def single {R : Type} [CommSemiring R] (w : R) (r n t a : ℕ) : R :=
  (1+w)^(n-t-r*a) * S w (t+r*a) a

def Shape (r t a : ℕ) (F : Family n) : Prop :=
  ∃ C : PointSet n, C.card = t+r*a ∧ F = omissions C a
noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
def best (k : ℕ) (f : ℕ → ℝ) :=
  (range (k+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩ f

def threshold (p : ℝ) (r : ℕ) := ((1+odds p)^r-1)/odds p-r

def W (p : ℝ) (m a : ℕ) := p^m * S (odds p) m a
def P (p : ℝ) (r t m : ℕ) :=
  let a := (m-t)/r
  let h := (m-t)%r
  W p m a ^ (r-h) * W p m (a+1) ^ h
def V (p : ℝ) (r t i : ℕ) := W p (t+r*i) i

-- l counts free labels. The block size m is n-l.
def topP (p : ℝ) (r n t : ℕ) := best (n-t) fun l => P p r t (n-l)
def topV (p : ℝ) (r n t : ℕ) := best ((n-t)/r) (V p r t)
def Complete (p : ℝ) (r n t : ℕ) :=
  ∃ i ≤ (n-t)/r, P p r t (t+r*i) = topP p r n t

def ProductResult (p : ℝ) (r n t : ℕ) : Prop :=
  (∃ F : Fin r → Family n, Cross t F ∧ (∏ i, μ p (F i)) = topP p r n t) ∧
  ∀ F : Fin r → Family n, Cross t F →
    (∏ i, μ p (F i)) ≤ topP p r n t ∧
    ((∏ i, μ p (F i)) = topP p r n t ↔
      ∃ l ≤ n-t, P p r t (n-l) = topP p r n t ∧ Block t l F)

def DiagonalResult (p : ℝ) (r n t : ℕ) : Prop :=
  (∃ F : Family n, Cross t (fun _ : Fin r => F) ∧ μ p F = topV p r n t) ∧
  ∀ F : Family n, Cross t (fun _ : Fin r => F) →
    μ p F ≤ topV p r n t ∧ (μ p F = topV p r n t ↔
      ∃ i ≤ (n-t)/r, V p r t i = topV p r n t ∧ Shape r t i F)

def Models (p : ℝ) (r n t : ℕ) : Prop :=
  let u := n-t
  let k := u/r
  let L := (range (u+1)).filter fun l => P p r t (n-l) = topP p r n t
  let A := (range (k+1)).filter fun i => V p r t i = topV p r n t
  (∃ i j : ℕ, i ≤ j ∧ j ≤ i+1 ∧ j ≤ k ∧ A = Icc i j ∧
    (∀ a < i, V p r t a < V p r t (a+1)) ∧
    (∀ a, j ≤ a → a < k → V p r t (a+1) < V p r t a)) ∧
  L.card ≤ 2 ∧ (∀ l ∈ L, (l = 0 ∧ ¬ r ∣ u) ∨ ∃ a ∈ A, l = u-r*a) ∧
  (r ≤ u →
    (u ∈ L ↔ (t : ℝ) ≤ threshold p r) ∧ (0 ∈ A ↔ (t : ℝ) ≤ threshold p r) ∧
    ((t : ℝ) < threshold p r → L = {u} ∧ A = {0}) ∧
    ((t : ℝ) = threshold p r → L = {u,u-r} ∧ A = {0,1})) ∧
  (n = t → L = {0} ∧ A = {0}) ∧
  (0 < u → u < r → A = {0} ∧
    P p r t n = P p r t t * (p^r*(1+n*odds p))^u ∧
    (0 ∈ L ↔ P p r t t ≤ P p r t n) ∧ (u ∈ L ↔ P p r t n ≤ P p r t t))

theorem feasible (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) :
    (∀ l ≤ n-t, (∃ F : Fin r → Family n, Block t l F) ∧
      ∀ F : Fin r → Family n, Block t l F →
        Cross t F ∧ (∏ i, μ p (F i)) = P p r t (n-l)) ∧
    (∀ i ≤ (n-t)/r, (∃ F : Family n, Shape r t i F) ∧
      ∀ F : Family n, Shape r t i F →
        Cross t (fun _ : Fin r => F) ∧ μ p F = V p r t i) := by sorry

theorem product_bound (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    ProductResult p r n t := by sorry

theorem model_rules (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    Models p r n t := by sorry

theorem complete_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    Complete p r n t → DiagonalResult p r n t := by sorry

theorem divisible_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    r ∣ n-t → DiagonalResult p r n t := by sorry

theorem short_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    n-t < r → DiagonalResult p r n t := by sorry

theorem diagonal_bound (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5 ≤ r*(1-p)) :
    DiagonalResult p r n t := by sorry

end
end EF
