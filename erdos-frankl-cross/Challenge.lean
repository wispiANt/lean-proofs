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

def M (r n t : ℕ) := (range (n-t+1)).sup (score (1 : ℕ) r n t)
def D (r n t : ℕ) := (range ((n-t)/r+1)).sup (single (1 : ℕ) r n t)

def ProductTheorem : Prop :=
  ∀ r n t : ℕ, 3 ≤ r → 1 ≤ t → t ≤ n →
    (∃ F : Fin r → Family n, Cross t F ∧ (∏ i, (F i).card) = M r n t) ∧
    ∀ F : Fin r → Family n, Cross t F →
      (∏ i, (F i).card) ≤ M r n t ∧
      ((∏ i, (F i).card) = M r n t ↔
        ∃ l ≤ n-t, score (1 : ℕ) r n t l = M r n t ∧ Block t l F)

def Shape (r t a : ℕ) (F : Family n) : Prop :=
  ∃ C : PointSet n, C.card = t+r*a ∧ F = omissions C a

def SingleTheorem : Prop :=
  ∀ r n t : ℕ, 3 ≤ r → 1 ≤ t → t ≤ n →
    (∃ F : Family n, Cross t (fun _ : Fin r => F) ∧ F.card = D r n t) ∧
    ∀ F : Family n, Cross t (fun _ : Fin r => F) →
      F.card ≤ D r n t ∧
      (F.card = D r n t ↔ ∃ a, r*a ≤ n-t ∧ single (1 : ℕ) r n t a = D r n t ∧ Shape r t a F)

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
def best (k : ℕ) (f : ℕ → ℝ) :=
  (range (k+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩ f

def BiasedTheorem : Prop :=
  ∀ r n t : ℕ, 3 ≤ r → 1 ≤ t → t ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1/2 →
    let f := score (odds p) r n t
    let g := single (odds p) r n t
    let b := best (n-t) f
    let d := best ((n-t)/r) g
    (∀ F : Fin r → Family n, Cross t F →
      (∏ i, μ p (F i)) ≤ p^(n*r)*b ∧
      ((∏ i, μ p (F i)) = p^(n*r)*b ↔ ∃ l ≤ n-t, f l = b ∧ Block t l F)) ∧
    (∀ F : Family n, Cross t (fun _ : Fin r => F) →
      μ p F ≤ p^n*d ∧ (μ p F = p^n*d ↔ ∃ a, r*a ≤ n-t ∧ g a = d ∧ Shape r t a F))

def threshold (p : ℝ) (r : ℕ) := ((1+odds p)^r-1)/odds p-r

def Optimizers : Prop :=
  ∀ r n t : ℕ, 3 ≤ r → 1 ≤ t → t ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1/2 →
    let u := n-t
    let k := u/r
    let f := score (odds p) r n t
    let g := single (odds p) r n t
    let L := (range (u+1)).filter fun l => f l = best u f
    let A := (range (k+1)).filter fun a => g a = best k g
    (∃ i j : ℕ, i ≤ j ∧ j ≤ i+1 ∧ j ≤ k ∧ A = Icc i j ∧
      (∀ a < i, g a < g (a+1)) ∧ (∀ a, j ≤ a → a < k → g (a+1) < g a)) ∧
    L.card ≤ 2 ∧ (∀ l ∈ L, (l = 0 ∧ ¬ r ∣ u) ∨ ∃ a ∈ A, l = u-r*a) ∧
    (r ≤ u →
      (u ∈ L ↔ (t : ℝ) ≤ threshold p r) ∧ (0 ∈ A ↔ (t : ℝ) ≤ threshold p r) ∧
      ((t : ℝ) < threshold p r → L = {u} ∧ A = {0}) ∧
      ((t : ℝ) = threshold p r → L = {u,u-r} ∧ A = {0,1}) ∧
      (p = 1/2 → (u ∈ L ↔ t ≤ 2^r-r-1)))
end

def xorSet (X : Fin r → PointSet n) : PointSet n :=
  univ.filter fun x => (univ.filter fun i => x ∈ X i).card % 2 = 1

def VCLe (u : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ U : PointSet n, (∀ V ⊆ U, ∃ X : Fin r → PointSet n,
    (∀ i, X i ∈ F i) ∧ xorSet X ∩ U = V) → U.card ≤ u

def VCTheorem : Prop :=
  ∀ r n u : ℕ, 3 ≤ r → u < n →
    (∀ F : Fin r → Family n, VCLe u F → (∏ i, (F i).card) ≤ M r n (n-u)) ∧
    ∃ F : Fin r → Family n, VCLe u F ∧ (∏ i, (F i).card) = M r n (n-u)
end EF

namespace EF

theorem biased_theorem : BiasedTheorem := by sorry
theorem product_theorem : ProductTheorem := by sorry
theorem single_theorem : SingleTheorem := by sorry
theorem optimizers : Optimizers := by sorry
theorem vc_theorem : VCTheorem := by sorry

end EF
