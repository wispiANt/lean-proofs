module

public import Zhang.Numerals
public import Zhang.Norm
public import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Recht
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

def S (A : Fin n → Mat d K) := ∑ i, A i

/-- Ordered products with four distinct indices, grouped by the two inner indices. -/
def F₄ (A : Fin n → Mat d K) :=
  ∑ j, ∑ k, ∑ i, ∑ l,
    if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then
      A i * A j * A k * A l else 0

open scoped AMGMNumerals in
def rate (n : ℕ) : ℝ := ((n:ℝ)-1)*(n-2 : ℝ)*(n-3 : ℝ)/(n:ℝ)^3
def Common (A : Fin n → Mat d K) (x : d → K) :=
  ∀ i, A i *ᵥ x = (1/(n:ℝ)) • x

structure Bounds (A : Fin n → Mat d K) : Prop where
  upper : Cert (rate n • (1 : Mat d K) - F₄ A) (Common A)
  lower : Cert (rate n • (1 : Mat d K) + F₄ A) (fun x => x = 0)

lemma certSum {ι : Type*} [Fintype ι] {f : ι → Mat d K} {P : ι → (d → K) → Prop}
    (h : ∀ i, Cert (f i) (P i)) : Cert (∑ i, f i) (fun x => ∀ i, P i x) := by
  classical
  refine ⟨sum_nonneg fun i _ => (h i).pos, fun x hx i => ?_⟩
  have hrest := cert (sum_nonneg (s := univ.erase i) fun j _ => (h j).pos)
  have g := hrest.add (h i)
  rw [sum_erase_add _ _ (mem_univ i)] at g
  exact (g.kill x hx).2

lemma scalePos {M : Mat d K} {r : ℝ} (hr : 0 ≤ r) (h : 0 ≤ M) :
    0 ≤ r • M := (h.posSemidef.smul hr).nonneg

lemma Spos (h : ∀ i, 0 ≤ A i) : 0 ≤ S A :=
  sum_nonneg fun i _ => h i

lemma sHerm (h : ∀ i, 0 ≤ A i) : (S A)ᴴ = S A := herm (Spos h)

lemma F_scale (r : ℝ) (A : Fin n → Mat d K) :
    F₄ (fun i => r • A i) = r^4 • F₄ A := by
  simp only [F₄,smul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp only [smul_mul_assoc,mul_smul_comm,smul_zero]
  module
