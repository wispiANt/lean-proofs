module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Sublattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

universe u v w

namespace WindowSlices

/-- Strictly increasing tuples represent samples in their sorted order. -/
def orderedSlice (m k : ℕ) : Sublattice (Fin k → Fin m) where
  carrier := {x | StrictMono x}
  supClosed' := by
    intro x hx y hy i j hij
    change max (x i) (y i) < max (x j) (y j)
    exact max_lt (lt_of_lt_of_le (hx hij) (le_max_left _ _))
      (lt_of_lt_of_le (hy hij) (le_max_right _ _))
  infClosed' := by
    intro x hx y hy i j hij
    change min (x i) (y i) < min (x j) (y j)
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (hx hij))
      (lt_of_le_of_lt (min_le_right _ _) (hy hij))

noncomputable instance (m k : ℕ) : Fintype (orderedSlice m k) :=
  Fintype.ofFinite _

/-- A sample is a set of the prescribed size. -/
def Slice (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

/-- Sorting gives a bijection, so the uniform law is preserved. -/
noncomputable def sortSample (m k : ℕ) : Slice m k ≃ orderedSlice m k where
  toFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  invFun x := ⟨Finset.univ.image x.val, by
    rw [Finset.card_image_of_injective _ x.property.injective, Finset.card_univ, Fintype.card_fin]⟩
  left_inv s := by
    apply Subtype.ext
    ext j
    simp
  right_inv x := by
    apply Subtype.ext
    symm
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · exact x.property

/-- Uniform expectation on the finite lattice. -/
noncomputable def uniformMean {α : Type u} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

private theorem uniform_fkg {α : Type u} [DistribLattice α] [Fintype α]
    (f g : α → ℝ) (hf : Monotone f) (hg : Monotone g) :
    uniformMean f * uniformMean g ≤ uniformMean (fun x => f x * g x) := by
  classical
  by_cases hα : Nonempty α
  · let a : ℝ := ∑ x, |f x|
    let b : ℝ := ∑ x, |g x|
    have ha (x : α) : -f x ≤ a :=
      (neg_le_abs _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (f i))
        (Finset.mem_univ x))
    have hb (x : α) : -g x ≤ b :=
      (neg_le_abs _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (g i))
        (Finset.mem_univ x))
    have h := fkg (μ := fun _ : α => (1 : ℝ))
      (f := fun x => f x + a) (g := fun x => g x + b)
      (fun _ => zero_le_one)
      (fun x => by change 0 ≤ f x + a; linarith [ha x])
      (fun x => by change 0 ≤ g x + b; linarith [hb x])
      (fun _ _ hxy => add_le_add (hf hxy) le_rfl)
      (fun _ _ hxy => add_le_add (hg hxy) le_rfl)
      (fun _ _ => le_rfl)
    simp only [one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, add_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
    have hcard : (0 : ℝ) < Fintype.card α := by
      let := hα
      exact_mod_cast Fintype.card_pos (α := α)
    unfold uniformMean
    rw [div_mul_div_comm, ← mul_div_mul_right (∑ x, f x * g x) _ hcard.ne']
    apply (div_le_div_iff_of_pos_right (mul_pos hcard hcard)).2
    nlinarith only [h]
  · let : IsEmpty α := not_nonempty_iff.mp hα
    simp [uniformMean]

/-- Paper 2.7(a) in sorted coordinates. -/
theorem ordered_correlation {m k : ℕ} (f g : orderedSlice m k → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    uniformMean f * uniformMean g ≤ uniformMean (fun x => f x * g x) :=
  uniform_fkg f g hf hg

/-- Paper 2.7(a) on two independently sampled ordered parts. -/
theorem ordered_correlation_prod {m₁ k₁ m₂ k₂ : ℕ}
    (f g : orderedSlice m₁ k₁ × orderedSlice m₂ k₂ → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    uniformMean f * uniformMean g ≤ uniformMean (fun x => f x * g x) :=
  uniform_fkg f g hf hg

end WindowSlices
