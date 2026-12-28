module

public import Chord.ProductMixture
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-! The first-order part of the probability polynomial for a mixture
of two laws with a common scalar mixing parameter. -/

open MeasureTheory Finset
open scoped NNReal

namespace Chord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mixturePolynomial (a : Finset ι → ℝ) (t : ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset ι).powerset, t ^ s.card * (1 - t) ^ (Fintype.card ι - s.card) * a s

private theorem derivative_term (n j : ℕ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ j * (1 - t) ^ (n - j) * a)
      ((if j = 0 then -(n : ℝ) else if j = 1 then 1 else 0) * a) 0 := by
  have h₁ := (hasDerivAt_id (0 : ℝ)).pow j
  have h₂ := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).pow (n - j)
  have h := (h₁.mul h₂).mul_const a
  rcases j with _ | _ | j
  · simpa using h
  · simpa using h
  · simpa [Nat.add_sub_cancel] using h

omit [DecidableEq ι] in
theorem hasDerivAt_mixturePolynomial (a : Finset ι → ℝ) :
    HasDerivAt (mixturePolynomial a)
      ((∑ i, a ({i} : Finset ι)) - (Fintype.card ι : ℝ) * a ∅) 0 := by
  unfold mixturePolynomial
  have h := HasDerivAt.fun_sum (u := (univ : Finset ι).powerset) (fun s _ =>
    derivative_term (Fintype.card ι) s.card (a s))
  convert h using 1
  have hpt (s : Finset ι) :
      (if s.card = 0 then -(Fintype.card ι : ℝ) else if s.card = 1 then 1 else 0) * a s =
        (if s.card = 0 then -(Fintype.card ι : ℝ) * a s else 0) +
          (if s.card = 1 then a s else 0) := by
    by_cases h₀ : s.card = 0 <;> by_cases h₁ : s.card = 1 <;> simp_all
  simp only [hpt, sum_add_distrib, ← sum_filter, ← powersetCard_eq_filter, powersetCard_zero,
    sum_singleton, powersetCard_one, sum_map, Function.Embedding.coeFn_mk]
  ring

omit [DecidableEq ι] in
theorem mixturePolynomial_zero (a : Finset ι → ℝ) : mixturePolynomial a 0 = a ∅ := by
  classical
  unfold mixturePolynomial
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

omit [DecidableEq ι] in
theorem mixturePolynomial_slope_nonpos {a : Finset ι → ℝ}
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, mixturePolynomial a t ≤ a ∅) :
    (∑ i, a ({i} : Finset ι)) ≤ (Fintype.card ι : ℝ) * a ∅ := by
  have hm : IsMaxOn (mixturePolynomial a) (Set.Icc 0 1) 0 := by
    intro t ht
    rw [mixturePolynomial_zero]
    exact hmax t ht
  have ht : (1 : ℝ) ∈ posTangentConeAt (Set.Icc 0 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hasDerivAt_mixturePolynomial a).hasDerivWithinAt.hasFDerivWithinAt ht
  exact sub_nonpos.mp (by simpa using h)

theorem pi_mixture_probability {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ ν : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (A : Set (∀ i, E i)) (t : ℝ≥0) (ht : t ≤ 1) :
    (Measure.pi (fun i => t • ν i + (1 - t) • μ i)).real A =
      mixturePolynomial
        (fun s => (Measure.pi (fun i => if i ∈ s then ν i else μ i)).real A) t := by
  rw [pi_add_expansion]
  have hlaw (s : Finset ι) :
      Measure.pi (fun i => if i ∈ s then t • ν i else (1 - t) • μ i) =
        (t ^ s.card * (1 - t) ^ (Fintype.card ι - s.card)) •
          Measure.pi (fun i => if i ∈ s then ν i else μ i) := by
    have inst (i : ι) : IsFiniteMeasure (if i ∈ s then ν i else μ i) := by
      split <;> infer_instance
    have heq : (fun i => if i ∈ s then t • ν i else (1 - t) • μ i) =
        fun i => (if i ∈ s then t else 1 - t) • (if i ∈ s then ν i else μ i) := by
      funext i
      split <;> simp_all
    rw [heq, pi_smul_expansion, Finset.prod_ite, Finset.filter_mem_eq_inter, univ_inter,
      ← Finset.sdiff_eq_filter, prod_const, prod_const,
      card_sdiff_of_subset (subset_univ s), card_univ]
  simp only [hlaw, mixturePolynomial, measureReal_def, sum_apply, smul_apply]
  have hfin (s : Finset ι) : IsFiniteMeasure (Measure.pi (fun i => if i ∈ s then ν i else μ i)) := by
    have inst (i : ι) : IsFiniteMeasure (if i ∈ s then ν i else μ i) := by
      split <;> infer_instance
    infer_instance
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s _
    change ((t ^ s.card * (1 - t) ^ (Fintype.card ι - s.card)) •
      Measure.pi (fun i => if i ∈ s then ν i else μ i)).real A = _
    rw [measureReal_nnreal_smul_apply, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_pow, NNReal.coe_sub ht, NNReal.coe_one]
    rfl
  · intro s _
    have := hfin s
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

end Chord
