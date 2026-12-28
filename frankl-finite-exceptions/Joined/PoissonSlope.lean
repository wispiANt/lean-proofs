module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! The common supporting slope in the first variation of §5.1. -/

open Set

namespace Diffuse

/-- A cone of first variations below the maximum of two linear functions
is below one linear function with slope in the interval between them. -/
theorem poisson_first_variation_slope (K : Set (ℝ × ℝ)) (a b : ℝ) (hab : a ≤ b)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ x ∈ K, c • x ∈ K)
    (hbound : ∀ x ∈ K, x.2 ≤ max (-a * x.1) (-b * x.1)) :
    ∃ L ∈ Icc a b, ∀ x ∈ K, x.2 ≤ -L * x.1 := by
  let S : Set ℝ := insert a {L | ∃ x ∈ K, x.1 < 0 ∧ L = x.2 / -x.1}
  have ha : a ∈ S := mem_insert _ _
  have hs : ∀ L ∈ S, L ≤ b := by
    intro L hL
    rcases mem_insert_iff.mp hL with rfl | ⟨x, hx, hx₀, rfl⟩
    · exact hab
    · have h := hbound x hx
      rw [max_eq_right (mul_le_mul_of_nonpos_right (neg_le_neg hab) hx₀.le)] at h
      exact (div_le_iff₀ (neg_pos.mpr hx₀)).mpr (by linarith)
  have hne : S.Nonempty := ⟨a, ha⟩
  have hb : BddAbove S := ⟨b, hs⟩
  refine ⟨sSup S, ⟨le_csSup hb ha, csSup_le hne hs⟩, fun x hx => ?_⟩
  rcases lt_trichotomy x.1 0 with hx₀ | hx₀ | hx₀
  · have h : x.2 / -x.1 ≤ sSup S := le_csSup hb (mem_insert_of_mem _ ⟨x, hx, hx₀, rfl⟩)
    have h' := (div_le_iff₀ (neg_pos.mpr hx₀)).mp h
    linarith
  · simpa [hx₀] using hbound x hx
  · have hS : ∀ L ∈ S, L ≤ -x.2 / x.1 := by
      intro L hL
      apply (le_div_iff₀ hx₀).mpr
      rcases mem_insert_iff.mp hL with rfl | ⟨y, hy, hy₀, rfl⟩
      · have h := hbound x hx
        rw [max_eq_left (mul_le_mul_of_nonneg_right (neg_le_neg hab) hx₀.le)] at h
        linarith
      · have hk := hadd _ (hsmul (-y.1) (neg_pos.mpr hy₀) x hx) _
          (hsmul x.1 hx₀ y hy)
        have hz : ((-y.1) • x + x.1 • y).1 = 0 := by
          change (-y.1) * x.1 + x.1 * y.1 = 0
          ring
        have h := hbound _ hk
        rw [hz, mul_zero, mul_zero, max_self] at h
        change (-y.1) * x.2 + x.1 * y.2 ≤ 0 at h
        rw [div_mul_eq_mul_div, div_le_iff₀ (neg_pos.mpr hy₀)]
        nlinarith
    have h := (le_div_iff₀ hx₀).mp (csSup_le hne hS)
    linarith

/-- At a maximizer, the supporting functional vanishes in every direction
available with both signs. -/
theorem poisson_first_variation_equality (K : Set (ℝ × ℝ)) {L : ℝ}
    (hL : ∀ x ∈ K, x.2 ≤ -L * x.1) {x : ℝ × ℝ}
    (hx : x ∈ K) (hneg : -x ∈ K) : x.2 = -L * x.1 := by
  have h := hL (-x) hneg
  change -x.2 ≤ -L * -x.1 at h
  exact (hL x hx).antisymm (by linarith)

end Diffuse
