module

public import FixedProof.Locate.Location
public import FixedProof.Step.Width
public import FixedProof.CutAtom

@[expose] public section

/-! The direction input of Theorem 56 at every admissible nearby cut. -/
open Finset LastTools LastClose
open scoped BigOperators RealInnerProductSpace

namespace Last

-- Prefix inner product for the location argument.
private lemma prefix_inner_eq {n j : ℕ} {a : Fin n → ℝ}
    (ha : ∑ y, a y = 0) (hj : j ≤ n) :
    ⟪-(WithLp.toLp 2 a : Eucl n), unitPref n j⟫ =
      -(∑ y ∈ univ.filter (fun y : Fin n => y.val < j), a y) / √((j : ℝ) * (1 - j / n)) := by
  have hN : ‖prefVec n j‖ = √((j : ℝ) * (1 - j / n)) := by
    rw [← norm_sq_prefVec hj, Real.sqrt_sq (norm_nonneg _)]
  rw [unitPref, real_inner_smul_right, inner_neg_left, inner_eucl, hN]
  simp only [prefVec_apply, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    ← sum_filter, ← sum_mul, ha, zero_mul, sub_zero]
  ring

/-- A location error of at most ε gives the same error for the negative
correlation with the normalized prefix indicator. -/
theorem location_contrast {n m : ℕ} (hm : 0 < m) (hmn : m < n) {a : Fin n → ℝ}
    (ha : ∑ y, a y = 0) {ε : ℝ}
    (hnear : ‖(WithLp.toLp 2 a : Eucl n) + unitPref n m‖ ≤ ε) :
    |-(∑ y ∈ univ.filter (fun y : Fin n => y.val < m), a y) /
      √((m : ℝ) * (1 - m / n)) - 1| ≤ ε := by
  let A : Eucl n := WithLp.toLp 2 a
  let u := unitPref n m
  have hu : ‖u‖ = 1 := norm_unitPref hm hmn
  have h := abs_real_inner_le_norm (-(A + u)) u
  rw [norm_neg, hu, mul_one] at h
  have e : ⟪-(A + u), u⟫ = ⟪-A, u⟫ - 1 := by
    rw [inner_neg_left, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, hu]
    ring
  rw [e, prefix_inner_eq ha hmn.le] at h
  exact h.trans hnear

/-- The full form of Theorem 56 applied at a checked cut. A small cut-quality
parameter ensures the exact neighborhood in its alignment conclusion. -/
theorem location_at_cut {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
        (∀ y, |Locate.dir x.d (ind x.F) y| ≤ C / √x.w) ∧
        Locate.E x.d (Locate.famD x.F (Locate.dir x.d (ind x.F))) ≤ C / √x.w ∧
        ‖(WithLp.toLp 2 (Locate.dir x.d (ind x.F)) : Eucl x.n) + unitPref x.n m‖ ≤ ε ∧
        |-(∑ y ∈ univ.filter (fun y : Fin x.n => y.val < m), Locate.dir x.d (ind x.F) y) /
          √((m : ℝ) * (1 - m / x.n)) - 1| ≤ ε := by
  obtain ⟨C, T₀, C0, H, limits⟩ := Locate.location_full hr hξ0 hξ1
  obtain ⟨T₁, δ, δ0, L⟩ := limits ε hε
  refine ⟨C, max T₀ T₁, δ / 2, C0, by positivity, ?_⟩
  intro x K₀ m K η hT hl hw hmn hη cut
  have hcard : (block x.n x.d (x.m K₀) K₀).card ≤ x.F.card :=
    x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl hmn)
  have uniform := H x.toData K₀ x.F ((le_max_left _ _).trans hT) hl hw
    x.largest.1 x.largest.2.1 x.shifted hcard
  have align := (L x.toData K₀ x.F ((le_max_right _ _).trans hT) hl hw
    x.largest.1 x.largest.2.1 x.shifted hcard).2.2
  have hm := align m ((relative_width_of_cut cut).trans (by linarith only [hη]))
  have ha : ∑ y : Fin x.n, Locate.dir x.d (ind x.F) y = 0 := by
    unfold Locate.dir
    rw [← sum_div, Locate.sum_cen _ x.n_pos, zero_div]
  have hmn' : m < x.n := by have := cut.N0; omega
  exact ⟨uniform.2.2.1, uniform.2.2.2, hm, location_contrast cut.m0 hmn' ha hm⟩

end Last
