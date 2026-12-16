module

public import EMC.Basic
public import FK.SquareParams

@[expose] public section

/-! Interpolation of the scalar certificate and the tangent estimate on the
third and fourth powers of the linear coefficients. -/

namespace FK
namespace Square
open EMC.Cert (κ d H3 H4 H22)
open EMC FK.Cert Finset

variable {p : Params} {a M lo hi : ℝ} {k m w : ℝ}

private lemma segment {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = l + s * (r - l) := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨(x-l)/(r-l), div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  ring

private lemma segment_neg {s x y : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hx : x < 0) (hy : y < 0) : (1 - s) * x + s * y < 0 := by
  rcases hs.eq_or_lt with h|h
  · simp [← h, hx]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hx.le)
    (mul_neg_of_pos_of_neg h hy)

/-- Interpolate the first-coefficient constraint. -/
lemma weight (hlo : 25*B1 k a lo < 17*wLo k a lo)
    (hhi : 25*B1 k a hi < 17*wLo k a hi) (hmLo : lo ≤ m) (hmHi : m ≤ hi)
    (hwLo : wLo k a m ≤ w) : 25 * B1 k a m < 17 * w := by
  suffices 25 * B1 k a m < 17 * wLo k a m by
    exact this.trans_le (mul_le_mul_of_nonneg_left hwLo (by norm_num))
  obtain ⟨s, hs, ht, rfl⟩ := segment hmLo hmHi
  apply sub_neg.mp
  convert segment_neg hs ht (sub_neg.mpr hlo) (sub_neg.mpr hhi) using 1
  unfold B1 wLo
  ring

set_option maxHeartbeats 1000000 in
private lemma along (sg : Signs p k a M lo hi) {s m₁ m₂ w₁ w₂ : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (h₁ : F p k a M m₁ w₁ < 0) (h₂ : F p k a M m₂ w₂ < 0) :
    F p k a M (m₁ + s * (m₂ - m₁)) (w₁ + s * (w₂ - w₁)) < 0 := by
  have h₀ : 0 ≤ 81 * (p.b)^2 * H22 k * s * (1-s) * (w₂-w₁)^2 := by
    have := sg.H22_pos
    have : 0 ≤ 1 - s := sub_nonneg.mpr ht
    positivity
  apply lt_of_le_of_lt _ (segment_neg hs ht h₁ h₂)
  rw [← sub_nonneg]
  convert h₀ using 1
  unfold F B2
  ring

/-- First interpolate in m along each sloped side, then vertically in w.
No strict separation of the endpoints is required. -/
lemma negative (sg : Signs p k a M lo hi) (hmLo : lo ≤ m) (hmHi : m ≤ hi)
    (hwLo : wLo k a m ≤ w) (hwHi : w ≤ wHi k a m) : F p k a M m w < 0 := by
  have h : F p k a M m (wLo k a m) < 0 ∧ F p k a M m (wHi k a m) < 0 := by
    obtain ⟨s, hs, ht, rfl⟩ := segment hmLo hmHi
    constructor
    · convert along sg hs ht sg.cornerLL sg.cornerHL using 2
      unfold wLo
      ring
    · convert along sg hs ht sg.cornerLH sg.cornerHH using 2
      unfold wHi
      ring
  obtain ⟨s, hs, ht, rfl⟩ := segment hwLo hwHi
  simpa only [sub_self, mul_zero, add_zero] using along sg hs ht h.1 h.2

variable {ι : Type*} [Fintype ι] {z : ι → ℝ} {i j : ι} {K B : ℝ}

/-- The quadratic tangent estimate, with weights K zᵢ². -/
lemma tangent (sg : Signs p k a M lo hi) (hK : 0 ≤ K) (hw : w = K * ∑ r, z r ^ 2)
    (h3 : K * (∑ r, z r ^ 3) ≤ M * w) :
    P3 p k * (K * ∑ r, z r ^ 3) + P4 p k * (K * ∑ r, z r ^ 4)
      ≤ (P3 p k * M + P4 p k * (M)^2) * w := by
  have hp : P4 p k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) sg.H4_neg.le
  have h4 : 0 ≤ K * (∑ r, z r ^ 4) - 2 * M * (K * ∑ r, z r ^ 3) + (M)^2 * w := by
    rw [hw]
    convert mul_nonneg hK (show 0 ≤ ∑ r, (z r ^ 4 - 2 * M * z r ^ 3 + (M)^2 * z r ^ 2) by
      apply sum_nonneg
      intro r _
      convert mul_nonneg (sq_nonneg (z r)) (sq_nonneg (z r - M)) using 1
      ring) using 1
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  linarith only [mul_nonpos_of_nonpos_of_nonneg hp h4,
    mul_le_mul_of_nonneg_left h3 sg.slope.le]

end Square
end FK
