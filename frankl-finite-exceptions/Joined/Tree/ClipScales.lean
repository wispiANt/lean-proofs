module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- Finite form of the two clip-scale bounds in §26.2. Here `R` is
the inflation factor `A₁ ^ (1/50)`. The bound `M ≤ 8 q s R`
allows for a ceiling in the choice of `L` when `s * R ≥ 1`. -/
theorem growingClip_scale (s H K q R M C : ℝ)
    (hs : 0 < s) (hH : 0 ≤ H) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hclip : M ≤ 8 * q * s * R)
    (hwidth : 1 / K ≤ C * H^2) :
    let B := 1 + H * s^2
    let A := s / B
    H * M ≤ 8 * q * R / A ∧
      M^3 / K ≤ 512 * C * q^3 * R^3 * (H * s) * B := by
  let B := 1 + H * s^2
  let A := s / B
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := div_pos hs hB
  have hslope : H * s ≤ 1 / A := by
    rw [le_div_iff₀ hA]
    change H * s * (s / B) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ hB, one_mul]
    dsimp [B]
    nlinarith
  have hterm : H^2 * s^3 ≤ (H * s) * B := by
    dsimp [B]
    nlinarith [mul_nonneg hH hs.le]
  constructor
  · calc
      H * M ≤ H * (8 * q * s * R) := mul_le_mul_of_nonneg_left hclip hH
      _ = (8 * q * R) * (H * s) := by ring
      _ ≤ (8 * q * R) * (1 / A) :=
        mul_le_mul_of_nonneg_left hslope (by positivity)
      _ = _ := by ring
  · change M^3 / K ≤ 512 * C * q^3 * R^3 * (H * s) * B
    calc
      _ = M^3 * (1 / K) := by ring
      _ ≤ M^3 * (C * H^2) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ ≤ (8 * q * s * R)^3 * (C * H^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hclip 3) (by positivity)
      _ = (512 * C * q^3 * R^3) * (H^2 * s^3) := by ring
      _ ≤ (512 * C * q^3 * R^3) * ((H * s) * B) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = _ := by ring

/-- Exact scaling of the extra term in the clipped moment bound,
with exponent `p = h - 1`. -/
theorem growingClip_tail_scale (s H q R M : ℝ) (p : ℕ)
    (hs : 0 < s) (hH : 0 ≤ H) (hM : 0 ≤ M) (hclip : M ≤ 8 * q * s * R) :
    let B := 1 + H * s^2
    let A := s / B
    B * M^p ≤ s^(p + 1) * (8 * q * R)^p / A := by
  let B := 1 + H * s^2
  let A := s / B
  have hB : 0 < B := by dsimp [B]; positivity
  change B * M^p ≤ s^(p + 1) * (8 * q * R)^p / A
  calc
    _ ≤ B * (8 * q * s * R)^p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hclip _) hB.le
    _ = B * ((8 * q * R) * s)^p := by rw [show 8 * q * s * R = (8 * q * R) * s by ring]
    _ = s^(p + 1) * (8 * q * R)^p / A := by
      rw [mul_pow, pow_succ, show A = s / B by rfl, div_div_eq_mul_div]
      field_simp

end WindowTree
