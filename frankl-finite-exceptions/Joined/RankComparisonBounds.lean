module

public import Joined.RankRatioBounds
public import Joined.RankTail

@[expose] public section

open Window

namespace WindowRanks

set_option maxHeartbeats 800000 in
/-- Algebra of the outer comparison in §22.3(4). For smaller j the
quadratic cost absorbs the linear tilt up to a term depending on
`K * ell^2`. For larger j the cost is linear in j. -/
theorem outer_rank_exponent (k j l ell c q : ℝ)
    (hk : 0 < k) (hj : 0 ≤ j) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hk₁ : 1 ≤ k)
    (he : 0 ≤ ell) (hq : 1 ≤ q) (hlj : l * q ≤ j)
    (hlk : l ≤ k) (hcq : 16 * c ≤ q^2)
    (hsmall : 2 * ell + 2 * c / q ≤ 1 / 8) :
    ell * (j + l) + c * (l + l^2) / k -
      j / 4 * Real.log (1 + j / k) ≤ c + 16 * k * ell^2 := by
  have hq₀ : 0 < q := by linarith
  have hlq := (le_div_iff₀ hq₀).mpr hlj
  have hlj' : l ≤ j := by nlinarith only [hlj, mul_le_mul_of_nonneg_right hq hl]
  have helj : ell * (j + l) ≤ 2 * ell * j := by nlinarith only [mul_le_mul_of_nonneg_left hlj' he]
  have hgeom : 2 * (j / k) / (j / k + 2) ≤ Real.log (1 + j / k) :=
    Real.le_log_one_add_of_nonneg (div_nonneg hj hk.le)
  by_cases H : j ≤ k
  · have hCost : j / (2 * k) ≤ Real.log (1 + j / k) := by
      refine le_trans ?_ hgeom
      have h₁ : j / k ≤ 1 := (div_le_one hk).mpr H
      have h₂ : j / (2 * k) * (j / k + 2) ≤ 2 * (j / k) := by
        have := mul_le_mul_of_nonneg_left (show j / k + 2 ≤ 4 by linarith only [h₁])
          (show 0 ≤ j / (2 * k) by positivity)
        linarith only [this, show j / (2 * k) * 4 = 2 * (j / k) by ring]
      exact (le_div_iff₀ (by positivity : 0 < j / k + 2)).mpr h₂
    have hdiff : c * l / k ≤ c := by
      apply (div_le_iff₀ hk).mpr
      exact mul_le_mul_of_nonneg_left hlk hc
    have hs : 16 * c * l^2 ≤ j^2 := by
      have hco := mul_le_mul_of_nonneg_right hcq (sq_nonneg l)
      have hsq := pow_le_pow_left₀ (mul_nonneg hl hq₀.le) hlj 2
      nlinarith only [hco, hsq]
    have hsq' : c * l^2 / k ≤ j^2 / (16 * k) := by
      apply (div_le_div_iff₀ hk (by positivity : 0 < 16 * k)).mpr
      have := mul_le_mul_of_nonneg_right hs hk.le
      linarith only [this, show c * l^2 * (16 * k) = (16 * c * l^2) * k by ring]
    have hcomb : c * (l + l^2) / k ≤ c + j^2 / (16 * k) := by
      rw [show c * (l + l^2) / k = c * l / k + c * l^2 / k by ring]
      exact add_le_add hdiff hsq'
    have hcost' : j^2 / (8 * k) ≤ j / 4 * Real.log (1 + j / k) := by
      calc
        _ = j / 4 * (j / (2 * k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCost (by positivity)
    have hsquare : 2 * ell * j - j^2 / (16 * k) ≤ 16 * k * ell^2 := by
      have hh := div_nonneg (sq_nonneg (j - 16 * k * ell)) (show 0 ≤ 16 * k by positivity)
      calc
        _ = 16 * k * ell^2 - (j - 16 * k * ell)^2 / (16 * k) := by
          field_simp [hk.ne']
          ring
        _ ≤ _ := sub_le_self _ hh
    linarith only [hcomb, helj, hcost', hsquare, show j^2 / (8 * k) = 2 * (j^2 / (16 * k)) by ring]
  · have hCost : (1 / 2 : ℝ) ≤ Real.log (1 + j / k) := by
      refine le_trans ?_ hgeom
      have hjk : (1 : ℝ) ≤ j / k := (le_div_iff₀ hk).mpr (by linarith)
      exact (le_div_iff₀ (by positivity : 0 < j / k + 2)).mpr (by linarith only [hjk])
    have hcost' : j / 8 ≤ j / 4 * Real.log (1 + j / k) := by
      have hh := mul_le_mul_of_nonneg_left hCost (show 0 ≤ j / 4 by positivity)
      linarith only [hh]
    have hl' : l + l^2 ≤ 2 * l * k := by
      nlinarith only [mul_le_mul_of_nonneg_left hlk hl, mul_le_mul_of_nonneg_left hk₁ hl]
    have hcomp : c * (l + l^2) / k ≤ (2 * c / q) * j := by
      calc
        _ ≤ (c * (2 * l * k)) / k := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl' hc) hk.le
        _ = (2 * c) * l := by field_simp [hk.ne']
        _ ≤ (2 * c) * (j / q) := mul_le_mul_of_nonneg_left hlq (by positivity)
        _ = _ := by ring
    have hts := mul_le_mul_of_nonneg_right hsmall hj
    have hh : ell * (j + l) + c * (l + l^2) / k -
        j / 4 * Real.log (1 + j / k) ≤ 0 := by
      linarith only [helj, hcomp, hts, hcost']
    exact hh.trans (by positivity)


/-- Away from the inner window the same outer calculation is
nonpositive up to a fixed constant, even for unbounded ell * P. -/
theorem outer_rank_exponent_large (k j l ell c q : ℝ)
    (hk : 0 < k) (hk₁ : 1 ≤ k) (hj : 0 ≤ j) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (he : 0 ≤ ell) (hq : 1 ≤ q) (hlj : l * q ≤ j)
    (hlk : l ≤ k) (hcq : 16 * c ≤ q^2)
    (hsmall : 2 * ell + 2 * c / q ≤ 1 / 8) (hwide : 32 * k * ell ≤ j) :
    ell * (j + l) + c * (l + l^2) / k -
      j / 4 * Real.log (1 + j / k) ≤ c := by
  by_cases H : k < j
  · have hq₀ : 0 < q := by linarith
    have hlq := (le_div_iff₀ hq₀).mpr hlj
    have hLog : (1 / 2 : ℝ) ≤ Real.log (1 + j / k) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg (div_nonneg hj hk.le))
      have hjk : (1 : ℝ) ≤ j / k := (le_div_iff₀ hk).mpr (by simpa using H.le)
      exact (le_div_iff₀ (by positivity : 0 < j / k + 2)).mpr (by linarith only [hjk])
    have hjl : l ≤ j := by nlinarith only [hlj, mul_le_mul_of_nonneg_right hq hl]
    have h₁ : ell * (j + l) ≤ 2 * ell * j := by nlinarith only [mul_le_mul_of_nonneg_left hjl he]
    have h₂ : c * (l + l^2) / k ≤ (2 * c / q) * j := by
      have hl' : l + l^2 ≤ 2 * l * k := by
        nlinarith only [mul_le_mul_of_nonneg_left hlk hl, mul_le_mul_of_nonneg_left hk₁ hl]
      calc
        _ ≤ (c * (2 * l * k)) / k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hc) hk.le
        _ = (2 * c) * l := by field_simp [hk.ne']
        _ ≤ (2 * c) * (j / q) := mul_le_mul_of_nonneg_left hlq (by positivity)
        _ = _ := by ring
    have h₃ := mul_le_mul_of_nonneg_right hsmall hj
    have h₄ := mul_le_mul_of_nonneg_left hLog (show 0 ≤ j / 4 by positivity)
    linarith only [h₁, h₂, h₃, h₄, hc]
  · have hCost : j / (2 * k) ≤ Real.log (1 + j / k) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg (div_nonneg hj hk.le))
      have h₁ : j / k ≤ 1 := (div_le_one hk).mpr (le_of_not_gt H)
      apply (le_div_iff₀ (by positivity : 0 < j / k + 2)).mpr
      have := mul_le_mul_of_nonneg_left (show j / k + 2 ≤ 4 by linarith only [h₁])
        (show 0 ≤ j / (2 * k) by positivity)
      linarith only [this, show j / (2 * k) * 4 = 2 * (j / k) by ring]
    have hjl : l ≤ j := by nlinarith only [hlj, mul_le_mul_of_nonneg_right hq hl]
    have h₁ : ell * (j + l) ≤ 2 * ell * j := by nlinarith only [mul_le_mul_of_nonneg_left hjl he]
    have h₂ : c * l / k ≤ c := (div_le_iff₀ hk).mpr (mul_le_mul_of_nonneg_left hlk hc)
    have h₃ : 16 * c * l^2 ≤ j^2 := by
      have hco := mul_le_mul_of_nonneg_right hcq (sq_nonneg l)
      have hsq := pow_le_pow_left₀ (mul_nonneg hl (by linarith only [hq])) hlj 2
      nlinarith only [hco, hsq]
    have h₄ : c * l^2 / k ≤ j^2 / (16 * k) := by
      apply (div_le_div_iff₀ hk (by positivity : 0 < 16 * k)).mpr
      have := mul_le_mul_of_nonneg_right h₃ hk.le
      linarith only [this, show c * l^2 * (16 * k) = (16 * c * l^2) * k by ring]
    have h₅ : 2 * ell * j ≤ j^2 / (16 * k) := by
      apply (le_div_iff₀ (by positivity : 0 < 16 * k)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hwide hj]
    have h₆ : j^2 / (8 * k) ≤ j / 4 * Real.log (1 + j / k) := by
      calc
        _ = j / 4 * (j / (2 * k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCost (by positivity)
    rw [show c * (l + l^2) / k = c * l / k + c * l^2 / k by ring]
    linarith only [h₁, h₂, h₄, h₅, h₆, show j^2 / (8 * k) = 2 * (j^2 / (16 * k)) by ring]

/-- In the strong-drift inner window, the loss of comparison with
the lower rank is paid by one copy of the tilted upper growth. -/
theorem inner_rank_exponent (k j l ell c q : ℝ)
    (hk : 0 < k) (hl : 0 ≤ l) (hc : 0 ≤ c) (he : 0 ≤ ell)
    (hq : 1 ≤ q) (hlj : l * q ≤ j) (hwidth : j ≤ 32 * k * ell)
    (hscale : 1 / k ≤ ell)
    (hlarge : 1 + c + 32 * c / q ≤ q) :
    ell * l + c * (l + l^2) / k ≤ ell * j := by
  have hq₀ : 0 < q := by linarith
  have hlq := (le_div_iff₀ hq₀).mpr hlj
  have h₁ : c * l / k ≤ (ell * c) * l := by
    have h := mul_le_mul_of_nonneg_right hscale (mul_nonneg hc hl)
    linarith only [h, show c * l / k = (1 / k) * (c * l) by ring,
      show (ell * c) * l = ell * (c * l) by ring]
  have h₂ : l / k ≤ 32 * ell / q := by
    apply (div_le_div_iff₀ hk hq₀).mpr
    linarith only [hlj, hwidth, show k * (32 * ell) = 32 * k * ell by ring]
  have h₃ : c * l^2 / k ≤ (32 * c / q) * ell * l := by
    calc
      _ = (l / k) * (c * l) := by ring
      _ ≤ (32 * ell / q) * (c * l) := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hc hl)
      _ = _ := by ring
  have h₄ := mul_le_mul_of_nonneg_right hlarge (mul_nonneg he hl)
  have h₅ := mul_le_mul_of_nonneg_left hlj he
  rw [show c * (l + l^2) / k = c * l / k + c * l^2 / k by ring]
  nlinarith only [h₁, h₃, h₄, h₅, show (32 * c / q) * ell * l = (32 * c / q) * (ell * l) by ring]

end WindowRanks
