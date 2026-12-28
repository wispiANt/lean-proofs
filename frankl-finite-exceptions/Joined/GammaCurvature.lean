module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace Diffuse

def gammaN₁ (x : ℝ) : ℝ := Real.exp x - x - 1

def gammaN₂ (x : ℝ) : ℝ := 1 + (x - 1) * Real.exp x

theorem gammaN₁_pos {x : ℝ} (hx : x ≠ 0) : 0 < gammaN₁ x := by
  unfold gammaN₁
  linarith [Real.add_one_lt_exp hx]

theorem gammaN₂_eq (x : ℝ) : gammaN₂ x = Real.exp x * gammaN₁ (-x) := by
  unfold gammaN₁ gammaN₂
  rw [mul_sub, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

theorem gammaN₂_pos {x : ℝ} (hx : x ≠ 0) : 0 < gammaN₂ x := by
  rw [gammaN₂_eq]
  exact mul_pos (Real.exp_pos _) (gammaN₁_pos (neg_ne_zero.mpr hx))

private def gammaRational (z : ℝ) : ℝ :=
  (z + 1) * (z ^ 3 - 1) / (3 * (z ^ 3 + z)) - Real.log z

private theorem gammaRational_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt gammaRational
      ((z - 1) ^ 4 * (z ^ 2 + z + 1) / (3 * z ^ 2 * (z ^ 2 + 1) ^ 2)) z := by
  have hn := ((hasDerivAt_id z).add_const 1).mul (((hasDerivAt_id z).pow 3).sub_const 1)
  have hd := (((hasDerivAt_id z).pow 3).add (hasDerivAt_id z)).const_mul 3
  have hd₀ : (3 * (z ^ 3 + z) : ℝ) ≠ 0 := by positivity
  have h := (hn.div hd hd₀).sub (Real.hasDerivAt_log hz.ne')
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, id_eq, Nat.reduceSub, one_mul, mul_one]
    field_simp [hz.ne', show z ^ 2 + 1 ≠ 0 by positivity, show z ^ 3 + z ≠ 0 by positivity]
    ring

/-- The curvature comparison follows from an elementary rational bound for
`log`, after substituting `z = exp (x/3)`. -/
theorem gamma_crossing_strict {x : ℝ} (hx : 0 < x) :
    gammaN₂ x < Real.exp (x / 3) * gammaN₁ x := by
  have hm : StrictMonoOn gammaRational (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro z hz
      exact (gammaRational_deriv (zero_lt_one.trans_le hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(gammaRational_deriv (zero_lt_one.trans hz)).deriv]
      have hz₀ : 0 < z := zero_lt_one.trans hz
      have : 0 < z - 1 := sub_pos.mpr hz
      positivity
  let z := Real.exp (x / 3)
  have hz : 1 < z := by dsimp [z]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have h := hm (show (1 : ℝ) ∈ Ici 1 by exact mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz
  have h0 : gammaRational 1 = 0 := by norm_num [gammaRational]
  rw [h0, gammaRational, sub_pos] at h
  have hlog : Real.log z = x / 3 := Real.log_exp _
  have hpow : Real.exp x = z ^ 3 := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hlog, lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (z ^ 3 + z))] at h
  rw [gammaN₁, gammaN₂, hpow]
  change 1 + (x - 1) * z ^ 3 < z * (z ^ 3 - x - 1)
  linarith only [show x * (z ^ 3 + z) < (z + 1) * (z ^ 3 - 1) by
    calc
      _ = x / 3 * (3 * (z ^ 3 + z)) := by ring
      _ < _ := h]

theorem gammaN₁_deriv (x : ℝ) : HasDerivAt gammaN₁ (Real.exp x - 1) x := by
  convert ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1 using 1
  · rfl

theorem gammaN₂_deriv (x : ℝ) : HasDerivAt gammaN₂ (x * Real.exp x) x := by
  unfold gammaN₂
  convert (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).const_add 1 using 1
  · rfl
  · simp only [id_eq, one_mul]
    ring

def gammaLogRatio (b x : ℝ) : ℝ :=
  (1 - b) * x + Real.log (gammaN₁ x) - Real.log (gammaN₂ x)

private theorem gammaLogRatio_deriv {b x : ℝ} (hx : 0 < x) :
    HasDerivAt (gammaLogRatio b)
      (1 - b + (Real.exp x - 1) / gammaN₁ x - x * Real.exp x / gammaN₂ x) x := by
  unfold gammaLogRatio
  exact (((hasDerivAt_const_mul (1 - b)).add
    ((gammaN₁_deriv x).log (gammaN₁_pos hx.ne').ne')).sub
    ((gammaN₂_deriv x).log (gammaN₂_pos hx.ne').ne'))

theorem gammaLogRatio_deriv2 {b x : ℝ} (hx : 0 < x) :
    deriv (deriv (gammaLogRatio b)) x =
      -(gammaN₂ x) / gammaN₁ x ^ 2 + Real.exp x * gammaN₁ x / gammaN₂ x ^ 2 := by
  have h1 := gammaN₁_pos hx.ne'
  have h2 := gammaN₂_pos hx.ne'
  let f (t : ℝ) := 1 - b + (Real.exp t - 1) / gammaN₁ t - t * Real.exp t / gammaN₂ t
  have heq : deriv (gammaLogRatio b) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (gammaLogRatio_deriv (b := b) ht).deriv
  rw [heq.deriv_eq]
  have ha := ((Real.hasDerivAt_exp x).sub_const 1).div (gammaN₁_deriv x) h1.ne'
  have hb := ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).div (gammaN₂_deriv x) h2.ne'
  have h := (((hasDerivAt_const x (1 - b)).add ha).sub hb).deriv
  change deriv f x = _
  change deriv ((fun _ => 1 - b) + (fun t => Real.exp t - 1) / gammaN₁ -
    id * Real.exp / gammaN₂) x = _
  rw [h]
  simp only [id_eq, Pi.mul_apply, one_mul, zero_add]
  field_simp [h1.ne', h2.ne']
  unfold gammaN₁ gammaN₂
  ring

theorem gammaLogRatio_deriv2_pos {b x : ℝ} (hx : 0 < x) :
    0 < deriv (deriv (gammaLogRatio b)) x := by
  rw [gammaLogRatio_deriv2 hx]
  have h1 := gammaN₁_pos hx.ne'
  have h2 := gammaN₂_pos hx.ne'
  have h := pow_lt_pow_left₀ (gamma_crossing_strict hx) h2.le (by decide : (3 : ℕ) ≠ 0)
  rw [mul_pow, ← Real.exp_nat_mul] at h
  norm_num at h
  rw [show 3 * (x / 3) = x by ring] at h
  rw [neg_div, neg_add_eq_sub, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = gammaN₂ x ^ 3 := by ring
    _ < Real.exp x * gammaN₁ x ^ 3 := h
    _ = _ := by ring

theorem gammaLogRatio_cont_at_pos {b x : ℝ} (hx : 0 < x) :
    ContinuousAt (gammaLogRatio b) x :=
  (gammaLogRatio_deriv hx).continuousAt

end Diffuse
