module

public import Joined.BinomialMode
public import Joined.ReverseCrossing

@[expose] public section

open Real

namespace WindowRanks

/-- Uniform quadratic log-mgf bound for the centered Bernoulli variable. -/
theorem bernoulliLogMGF_bounds (p tilt : ℝ) (hp : p ∈ Set.Icc 0 1) (ht : |tilt| ≤ 1) :
    0 ≤ bernoulliLogMGF p tilt ∧ bernoulliLogMGF p tilt ≤ p * tilt^2 := by
  let x := -tilt * p
  let y := tilt * (1 - p)
  let Z := (1 - p) * Real.exp x + p * Real.exp y
  have hxp : |x| ≤ 1 := by
    unfold x
    rw [abs_mul, abs_neg, abs_of_nonneg hp.1]
    exact (mul_le_mul ht hp.2 hp.1 (by norm_num)).trans_eq (by norm_num)
  have hyp : |y| ≤ 1 := by
    unfold y
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
    have hp' : 1 - p ≤ 1 := by linarith [hp.1]
    exact (mul_le_mul ht hp' (sub_nonneg.mpr hp.2) (by norm_num)).trans_eq (by norm_num)
  have hl₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (sub_nonneg.mpr hp.2)
  have hl₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hp.1
  have hZ₀ : 1 ≤ Z := by
    dsimp only [Z]
    dsimp only [x, y] at hl₁ hl₂ ⊢
    linarith only [hl₁, hl₂]
  have hu₁ : Real.exp x ≤ 1 + x + x^2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hxp)).2]
  have hu₂ : Real.exp y ≤ 1 + y + y^2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hyp)).2]
  have hh₁ := mul_le_mul_of_nonneg_left hu₁ (sub_nonneg.mpr hp.2)
  have hh₂ := mul_le_mul_of_nonneg_left hu₂ hp.1
  have hZ₁ : Z - 1 ≤ p * tilt^2 := by
    dsimp only [Z]
    dsimp only [x, y] at hh₁ hh₂ ⊢
    nlinarith only [hh₁, hh₂, sq_nonneg (p * tilt)]
  change 0 ≤ Real.log Z ∧ Real.log Z ≤ p * tilt^2
  exact ⟨Real.log_nonneg hZ₀, (Real.log_le_sub_one_of_pos (by linarith)).trans hZ₁⟩

/-- Tilting a small Bernoulli rate by a bounded factor preserves its
order of magnitude, including when the tilt is negative. -/
theorem tiltedRate_comparable (p tilt : ℝ) (hp : p ∈ Set.Icc 0 1) (ht : |tilt| ≤ 1 / 2) :
    p / 2 ≤ tiltedRate p tilt ∧ tiltedRate p tilt ≤ 2 * p := by
  have htl : -(1 / 2 : ℝ) ≤ -tilt := by linarith [(abs_le.mp ht).2]
  have hth : -tilt ≤ (1 / 2 : ℝ) := by linarith [(abs_le.mp ht).1]
  have hel : (1 / 2 : ℝ) ≤ Real.exp (-tilt) := by
    linarith [Real.add_one_le_exp (-tilt)]
  have heh : Real.exp (-tilt) ≤ 2 := by
    apply (Real.exp_le_exp.mpr hth).trans
    calc
      Real.exp (1 / 2) ≤ 1 / (1 - 1 / 2) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  let Z := p + (1 - p) * Real.exp (-tilt)
  have hZₗ : (1 / 2 : ℝ) ≤ Z := by
    have := mul_le_mul_of_nonneg_left hel (sub_nonneg.mpr hp.2)
    dsimp [Z]
    linarith [hp.1]
  have hZᵤ : Z ≤ 2 := by
    have := mul_le_mul_of_nonneg_left heh (sub_nonneg.mpr hp.2)
    dsimp [Z]
    linarith [hp.1]
  have heq : tiltedRate p tilt = p / Z := by
    have he : Real.exp (-tilt * p) =
        Real.exp (tilt * (1 - p)) * Real.exp (-tilt) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpZ : 0 < Z := by linarith
    unfold tiltedRate bernoulliLogMGF
    rw [he, Real.exp_log (by
      have h : (1 - p) * (Real.exp (tilt * (1 - p)) * Real.exp (-tilt)) +
          p * Real.exp (tilt * (1 - p)) = Real.exp (tilt * (1 - p)) * Z := by
        unfold Z; ring
      rw [h]; positivity)]
    rw [show (1 - p) * (Real.exp (tilt * (1 - p)) * Real.exp (-tilt)) +
      p * Real.exp (tilt * (1 - p)) = Real.exp (tilt * (1 - p)) * Z by unfold Z; ring]
    field_simp
  rw [heq]
  constructor
  · exact div_le_div_of_nonneg_left hp.1 (by linarith) hZᵤ
  · apply (div_le_iff₀ (show 0 < Z by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hZₗ hp.1]

/-- The fully normalized original-order crossing estimate, including
uniform bounds on the remaining binomial atoms in both halves. -/
theorem normalized_original_crossing :
    ∃ C : ℝ, 0 < C ∧ ∀ (M x : ℕ), x ≤ M →
      ∀ (rate tilt slack slope : ℝ), 0 < rate → rate ≤ 1 / 8 →
        8 ≤ (M : ℝ) * rate → |tilt| ≤ 1 / 2 → bernoulliLogMGF rate tilt ≤ slope →
        ((endpointHits M x (fun y c =>
          tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
            tilt * ((c : ℝ) - rate * y))).card : ℝ) *
          rate^x * (1 - rate)^(M - x) ≤
          (C / Real.sqrt ((M : ℝ) * rate)) *
            Real.exp (-tilt * ((x : ℝ) - rate * M) + slack) := by
  obtain ⟨C, hC, hbin⟩ := endpointAtom_small_rate_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro M x hx rate tilt slack slope hp hp8 hmean ht hslope
  have hp1 : rate ∈ Set.Icc 0 1 := ⟨hp.le, by linarith⟩
  have hM : 0 < M := by
    by_contra h
    have he : M = 0 := by omega
    norm_num [he] at hmean
  have hroot : 0 < Real.sqrt ((M : ℝ) * rate) := Real.sqrt_pos.mpr (by linarith)
  let bound := 2 * C / Real.sqrt ((M : ℝ) * rate)
  have hbound (q : ℝ) (hq : rate / 2 ≤ q) (hqu : q ≤ 1 / 4) (y k : ℕ) (hy : y ≤ M / 2) :
      endpointAtom (M - y) k q ≤ bound := by
    have hyM : y ≤ M := hy.trans (Nat.div_le_self ..)
    have hy2 : 2 * (y : ℝ) ≤ M := by exact_mod_cast (show 2 * y ≤ M by omega)
    have hh : (M : ℝ) * rate ≤ 4 * ((M - y : ℕ) : ℝ) * q := by
      rw [Nat.cast_sub hyM]
      have h₁ := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ ((M : ℝ) - y) by linarith)
      have h₂ := mul_le_mul_of_nonneg_right (show (M : ℝ) ≤ 2 * ((M : ℝ) - y) by linarith) hp.le
      nlinarith only [h₁, h₂]
    have hmean' : 2 ≤ ((M - y : ℕ) : ℝ) * q := by linarith
    have hq' : 0 < q := by linarith
    have hatom := hbin (M - y) k q hq' hqu hmean'
    have hsqrt : Real.sqrt ((M : ℝ) * rate) ≤ 2 * Real.sqrt (((M - y : ℕ) : ℝ) * q) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith only [hh])
    have hz : 0 ≤ endpointAtom (M - y) k q := by
      unfold endpointAtom
      have hq'' : 0 ≤ 1 - q := by linarith
      positivity
    apply (le_div_iff₀ hroot).mpr
    have hb := mul_le_mul_of_nonneg_left hsqrt hz
    linarith only [hb, hatom]
  obtain ⟨hql, hqu⟩ := tiltedRate_comparable rate tilt hp1 ht
  have h' := original_crossing_atom hM hx rate tilt slack slope hp1 hslope
    (show 0 ≤ bound by positivity) (show 0 ≤ bound by positivity)
    (hbound rate (by linarith) (by linarith))
    (hbound (tiltedRate rate tilt) hql (by linarith))
  rw [show 4 * C / Real.sqrt ((M : ℝ) * rate) = bound + bound by unfold bound; ring]
  exact h'

end WindowRanks
