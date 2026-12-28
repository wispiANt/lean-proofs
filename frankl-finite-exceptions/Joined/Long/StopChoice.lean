module

public import Joined.Long.MassUniform

@[expose] public section

open Finset Filter Window WindowRanks MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace WindowLong

/-- Near the centre the Gaussian value is at least `1 - 4τ²`, if `χ = 1` on `[-1,1]`. -/
theorem localLimit_lower {χ : ℝ → ℝ} (hc : Continuous χ) (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (h1 : ∀ x, |x| ≤ 1 → χ x = 1) {a₀ τ x : ℝ} (ha : a₀ ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 1/2) :
    1 - 4 * τ^2 ≤ localLimit χ a₀ τ x := by
  have hy : |(1 - a₀) * x| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (by linarith [ha.2])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans hx
  have hpt (t : ℝ) : 1 - 4 * t^2 ≤ χ ((1 - a₀) * x + t) := by
    by_cases ht : |t| ≤ 1/2
    · rw [h1 _ ((abs_add_le _ _).trans (by linarith))]
      nlinarith only [sq_nonneg t]
    · have h2 : (1/2)^2 ≤ |t|^2 := pow_le_pow_left₀ (by norm_num) (not_le.mp ht).le 2
      rw [sq_abs] at h2
      linarith [(h01 ((1 - a₀) * x + t)).1]
  have hsq : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have hi1 : Integrable (fun z : ℝ => 1 - 4 * (τ * z)^2) (gaussianReal 0 1) := by
    have : (fun z : ℝ => 1 - 4 * (τ * z)^2) = fun z => 1 - 4 * τ^2 * z^2 := by funext z; ring
    rw [this]; exact (integrable_const 1).sub (hsq.const_mul _)
  have hi2 : Integrable (fun z : ℝ => χ ((1 - a₀) * x + τ * z)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 ((1 - a₀) * x + τ * z)).1], (h01 _).2⟩
  have hvar : ∫ z, z^2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa using h
  have h := integral_mono hi1 hi2 fun z => hpt (τ * z)
  refine le_trans (le_of_eq ?_) h
  have e : (fun z : ℝ => 1 - 4 * (τ * z)^2) = fun z => 1 - 4 * τ^2 * z^2 := by funext z; ring
  rw [e, integral_sub (integrable_const 1) (hsq.const_mul _), integral_const_mul, hvar]
  simp

/-- The variance of the local mass is `O(S²/K)`. -/
theorem localVariance_le {a : Parameters} (b : Split a) {cI : Fin b.m → ℝ} {cO : Fin b.N → ℝ}
    {P E : ℝ} (hP : P^2 = b.K) (hK : 0 < b.K) (hm : 9 * b.K ≤ b.m) (hN : 9 * b.g ≤ b.N)
    (h1 : b.K * meanSquare cI ≤ E) (h2 : b.g * meanSquare cO ≤ E) :
    0 ≤ localVariance b cI cO P ∧ localVariance b cI cO P ≤ 2 * E / b.K := by
  have hK' : (0:ℝ) < b.K := by exact_mod_cast hK
  have part {n k : ℕ} {d : Fin n → ℝ} (hn : 9 * k ≤ n) (h : k * meanSquare d ≤ E) :
      0 ≤ centralFactor n k * meanSquare d ∧ centralFactor n k * meanSquare d ≤ E := by
    have hθ := mean_square_nonneg (c := d)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [centralFactor, Nat.cast_zero, zero_mul, zero_div] at h ⊢
      exact ⟨le_rfl, h⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hn' : 9 * (k:ℝ) ≤ n := by exact_mod_cast hn
    have hd : (0:ℝ) < n - k := by linarith
    have q0 : 0 ≤ centralFactor n k := div_nonneg (mul_nonneg hk'.le (by linarith)) hd.le
    have q1 : centralFactor n k ≤ k := by
      unfold centralFactor
      rw [div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (by linarith) hk'.le
    exact ⟨mul_nonneg q0 hθ, (mul_le_mul_of_nonneg_right q1 hθ).trans h⟩
  obtain ⟨a1, a2⟩ := part hm h1
  obtain ⟨a3, a4⟩ := part hN h2
  unfold localVariance
  rw [hP, ← add_div]
  exact ⟨div_nonneg (add_nonneg a1 a3) hK'.le, div_le_div_of_nonneg_right (by linarith) hK'.le⟩

/-- **The field `mass` of `TrialStop`** for the same `d = limitMass D hm χ`. -/
theorem limitMass_half {D : CutoffExperiment} (hm : ∀ i, (D.b i).m ≤ (D.a i).n) {χ : ℝ → ℝ}
    {c₁ C : ℝ} {S R : ℕ → ℝ} (hc : Continuous χ) (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (h1 : ∀ x, |x| ≤ 1 → χ x = 1) (hD : D.Valid c₁) (hC : 0 ≤ C)
    (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2) :
    ∀ᶠ i in atTop, ∀ x, |x| ≤ 1/2 → 1/2 ≤ limitMass D hm χ i x := by
  have hlim : Tendsto (fun i => 16 * C * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hrate.square.const_mul (16 * C)
  filter_upwards [hD.size, hD.rate, henergy, hrate.one_le, hD.central.eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hs hr hen hSR hK hsmall x hx
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  obtain ⟨-, -, s3, s4⟩ := hs
  have hen' {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ((D.a i).r : ℝ) * ρ ≤ 2) :
      ρ * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hen hρ).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hC (sq_nonneg (S i)))]
  have e1 := hen' (ρ := ((D.b i).K : ℝ) / (D.b i).m) (by positivity) hr.1.2
  have e2 := hen' (ρ := ((D.b i).g : ℝ) / (D.b i).N) (by positivity) hr.2.2
  obtain ⟨sI, sO⟩ := inner_square_le (D.b i) (hm i) (D.coeff i)
  have part {n k : ℕ} {d : Fin n → ℝ} (hs : ∑ x, (d x)^2 ≤ ∑ x, (D.coeff i x)^2)
      (he : ((k : ℝ) / n) * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2) :
      k * meanSquare d ≤ 2 * C * (S i)^2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hs
      (show (0:ℝ) ≤ (k:ℝ) / n by positivity)).trans he)
    unfold meanSquare; ring
  obtain ⟨v0, v1⟩ := localVariance_le (D.b i) (P := (D.b i).P) (Real.sq_sqrt hK0.le)
    (by exact_mod_cast hK0) s3 s4 (part sI e1) (part sO e2)
  have ha : ((D.b i).K : ℝ) / (((D.b i).m : ℝ) - (D.b i).K) ∈ Set.Icc (0:ℝ) 1 := by
    have : 9 * ((D.b i).K : ℝ) ≤ (D.b i).m := by exact_mod_cast s3
    have hd : (0:ℝ) < ((D.b i).m : ℝ) - (D.b i).K := by linarith
    exact ⟨div_nonneg hK0.le hd.le, (div_le_one hd).mpr (by linarith)⟩
  have h := localLimit_lower hc h01 h1 (τ := Real.sqrt (localVariance (D.b i)
    (innerCoeff (D.b i) (hm i) (D.coeff i)) (outerCoeff (D.b i) (hm i) (D.coeff i)) (D.b i).P)) ha hx
  rw [Real.sq_sqrt v0] at h
  refine le_trans ?_ h
  have h2 : 4 * (2 * (2 * C * (S i)^2) / (D.b i).K) ≤ 16 * C * ((R i)^2 / (D.b i).K) := by
    rw [show 4 * (2 * (2 * C * (S i)^2) / ((D.b i).K:ℝ)) = 16 * C * ((S i)^2 / (D.b i).K) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hSR.1]) hSR.2 2) hK0.le) (by positivity)
  linarith

/-- `TrialStop` from its choices of sizes: the fields `mass`, `score_small` and `uniform` are proved. -/
theorem trialStop_of_sizes {D : CutoffExperiment} (hm : ∀ i, (D.b i).m ≤ (D.a i).n)
    {u₀ : (i : ℕ) → Fin (D.tests i).count} {W : TestFamily D} {h : ℕ → ℝ → ℝ} {χ β : ℝ → ℝ} {I : ℕ → ℤ → ℝ} {A c₁ c C : ℝ}
    {S R : ℕ → ℝ} {N H Hw : ℕ → ℕ} {test : (i : ℕ) → ℤ → Row (D.a i).n → Prop}
    (hχ : SmoothCut χ A) (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1 ∧ (χ x ≠ 0 → |x| ≤ 2))
    (h1 : ∀ x, |x| ≤ 1 → χ x = 1) (hβ : ∀ x, |x| ≤ 1/2 → β x = 1)
    (hD : D.Valid c₁) (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hone : ∀ᶠ i in atTop, ∀ u, u = u₀ i)
    (hrate : Rates S R fun i => ((D.b i).K : ℝ)) (hcoeff : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C)
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2)
    (hbd : ∀ᶠ i in atTop, ∀ o u, |(D.tests i).cutoff o u| ≤ (H i : ℤ))
    (hH : ∀ᶠ i in atTop, (H i : ℝ) ≤ R i) (hN : ∀ᶠ i in atTop, (N i : ℝ) ≤ C * R i)
    (hbal : Tendsto (fun i => R i * S i / (D.b i).P * imbalance (D.b i)) atTop (𝓝 0))
    (wide_valid : ∀ᶠ i in atTop, (W.tests i).Valid)
    (room : ∀ᶠ i in atTop, TrialRoom (D.b i) (Hw i) (N i))
    (wide_bounded : ∀ᶠ i in atTop, ∀ o, |W.stop i o| ≤ (Hw i : ℤ))
    (narrow : ∀ᶠ i in atTop, H i ≤ Hw i)
    (agree : ∀ᶠ i in atTop, ∀ o, |W.stop i o| ≤ (H i : ℤ) →
      (D.tests i).cutoff o (u₀ i) = W.stop i o)
    (escape : Tendsto (fun i => 𝔼 o, if |W.stop i o| ≤ (H i : ℤ) then (0:ℝ) else 1) atTop (𝓝 0))
    (pairs : Tendsto (fun i => (2 * (N i : ℝ) + 1) * (2 * H i + 1) / (D.b i).K) atTop (𝓝 0))
    (rates : ∀ᶠ i in atTop, Antitone (I i))
    (mask : ∀ᶠ i in atTop, ∀ z t : ℤ, |t| ≤ (H i : ℤ) → χ (z / R i) ≠ 0 → |z| + |t| ≤ (N i : ℤ))
    (weight : ∀ i t, h i t ∈ Set.Icc (0:ℝ) 2) (hc : 0 < c) (hc1 : c ≤ 1)
    (low : ∀ i t, |t| ≤ 4 → c ≤ h i t)
    (time : ∀ᶠ i in atTop, ∀ t : ℤ, |t| ≤ (H i : ℤ) →
      |maskedTime (fun z => χ (z / R i)) (I i) (N i) t| ≤ 2 * |(t : ℝ)|) :
    TrialStop D hm u₀ W h χ β (limitMass D hm χ) I N H Hw test c R where
  valid := hD.valid
  single := hone
  wide_valid := wide_valid
  room := room
  wide_bounded := wide_bounded
  narrow := narrow
  agree := agree
  escape := escape
  bounded := hbd
  pairs := pairs
  rates := rates
  mask := mask
  cutoff := h01
  outer := hβ
  mass := by
    have hcont : Continuous χ := by
      have h2 := hχ.lip.continuous.mul_const A
      refine h2.congr fun x => ?_
      have := hχ.pos.ne'; field_simp
    exact limitMass_half hm hcont (fun x => (h01 x).1) h1 hD hC hrate henergy
  weight := weight
  weight_pos := hc
  weight_one := hc1
  weight_low := low
  time := time
  score_small := stop_score_small hD hc₁ hC hone hrate hcoeff henergy hbd hH
  uniform := uniform_local_mass hm hχ hD hc₁ hC hone hrate hcoeff henergy hbd hH hN hbal

end WindowLong
