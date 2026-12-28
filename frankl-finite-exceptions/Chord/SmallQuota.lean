module

public import Chord.FiniteQuota
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Strict inequality for small positive quotas, from the cutoff and deficit
bounds on the acceptance indicator. -/

open MeasureTheory ProbabilityTheory

namespace Chord

private theorem small_quota_algebra {d : ℕ} (hd : 2 ≤ d) {p q w μ b : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hw : 0 ≤ w)
    (hb : 0 < b) (hb₁ : b < 1) (hbd : (d - 1 : ℝ) * b ≤ 1)
    (hμ : b / d < μ) (hmean : μ ≤ 1 - (1 - b) * q - b * w)
    (hp₁ : p ≤ q ^ d) (hp₂ : p ≤ ((d : ℝ) * w / (d - 1)) * q ^ (d - 1)) :
    p < (1 - μ + b / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let r := 1 - μ + b / d
  let z := w + 1 / (d : ℝ)
  have hz : 0 < z := add_pos_of_nonneg_of_pos hw (one_div_pos.mpr hd')
  have hr : q - b * (q - z) ≤ r := by
    dsimp [r, z]
    have heq : b * (q - (w + 1 / (d : ℝ))) = b*q - b*w - b/d := by
      rw [mul_sub, mul_add, mul_one_div]
      ring
    rw [heq]
    nlinarith only [hmean]
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hd0 : d ≠ 0 := by omega
  rcases lt_trichotomy q z with h | h | h
  · have hqr : q < r := by nlinarith only [hr, mul_pos hb (sub_pos.mpr h)]
    exact hp₁.trans_lt (pow_lt_pow_left₀ hqr hq hd0)
  · have hqr : q ≤ r := by simpa [h] using hr
    have hz₁ := hqr.trans_lt hr₁
    have hq' : 0 < q := by rwa [h]
    have hcoef : (d : ℝ) * w / (d - 1) < q := by
      apply (div_lt_iff₀ hd₁).mpr
      have hdz : (d : ℝ) * z = d * w + 1 := by dsimp [z]; field_simp
      nlinarith only [hdz, h, hz₁]
    have hpow : q ^ d = q * q ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    exact (hp₂.trans_lt (by rw [hpow]; exact
      mul_lt_mul_of_pos_right hcoef (pow_pos hq' _))).trans_le
      (pow_le_pow_left₀ hq hqr _)
  · have hq' : 0 < q := hz.trans h
    let Δ := q - z
    have hΔ : 0 < Δ := sub_pos.mpr h
    have hΔq : Δ < q := sub_lt_self _ hz
    have hbΔ : b * Δ < q := by
      have hx := mul_lt_mul_of_pos_right hb₁ hΔ
      linarith
    have he : 0 < b * Δ / q := div_pos (mul_pos hb hΔ) hq'
    have he₁ : b * Δ / q ≤ 1 := (div_le_one hq').mpr hbΔ.le
    have hBern := mul_lt_mul_of_pos_right (strict_bernoulli_sub hd he he₁) (pow_pos hq' d)
    have hpq : q ^ d = q ^ (d - 1) * q := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hm : (1 - b * Δ / q) * q = q - b * Δ := by field_simp
    have hlin : (1 - (d : ℝ) * (b * Δ / q)) * q ^ d =
        (q - d * b * Δ) * q ^ (d - 1) := by rw [hpq]; field_simp
    rw [hlin, ← mul_pow, hm] at hBern
    have hpos : 0 ≤ q - b * Δ := sub_nonneg.mpr hbΔ.le
    have hcoef : (d : ℝ) * w / (d - 1) ≤ q - d * b * Δ := by
      apply (div_le_iff₀ hd₁).mpr
      have hdz : (d : ℝ) * z = d * w + 1 := by dsimp [z]; field_simp
      have hdmul := mul_nonneg (mul_nonneg hd'.le hΔ.le) (sub_nonneg.mpr hbd)
      have hid : z + Δ = q := by dsimp [Δ]; ring
      nlinarith only [hdz, hdmul, hq₁, congrArg (fun u : ℝ => (d : ℝ) * u) hid]
    exact (hp₂.trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hq _))).trans_lt
      (hBern.trans_le (pow_le_pow_left₀ hpos hr _))

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem iid_bound_small_positive_quota {d : ℕ} (hd : 2 ≤ d) {c l μ : ℝ} (hc : 1 ≤ c)
    (hl : 0 < l) (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hb₀ : 0 < d * μ / c - l) (hb₁ : d * μ / c - l < 1)
    (hbd : ((d : ℝ) - 1) * (d * μ / c - l) ≤ 1) :
    P.real {ω | ∑ i, Y i ω ≤ d * μ / c - l} < V d c l := by
  classical
  let b := (d : ℝ) * μ / c - l
  let A := {ω | ∑ i, Y i ω ≤ b}
  let p := P.real A
  let I : ℝ → ℝ := (Set.Iic b).indicator 1
  let D : ℝ → ℝ := (Set.Iic b).indicator (fun y => 1 - y / b)
  let X (i : Fin d) : Ω → ℝ := I ∘ Y i
  let Z (i : Fin d) : Ω → ℝ := D ∘ Y i
  let j : Fin d := ⟨0, by omega⟩
  let q := ∫ ω, X j ω ∂P
  let w := ∫ ω, Z j ω ∂P
  change p < V d c l
  have hb : 0 < b := hb₀
  have hb' : b < 1 := hb₁
  have hI : Measurable I := measurable_const.indicator measurableSet_Iic
  have hD : Measurable D := by
    apply Measurable.indicator (s := Set.Iic b) _ measurableSet_Iic
    fun_prop
  have hX (i : Fin d) : Measurable (X i) := hI.comp (hmeas i)
  have hZ (i : Fin d) : Measurable (Z i) := hD.comp (hmeas i)
  have hXrange (i : Fin d) (ω : Ω) : X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : Y i ω ≤ b
    · simp [X, I, Set.indicator_of_mem (show Y i ω ∈ Set.Iic b from h)]
    · simp [X, I, Set.indicator_of_notMem (show Y i ω ∉ Set.Iic b from h)]
  have hZrange (i : Fin d) : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hrange i] with ω hω
    by_cases h : Y i ω ≤ b
    · simp [Z, D, div_le_one hb, h, div_nonneg hω.1 hb.le]
    · simp [Z, D, Set.indicator_of_notMem (show Y i ω ∉ Set.Iic b from h)]
  have hXint (i : Fin d) : Integrable (X i) P :=
    (integrable_const (1 : ℝ)).mono_nonneg (hX i).aestronglyMeasurable
      (ae_of_all _ fun ω => (hXrange i ω).1) (ae_of_all _ fun ω => (hXrange i ω).2)
  have hZint (i : Fin d) : Integrable (Z i) P :=
    (integrable_const (1 : ℝ)).mono_nonneg (hZ i).aestronglyMeasurable
      ((hZrange i).mono fun _ h => h.1) ((hZrange i).mono fun _ h => h.2)
  have integral_eq (f : ℝ → ℝ) (hf : Measurable f) (i : Fin d) :
      (∫ ω, f (Y i ω) ∂P) = (∫ ω, f (Y j ω) ∂P) := by
    rw [← integral_map (hmeas i).aemeasurable hf.aestronglyMeasurable,
      hlaw i j, integral_map (hmeas j).aemeasurable hf.aestronglyMeasurable]
  have hqeq (i : Fin d) : (∫ ω, X i ω ∂P) = q := integral_eq I hI i
  have hweq (i : Fin d) : (∫ ω, Z i ω ∂P) = w := integral_eq D hD i
  have hq₀ : 0 ≤ q := integral_nonneg fun ω => (hXrange j ω).1
  have hq₁ : q ≤ 1 := by
    simpa [q, integral_const, probReal_univ] using
      integral_mono (hXint j) (integrable_const (1 : ℝ)) (fun ω => (hXrange j ω).2)
  have hw₀ : 0 ≤ w := integral_nonneg_of_ae ((hZrange j).mono fun _ h => h.1)
  have hA : MeasurableSet A := measurableSet_le (Finset.measurable_sum _ (fun i _ => hmeas i)) measurable_const
  have hmajorant : Y j ≤ᵐ[P] (fun ω => 1 - (1 - b) * X j ω - b * Z j ω) := by
    filter_upwards [hrange j] with ω hω
    by_cases h : Y j ω ≤ b
    · simp only [X, Z, I, D, Function.comp_apply, Set.indicator_of_mem (show Y j ω ∈ Set.Iic b from h),
        Pi.one_apply]
      field_simp
      linarith
    · simpa [X, Z, I, D, Set.indicator_of_notMem (show Y j ω ∉ Set.Iic b from h)] using hω.2
  have hyint : Integrable (Y j) P :=
    (integrable_const (1 : ℝ)).mono_nonneg (hmeas j).aestronglyMeasurable
      ((hrange j).mono fun _ h => h.1) ((hrange j).mono fun _ h => h.2)
  have hmean' : μ ≤ 1 - (1 - b) * q - b * w := by
    have h := integral_mono_ae hyint (((integrable_const _).sub ((hXint j).const_mul _)).sub
      ((hZint j).const_mul _)) hmajorant
    change (∫ ω, Y j ω ∂P) ≤ (∫ ω, 1 - (1 - b) * X j ω - b * Z j ω ∂P) at h
    have hfirst : Integrable (fun ω => 1 - (1 - b) * X j ω) P :=
      (integrable_const _).sub ((hXint j).const_mul _)
    rw [hmean, integral_sub hfirst ((hZint j).const_mul _),
      integral_sub (integrable_const _) ((hXint j).const_mul _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact h
  let product (f : Fin d → ℝ → ℝ) (ω : Ω) := ∏ i, f i (Y i ω)
  let G (i : Fin d) : Fin d → ℝ → ℝ := Function.update (fun _ => I) i D
  have hG (i j : Fin d) : Measurable (G i j) := by
    by_cases h : j = i
    · subst j
      simpa [G] using hD
    · simpa [G, Function.update_of_ne h] using hI
  have hG_range (i j : Fin d) :
      ∀ᵐ ω ∂P, G i j (Y j ω) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : j = i
    · subst j
      simpa [G, Z] using hZrange i
    · simpa [G, Function.update_of_ne h, X] using ae_of_all P (hXrange j)
  have prod_int (f : Fin d → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
      (hf_range : ∀ i, ∀ᵐ ω ∂P, f i (Y i ω) ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (product f) P := by
    have hm : Measurable (product f) :=
      Finset.measurable_prod _ (fun i _ => (hf i).comp (hmeas i))
    have hbnd : ∀ᵐ ω ∂P, product f ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [ae_all_iff.mpr hf_range] with ω hω
      exact ⟨Finset.prod_nonneg (fun i _ => (hω i).1),
        Finset.prod_le_one₀ (fun i _ => (hω i).1) (fun i _ => (hω i).2)⟩
    exact (integrable_const (1 : ℝ)).mono_nonneg hm.aestronglyMeasurable
      (hbnd.mono fun _ h => h.1) (hbnd.mono fun _ h => h.2)
  have prod_mean (f : Fin d → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
      (∫ ω, product f ω ∂P) = ∏ i, ∫ ω, f i (Y i ω) ∂P :=
    hind.integral_fun_prod_comp (fun i => (hmeas i).aemeasurable)
      (fun i => (hf i).aestronglyMeasurable)
  have hpointwise : ∀ᵐ ω ∂P,
      A.indicator (1 : Ω → ℝ) ω ≤ product (fun _ => I) ω ∧
      ((d : ℝ) - 1) * A.indicator (1 : Ω → ℝ) ω ≤ ∑ i, product (G i) ω := by
    filter_upwards [ae_all_iff.mpr hrange,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hG_range i))] with ω hy hg
    by_cases h : ω ∈ A
    · have hsum : ∑ i, Y i ω ≤ b := h
      have hle (i : Fin d) : Y i ω ∈ Set.Iic b :=
        le_trans (Finset.single_le_sum (fun j _ => (hy j).1) (Finset.mem_univ i)) hsum
      have hone (i : Fin d) : I (Y i ω) = 1 := Set.indicator_of_mem (hle i) _
      have hp (i : Fin d) : product (G i) ω = 1 - Y i ω / b := by
        dsimp only [product, G]
        rw [show (fun j => Function.update (fun _ : Fin d => I) i D j (Y j ω)) =
            Function.update (fun j => I (Y j ω)) i (D (Y i ω)) from by
          funext j
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h]]
        rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
        simp [hone, D, Set.indicator_of_mem (hle i)]
      simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one, hp]
      refine ⟨by simp [product, hone], ?_⟩
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith only [(div_le_one hb).mpr hsum]
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact ⟨Finset.prod_nonneg (fun i _ => (hXrange i ω).1),
        Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => (hg i j).1))⟩
  have indicator_int : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const _).indicator hA
  have hp₁ : p ≤ q ^ d := by
    have h := integral_mono_ae indicator_int
      (prod_int (fun _ => I) (fun _ => hI) (fun i => ae_of_all P (hXrange i)))
      (hpointwise.mono fun _ h => h.1)
    rw [integral_indicator_one hA, prod_mean (fun _ => I) (fun _ => hI)] at h
    change p ≤ ∏ i, ∫ ω, X i ω ∂P at h
    simpa only [hqeq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp₂ : p ≤ ((d : ℝ) * w / (d - 1)) * q ^ (d - 1) := by
    have h := integral_mono_ae (indicator_int.const_mul ((d : ℝ) - 1))
      (integrable_finsetSum _ (fun i _ => prod_int (G i) (hG i) (hG_range i)))
      (hpointwise.mono fun _ h => h.2)
    rw [integral_const_mul, integral_indicator_one hA,
      integral_finsetSum _ (fun i _ => prod_int (G i) (hG i) (hG_range i))] at h
    have hi (i : Fin d) : (∫ ω, product (G i) ω ∂P) = w * q ^ (d - 1) := by
      rw [prod_mean (G i) (hG i)]
      have hu : (fun j => ∫ ω, G i j (Y j ω) ∂P) = Function.update (fun _ => q) i w := by
        funext j
        by_cases h : j = i
        · subst j
          simpa [G, Z] using hweq i
        · simpa [G, X, Function.update_of_ne h] using hqeq j
      rw [hu, Finset.prod_update_of_mem (Finset.mem_univ i)]
      rw [Finset.sdiff_singleton_eq_erase]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hdv : p ≤ ((d : ℝ) * (w * q ^ (d - 1))) / (d - 1) :=
      (le_div_iff₀ hd₁).mpr (by simpa [p, mul_comm (P.real A)] using h)
    convert hdv using 1
    ring
  have hc₀ : 0 < c := by linarith
  have hx' : (d : ℝ) * μ / c = b + l := by dsimp [b]; ring
  have hx := (div_eq_iff hc₀.ne').mp hx'
  have hδ : c * l ≤ (d : ℝ) * μ - b := by nlinarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hμ : b / (d : ℝ) < μ := (div_lt_iff₀ hd').mpr (by nlinarith [mul_pos hc₀ hl])
  have hμ₁ : μ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb'.le) hq₀, mul_nonneg hb.le hw₀]
  have hfeasible : c * l ≤ d := by nlinarith [mul_le_mul_of_nonneg_left hμ₁ hd'.le]
  have hstrict := small_quota_algebra hd hq₀ hq₁ hw₀ hb hb' hbd hμ hmean' hp₁ hp₂
  have hpow : (1 - μ + b / d) ^ d ≤ candidate d c l 0 := by
    rw [show candidate d c l 0 = (1 - c * l / d) ^ d by simp [candidate, binCDF]]
    exact pow_le_pow_left₀ (by positivity)
      (by
        have h := (div_le_div_iff_of_pos_right hd').mpr hδ
        rw [sub_div, mul_div_cancel_left₀ μ hd'.ne'] at h
        linarith only [h]) _
  have hV : candidate d c l 0 ≤ V d c l :=
    le_csSup (feasible_bounded hc hl) (Set.mem_insert_of_mem _ ⟨0, by simpa using hfeasible, rfl⟩)
  exact hstrict.trans_le (hpow.trans hV)

end Chord
