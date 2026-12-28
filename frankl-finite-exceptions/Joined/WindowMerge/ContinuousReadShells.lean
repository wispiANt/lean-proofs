module

public import Joined.WindowMerge.ContinuousMarkRestrict
public import Joined.WindowMerge.ContinuousPoolPath
public import Joined.WindowMerge.MeasureDisplacement

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

/-- Reading a shorter interval on a longer continuous mark path has
the same supremum law as sampling on the shorter interval directly. -/
theorem continuous_edge_sup_restrict_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ κ : ι → ℝ) (u U : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hu : 0 ≤ u)
    (huU : u ≤ U) (hcap : ∀ i, κ i*U ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∫⁻ x, continuousEdgePowerSup δ u n x ∂(Measure.pi fun i => continuousMarkLaw (κ i) U)) =
      ∫⁻ x, continuousEdgePowerSup δ u n x ∂(Measure.pi fun i => continuousMarkLaw (κ i) u) := by
  let f (x : ι → ℝ) (i : ι) := restrictContinuousMark u (x i)
  have hf : Measurable f := .of_eval fun i =>
    (restrict_continuous_mark_measurable u).comp (measurable_pi_apply i)
  have he (x : ι → ℝ) : continuousEdgePowerSup δ u n x = continuousEdgePowerSup δ u n (f x) := by
    unfold continuousEdgePowerSup
    congr 1
    funext s
    have hh (i : ι) : f x i < (s:ℝ) ↔ x i < s :=
      restricted_mark_strict_read u (x i) s s.property.2
    simp only [continuousForwardError,hh]
  calc
    _ = ∫⁻ x, continuousEdgePowerSup δ u n (f x) ∂(Measure.pi fun i => continuousMarkLaw (κ i) U) :=
      lintegral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by
      rw [← lintegral_map (continuous_edge_power_sup_measurable δ u hu n hn) hf]
      rw [continuous_mark_product_restrict κ u U hκ hu huU hcap]

theorem continuous_edge_sup_ne_top {ι : Type*} [Fintype ι]
    (δ x : ι → ℝ) (u : ℝ) (k : ℕ) :
    continuousEdgePowerSup δ u k x ≠ ⊤ := by
  let M := (∑ i, |δ i|)+|u|
  have h (s : Set.Icc (0:ℝ) u) : |continuousForwardError δ x s| ≤ M := by
    unfold continuousForwardError M
    have hf : |∑ i, if x i < (s:ℝ) then δ i else 0| ≤ ∑ i, |δ i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by split <;> simp)
    have hs : |(s:ℝ)| ≤ |u| :=
      (abs_of_nonneg s.property.1).trans_le (s.property.2.trans (le_abs_self _))
    exact (abs_sub _ _).trans (add_le_add hf hs)
  have hh : continuousEdgePowerSup δ u k x ≤ ENNReal.ofReal (M^k) :=
    iSup_le fun s => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h s) _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh

/-- A random read may be measurable in a larger experiment. It need
not be independent of the marks, whose pushforward law is all the
bound uses. -/
theorem continuous_forward_random_read {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (δ κ : ι → ℝ) (n : ℕ) (hκ : ∀ i, 0 ≤ κ i) (hcap : ∀ i, κ i*(n:ℝ) ≤ 1)
    (x : Ω → ι → ℝ)
    (hmark : MeasurePreserving x μ (Measure.pi fun i => continuousMarkLaw (κ i) n))
    (Θ : Ω → ℝ) (hΘm : Measurable Θ) (hΘ : ∀ z, Θ z ∈ Set.Icc 0 (n:ℝ))
    (C E c τ : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hP : ∀ u ≥ 0, μ {z | u ≤ |Θ z|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2)))
    (hM : ∀ i : Fin (n+1),
      (∫⁻ z, continuousEdgePowerSup δ i.val 8 z ∂(Measure.pi fun j => continuousMarkLaw (κ j) i.val)) ≤
        ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12)) :
    (∫⁻ z, ENNReal.ofReal (|continuousForwardError δ (x z) (Θ z)|^4) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  let S (i : Fin (n+1)) (z : Ω) := continuousEdgePowerSup δ i.val 8 (x z)
  let A (i : Fin (n+1)) (z : Ω) := (S i z).toReal^(1/8:ℝ)
  have hSm (i : Fin (n+1)) : Measurable (S i) :=
    (continuous_edge_power_sup_measurable δ i.val (Nat.cast_nonneg _) 8 (by decide)).comp hmark.measurable
  have hAm (i : Fin (n+1)) : Measurable (A i) :=
    (hSm i).ennreal_toReal.pow_const _
  have hA8 (i : Fin (n+1)) (z : Ω) : (A i z)^8 = (S i z).toReal := by
    dsimp only [A]
    rw [← Real.rpow_natCast,← Real.rpow_mul ENNReal.toReal_nonneg,
      show ((1/8:ℝ)*(8:ℕ))=1 by norm_num, Real.rpow_one]
  have hSn (i) (z) : S i z ≠ ⊤ := continuous_edge_sup_ne_top δ (x z) i.val 8
  have hpoint (i : Fin (n+1)) (z : Ω) (hi : |Θ z| ≤ i.val) :
      |continuousForwardError δ (x z) (Θ z)| ≤ A i z := by
    have hθ := hΘ z
    have hθi : Θ z ≤ i.val := (le_abs_self _).trans hi
    have h : ENNReal.ofReal (|continuousForwardError δ (x z) (Θ z)|^8) ≤ S i z :=
      le_iSup (fun s : Set.Icc 0 (i.val:ℝ) => ENNReal.ofReal (|continuousForwardError δ (x z) s|^8))
        ⟨Θ z,hθ.1,hθi⟩
    have hh := ENNReal.toReal_mono (hSn i z) h
    rw [ENNReal.toReal_ofReal (by positivity),← hA8] at hh
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _) hh
  have hbound (i : Fin (n+1)) :
      (∫⁻ z, ENNReal.ofReal ((A i z)^8) ∂μ) ≤ ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12) := by
    simp only [hA8,ENNReal.ofReal_toReal (hSn _ _)]
    have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    change (∫⁻ z, continuousEdgePowerSup δ i.val 8 (x z) ∂μ) ≤ _
    have he := lintegral_map (continuous_edge_power_sup_measurable δ i.val (Nat.cast_nonneg _) 8 (by decide))
      hmark.measurable (μ := μ)
    rw [hmark.map_eq] at he
    rw [← he,continuous_edge_sup_restrict_lintegral δ κ _ _ hκ (Nat.cast_nonneg _) hi hcap 8 (by decide)]
    exact hM i
  exact measurable_gaussian_displacement_fourth μ n Θ (fun z t => continuousForwardError δ (x z) t)
    A hΘm hAm (fun z => by rw [abs_of_nonneg (hΘ z).1]; exact (hΘ z).2) hpoint C E c τ hC hE hc hτ hP hbound

end
end WindowMerge
