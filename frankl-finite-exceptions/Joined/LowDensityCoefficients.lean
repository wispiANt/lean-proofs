module

public import Mathlib.Tactic
public import Joined.LinearPart
public import Joined.ProjectionResidual

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

universe u

variable {α : Type u} [decAlpha : DecidableEq α]

/-- Conditional family density given that a specified label is selected. -/
noncomputable def selectedMean (I : Finset α) (k : ℕ) (f : Finset α → ℝ) (i : α) : ℝ :=
  smean I k (fun X => if i ∈ X then f X else 0) / ((k : ℝ) / I.card)

/-- Bounds on the linear part of a unit-interval test from its selected-label means. -/
theorem low_density_test_coefficients {I : Finset α} {k : ℕ}
    (hk : 0 < k) (hhalf : k + k ≤ I.card) (f : Finset α → ℝ)
    (hf : ∀ X ∈ I.powersetCard k, f X ∈ Set.Icc (0 : ℝ) 1)
    {Δ : ℝ} (hΔ : ∀ i ∈ I, selectedMean I k f i ≤ Δ) :
    let γ := smean I k f
    let p := (k : ℝ) / I.card
    let c := bitCoeff I k f
    0 ≤ γ ∧ γ ≤ Δ ∧ γ ≤ 1 ∧ (∀ i ∈ I, |c i| ≤ 2 * Δ) ∧
      p * (∑ i ∈ I, c i ^ 2) ≤ 2 * γ := by
  classical
  let γ := smean I k f
  let p := (k : ℝ) / I.card
  let c := bitCoeff I k f
  let V := p * ∑ i ∈ I, c i ^ 2
  change 0 ≤ γ ∧ γ ≤ Δ ∧ γ ≤ 1 ∧ (∀ i ∈ I, |c i| ≤ 2 * Δ) ∧ V ≤ 2 * γ
  have hkI : k < I.card := by omega
  have hI : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hI1 : (1 : ℝ) < I.card := by exact_mod_cast (by omega : 1 < I.card)
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < p := div_pos hK hI
  have hp2 : p ≤ 1 / 2 := by
    unfold p
    rw [div_le_iff₀ hI]
    have hh : (k : ℝ) + k ≤ I.card := by exact_mod_cast hhalf
    linarith
  have hq : 0 < 1 - p := by linarith
  have hγ0 : 0 ≤ γ := smean_nonneg fun X hX hcard =>
    (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).1
  have hγ1 : γ ≤ 1 := by
    unfold γ
    refine (smean_mono (g := fun _ => 1) (fun X hX hcard =>
      (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).2)).trans_eq (smean_const hkI.le 1)
  have hγΔ : γ ≤ Δ := by
    have hselected : ∑ i ∈ I, selectedMean I k f i = (I.card : ℝ) * γ := by
      unfold selectedMean
      rw [← sum_div, bit_sum]
      change (k : ℝ) * γ / p = (I.card : ℝ) * γ
      unfold p
      field_simp
    have hs : (∑ i ∈ I, selectedMean I k f i) ≤ ∑ _i ∈ I, Δ := sum_le_sum hΔ
    rw [hselected, sum_const, nsmul_eq_mul] at hs
    exact le_of_mul_le_mul_left hs hI
  have hcoef (i : α) (hi : i ∈ I) : |c i| ≤ 2 * Δ := by
    let a := selectedMean I k f i
    let θ := 1 - 1 / (I.card : ℝ)
    have ha : 0 ≤ a := div_nonneg (smean_nonneg fun X hX hcard => by
      by_cases h : i ∈ X
      · simpa only [ite_eq_left h] using (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).1
      · simp [h]) hp.le
    have haΔ : a ≤ Δ := hΔ i hi
    have hθ : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hI).mpr hI1.le)
    have hθ1 : θ ≤ 1 := sub_le_self _ (by positivity)
    have hc : c i = θ * ((a - γ) / (1 - p)) := by
      have hu := bit_formula_aux hk hkI f i
      have hnum : smean I k (fun X => if i ∈ X then f X else 0) = p * a := by
        change _ = p * (smean I k (fun X => if i ∈ X then f X else 0) / p)
        field_simp
      rw [hnum] at hu
      change θ * bitDifference I k f i = _
      congr 1
      apply (eq_div_iff hq.ne').2
      change p * (1 - p) * bitDifference I k f i = p * a - p * γ at hu
      apply mul_left_cancel₀ hp.ne'
      linarith only [hu, show p * (bitDifference I k f i * (1 - p)) =
        p * (1 - p) * bitDifference I k f i by ring,
        show p * (a - γ) = p * a - p * γ by ring]
    rw [hc, abs_mul, abs_of_nonneg hθ, abs_div, abs_of_pos hq]
    calc
      _ ≤ 1 * (Δ / (1 - p)) := by
        apply mul_le_mul hθ1 ?_ (by positivity) (by norm_num)
        apply div_le_div_of_nonneg_right _ hq.le
        rw [abs_le]
        constructor <;> linarith
      _ ≤ 2 * Δ := by
        rw [one_mul, div_le_iff₀ hq]
        nlinarith only [mul_nonneg (show 0 ≤ Δ by linarith) (show 0 ≤ 1 - 2*p by linarith)]
  have hvar : smean I k (fun X => (f X - γ) ^ 2) ≤ γ := by
    calc
      _ ≤ smean I k (fun X => f X - 2 * γ * f X + γ ^ 2) := by
        refine smean_mono fun X hX hcard => ?_
        obtain ⟨h0, h1⟩ := hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)
        nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
      _ ≤ γ := by
        simp_rw [smean_add, smean_sub, smean_mul_left, smean_const hkI.le]
        change γ - 2 * γ * γ + γ ^ 2 ≤ γ
        nlinarith [sq_nonneg γ]
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hrel : V / 2 ≤ p * (1 - p) * ((I.card : ℝ) / (I.card - 1)) *
      ∑ i ∈ I, c i ^ 2 := by
    have hratio : 1 ≤ (I.card : ℝ) / (I.card - 1) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hfactor : (1 / 2 : ℝ) ≤ (1 - p) * ((I.card : ℝ) / (I.card - 1)) := by
      calc
        _ ≤ 1 - p := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by linarith) hratio
    unfold V
    nlinarith only [mul_le_mul_of_nonneg_right hfactor hV0]
  have hproj := bit_projection_variance hk hkI f
  change p * (1 - p) * ((I.card : ℝ) / (I.card - 1)) * ∑ i ∈ I, c i ^ 2 ≤ _ at hproj
  exact ⟨hγ0,hγΔ,hγ1,hcoef,by linarith only [hrel.trans (hproj.trans hvar)]⟩

/-- Bounds on the scores of the linear part of a family indicator. -/
theorem low_density_coefficients {I : Finset α} {k : ℕ} (hk : 0 < k) (hhalf : k + k ≤ I.card)
    (F : Finset (Finset α)) {Δ : ℝ} (hΔ : ∀ i ∈ I,
      selectedMean I k (fun X => if X ∈ F then 1 else 0) i ≤ Δ) :
    let f (X : Finset α) : ℝ := if X ∈ F then 1 else 0
    let γ := smean I k f
    let p := (k : ℝ) / I.card
    let c := bitCoeff I k f
    0 ≤ γ ∧ γ ≤ Δ ∧ γ ≤ 1 ∧ (∀ i ∈ I, |c i| ≤ 2 * Δ) ∧
      p * (∑ i ∈ I, c i ^ 2) ≤ 2 * γ :=
  low_density_test_coefficients hk hhalf _ (fun X _ => by
    by_cases h : X ∈ F <;> simp [h]) hΔ

end WindowSlices
