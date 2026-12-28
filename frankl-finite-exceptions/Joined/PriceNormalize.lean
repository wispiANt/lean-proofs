module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Joined.CappedMoments

@[expose] public section

/-! Normalization of the linear price separator from §4.1. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace Diffuse

variable {Ω : Type*} [MeasurableSpace Ω]

def priceScoreL2 {μ : Measure Ω} {q N : ℕ}
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (p : Fin q → ℝ) (v : EuclideanSpace ℝ (Fin N)) : Lp ℝ 2 μ :=
  (∑ j, p j • a j) + ∑ k, v k • g k

theorem priceScoreL2_inner {μ : Measure Ω} {q N : ℕ}
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (p : Fin q → ℝ) (v : EuclideanSpace ℝ (Fin N)) (h : Lp ℝ 2 μ) :
    inner ℝ (priceScoreL2 a g p v) h =
      (∑ j, p j * inner ℝ (a j) h) + ∑ k, v k * inner ℝ (g k) h := by
  simp [priceScoreL2, inner_add_left, sum_inner, real_inner_smul_left]

theorem priceScore_mass_small {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q N : ℕ} (hN : 0 < N)
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (E : Set Ω) (H η : ℝ) (hE : μ.real E ≤ 1 / H) :
    (q = 0 ∧ ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
      μ.real (E ∩ {x | 0 ≤ priceScoreL2 a g 0 v x}) ≤ 1 / H) ∨
    (0 < q ∧ ∃ (p : Fin q → ℝ) (v : EuclideanSpace ℝ (Fin N)),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        μ.real (E ∩ {x | 2 * η ≤ priceScoreL2 a g p v x}) ≤ 1 / H) := by
  classical
  by_cases hq : q = 0
  · let j : Fin N := ⟨0, hN⟩
    refine Or.inl ⟨hq, EuclideanSpace.single j 1, ?_, ?_⟩
    · simp
    · exact (measureReal_mono inter_subset_left).trans hE
  · have hq₀ := Nat.pos_of_ne_zero hq
    let j : Fin q := ⟨0, hq₀⟩
    refine Or.inr ⟨hq₀, Pi.single j 1, 0, ?_, ?_, ?_⟩
    · intro k
      simp only [Pi.single_apply]; split <;> norm_num
    · simp
    · exact (measureReal_mono inter_subset_left).trans hE

/-- Turn a strict separator into the normalized mass certificate, including
the degenerate case in which the initial score prices all vanish. -/
theorem normalize_price_separator {μ : Measure Ω} [IsProbabilityMeasure μ] {q N : ℕ}
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (E : Set Ω) (hE : MeasurableSet E) (H η u : ℝ) (hH : 0 < H) (hη : 0 < η)
    (hne : ∃ h, IsCappedDensity μ E H h)
    (p : Fin q → ℝ) (v : EuclideanSpace ℝ (Fin N))
    (hp : ∀ j, 0 ≤ p j) (hu : u < (2 * η) * ∑ j, p j)
    (hsep : ∀ h, IsCappedDensity μ E H h → inner ℝ (priceScoreL2 a g p v) h < u) :
    (q = 0 ∧ ∃ w : EuclideanSpace ℝ (Fin N), ‖w‖ = 1 ∧
      μ.real (E ∩ {x | 0 ≤ priceScoreL2 a g 0 w x}) ≤ 1 / H) ∨
    (0 < q ∧ ∃ (π : Fin q → ℝ) (w : EuclideanSpace ℝ (Fin N)),
      (∀ j, 0 ≤ π j) ∧ (∑ j, π j) = 1 ∧
        μ.real (E ∩ {x | 2 * η ≤ priceScoreL2 a g π w x}) ≤ 1 / H) := by
  classical
  have hmass (π : Fin q → ℝ) (w : EuclideanSpace ℝ (Fin N)) (b : ℝ)
      (hb : ∀ h, IsCappedDensity μ E H h → inner ℝ (priceScoreL2 a g π w) h < b) :
      μ.real (E ∩ {x | b ≤ priceScoreL2 a g π w x}) ≤ 1 / H :=
    capped_score_superlevel_le μ E hE H hH _ b (fun h ha hm hs => hb h ⟨ha, hm, hs⟩)
  have hscale (c : ℝ) (h : Lp ℝ 2 μ) :
      inner ℝ (priceScoreL2 a g (fun j => c * p j) (c • v)) h =
        c * inner ℝ (priceScoreL2 a g p v) h := by
    simp only [priceScoreL2_inner, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
  by_cases hq : q = 0
  · subst q
    have hu₀ : u < 0 := by simpa using hu
    have hv : v ≠ 0 := by
      intro hv
      obtain ⟨h, hh⟩ := hne
      have hlt := hsep h hh
      rw [priceScoreL2_inner] at hlt
      simp [hv] at hlt
      linarith
    have hc : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hpz : (fun j => ‖v‖⁻¹ * p j) = 0 := Subsingleton.elim _ _
    refine Or.inl ⟨rfl, ‖v‖⁻¹ • v, ?_, hmass _ _ _ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · intro h hh
      rw [← hpz, hscale]
      exact mul_neg_of_pos_of_neg hc ((hsep h hh).trans hu₀)
  have hq₀ := Nat.pos_of_ne_zero hq
  let P := ∑ j, p j
  have hP : 0 ≤ P := Finset.sum_nonneg (fun j _ => hp j)
  by_cases hP₀ : 0 < P
  · let c := P⁻¹
    have hc : 0 < c := inv_pos.mpr hP₀
    have hsum : ∑ j, c * p j = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hP₀.ne'
    refine Or.inr ⟨hq₀, (fun j => c * p j), c • v, (fun j => mul_nonneg hc.le (hp j)),
      hsum, hmass _ _ _ ?_⟩
    intro h hh
    rw [hscale]
    calc
      _ < c * ((2 * η) * P) := mul_lt_mul_of_pos_left ((hsep h hh).trans hu) hc
      _ = 2 * η := by dsimp [c]; field_simp [hP₀.ne']
  · have hPz : P = 0 := le_antisymm (le_of_not_gt hP₀) hP
    have hpz (j : Fin q) : p j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hPz j (Finset.mem_univ j)
    have hu₀ : u < 0 := by change u < (2 * η) * P at hu; rwa [hPz, mul_zero] at hu
    let j : Fin q := ⟨0, hq₀⟩
    let B := ‖a j‖ * H
    let c := (B + 1) / (-u)
    have hc : 0 < c := div_pos (by dsimp [B]; positivity) (neg_pos.mpr hu₀)
    have hcu : c * u = -(B + 1) := by dsimp [c]; field_simp [hu₀.ne]
    refine Or.inr ⟨hq₀, Pi.single j 1, c • v, ?_, by simp, hmass _ _ _ ?_⟩
    · intro k
      simp only [Pi.single_apply]; split <;> norm_num
    · intro h hh
      have hab : inner ℝ (a j) h ≤ B :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (capped_density_norm_le μ E H hH.le hh) (norm_nonneg _))
      have hvb : (∑ k, v k * inner ℝ (g k) h) < u := by
        have hlt := hsep h hh
        rwa [priceScoreL2_inner, (by simp [hpz] : (∑ k, p k * inner ℝ (a k) h) = 0), zero_add] at hlt
      rw [priceScoreL2_inner]
      simp only [Pi.single_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show (∑ k, (if k = j then (1 : ℝ) else 0) * inner ℝ (a k) h) =
          inner ℝ (a j) h by simp [Finset.sum_ite_eq', one_mul, zero_mul]]
      simp only [mul_assoc, ← Finset.mul_sum]
      have hh := mul_lt_mul_of_pos_left hvb hc
      rw [hcu] at hh
      linarith

end Diffuse
