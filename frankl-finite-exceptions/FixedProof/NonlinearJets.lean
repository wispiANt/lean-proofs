module

public import FixedProof.LinearJets
public import FixedProof.DerivativeInterface
public import FixedProof.CutoffZero
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

open Finset MeasureTheory Set
open scoped ContDiff

namespace Nonlinear
noncomputable section

variable {r : ℕ}

private theorem smooth_cutoff (i j k : Fin r) {M : (Fin r → ℝ) → ℝ}
    (hM : ContDiff ℝ ∞ M) (C₀ β a κ Q : ℝ) :
    ContDiff ℝ ∞ (fun p : (Fin r → ℝ) × ℝ => cutoffWeight i j k M C₀ β a κ Q p.2 p.1) := by
  have hc : ContDiff ℝ ∞ (fun p : (Fin r → ℝ) × ℝ => p.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin r => ℝ) i).comp contDiff_fst
  have hj : ContDiff ℝ ∞ (fun p : (Fin r → ℝ) × ℝ => p.1 j) :=
    (contDiff_apply ℝ (fun _ : Fin r => ℝ) j).comp contDiff_fst
  have hs := smooth_saturation.comp (contDiff_const.mul (contDiff_snd.sub hj) :
    ContDiff ℝ ∞ (fun p : (Fin r → ℝ) × ℝ => β * (p.2 - p.1 j)))
  exact (((smooth_matched k a κ Q).comp contDiff_fst).mul (hM.comp contDiff_fst)).mul
    (((smooth_slope C₀).comp hc).mul hs).exp

set_option maxHeartbeats 450000 in
/-- For the actual nonlinear systems, the constants in the spatial estimates
are uniform in the normalized variance, rate and penalty cutoff. -/
theorem nonlinear_weighted_jets (hr : 2 ≤ r) (i j : Fin r) {aMin aMax C₀ δ α' α : ℝ}
    (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r,
      Last.Comp.Smo (nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j) C := by
  let M := mask δ α' α i
  let β : ℝ := if j = i then 1 else -((r : ℝ) - 1)
  let b := aMin / 4
  have b0 : 0 < b := by unfold b; positivity
  have hM : Function.HasTemperateGrowth M := mask_growth hδ α' α i
  obtain ⟨H, H0, hH⟩ := normalized_cutoff_jets hr i j 3 (B := |β|) (aMax := aMax) hM hmin hC₀
  have coord : SpatialBound (I := Unit) 3 (fun _ (x : Fin r → ℝ) => x j) :=
    SpatialBound.of_temperate (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin r => ℝ) j).hasTemperateGrowth 3
  obtain ⟨K, K0, HK⟩ := decay_mul_temperate_chosen coord b0 (show 0 ≤ 2 * H by positivity)
  obtain ⟨A, A0, hA⟩ := gaussian_to_weight (r := r) b0
  obtain ⟨A', A0', hA'⟩ := gaussian_to_weight (r := r) (show 0 < b / 2 by positivity)
  refine ⟨H * A + K * A', by positivity, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k
  let X (x : Fin r → ℝ) := matchedWeight k a κ Q x * M x
  let G (z : ℝ) := cutoffWeight i j k M C₀ β a κ Q z
  let Y (t : ℝ) (x : Fin r → ℝ) := G (t * x j) x
  have hs : ContDiff ℝ ∞ (fun w : (Fin r → ℝ) × ℝ => G w.2 w.1) :=
    smooth_cutoff i j k hM.1 C₀ β a κ Q
  have hY : ContDiff ℝ ∞ (fun w : (Fin r → ℝ) × ℝ => Y w.2 w.1) := by
    have hj : ContDiff ℝ ∞ (fun w : (Fin r → ℝ) × ℝ => w.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin r => ℝ) j).comp contDiff_fst
    have hP : ContDiff ℝ ∞ (fun w : (Fin r → ℝ) × ℝ => (w.1, w.2 * w.1 j)) :=
      contDiff_fst.prodMk (contDiff_snd.mul hj)
    have h := hs.comp hP
    exact h
  have sectionY (t : ℝ) : ContDiff ℝ (3 : ℕ∞ω) (Y t) := by
    have hP : ContDiff ℝ ∞ (fun x : Fin r → ℝ => (x, t)) :=
      contDiff_id.prodMk contDiff_const
    have h := hY.comp hP
    exact h.of_le (by simp)
  have integral_bound (x : Fin r → ℝ) (l : ℕ) (hl : l ≤ 3) :
      ‖iteratedFDeriv ℝ l (fun x => ∫ t in (0 : ℝ)..1, Y t x) x‖ ≤
        H * Real.exp (-b * ‖x‖ ^ 2) := by
    have hb (x : Fin r → ℝ) (t : ℝ) (ht : t ∈ uIoc 0 1) (l : ℕ) (hl : l ≤ 3) :
        ‖iteratedFDeriv ℝ l (Y t) x‖ ≤ H * Real.exp (-b * ‖x‖ ^ 2) := by
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by
        rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hβ : |β * (1 - t)| ≤ |β| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [ht'.1])
      have eq : Y t = cutoffWeight i j k M C₀ (β * (1 - t)) a κ Q 0 := by
        funext v
        have heq : β * (t * v j - v j) = (β * (1 - t)) * (0 - v j) := by ring
        unfold Y G cutoffWeight
        rw [heq]
      rw [eq]
      exact hH ha ha' hκ hκ' hQ hq k _ hβ 0 l hl x
    have hi := norm_iteratedFDeriv_interval_le (fun x t => Y t x) 3 0 1
      (fun x => H * Real.exp (-b * ‖x‖ ^ 2))
      (fun x => mul_le_of_le_one_right H0.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b0.le) (sq_nonneg _))))
      sectionY
      (fun x k _ => (continuous_cutoff_jet hY x k).aestronglyMeasurable) hb x l hl
    simpa using hi
  let D (x : Fin r → ℝ) := X x - ∫ t in (0 : ℝ)..1, Y t x
  have hX : ContDiff ℝ ∞ X := (smooth_matched _ _ _ _).mul hM.1
  have hInt : ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, Y t x) :=
    hY.parametric_intervalIntegral
  have hD : ContDiff ℝ ∞ D := hX.sub hInt
  have djet (l : ℕ) (hl : l ≤ 3) (x : Fin r → ℝ) :
      ‖iteratedFDeriv ℝ l D x‖ ≤ (2 * H) * Real.exp (-b * ‖x‖ ^ 2) := by
    have eq : X = cutoffWeight i j k M C₀ 0 a κ Q 0 := by
      funext v
      simp [X, cutoffWeight, saturation_local (t := 0) (by norm_num)]
    have hx : ‖iteratedFDeriv ℝ l X x‖ ≤ H * Real.exp (-b * ‖x‖ ^ 2) := by
      rw [eq]
      exact hH ha ha' hκ hκ' hQ hq k 0 (by simp) 0 l hl x
    change ‖iteratedFDeriv ℝ l (X - fun x => ∫ t in (0 : ℝ)..1, Y t x) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hX.contDiffAt.of_le (by simp))
      (hInt.contDiffAt.of_le (by simp))]
    exact (norm_sub_le _ _).trans ((add_le_add hx (integral_bound x l hl)).trans_eq (by ring))
  have smooth := (smooth_systems (α' := α') (α := α) (C₀ := C₀) hδ (smooth_matched k a κ Q) i j).1
  have smoothF (z : ℝ) :
      ContDiff ℝ ∞ (nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j z) := by
    have hP : ContDiff ℝ ∞ (fun x : Fin r → ℝ => (z, x)) :=
      contDiff_const.prodMk contDiff_id
    have h := smooth.comp hP
    exact h
  have smoothG (z : ℝ) : ContDiff ℝ (3 : ℕ∞ω) (G z) := by
    have hP : ContDiff ℝ ∞ (fun x : Fin r → ℝ => (x, z)) :=
      contDiff_id.prodMk contDiff_const
    have h := hs.comp hP
    exact h.of_le (by simp)
  refine (smo_of_integral_cutoff (F := nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j)
    (G := G) (by positivity) smoothF
    ?_ smoothG
    ?_ ?_ ?_ ?_)
  · intro l hl x
    have eq : nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j 0 =
        fun x => D x * x j := by
      funext x
      rw [nonlinear_zero_integral hr]
      unfold D X Y G cutoffWeight rowWeight penaltyArgument
      by_cases h : j = i <;> simp [M, β, h] <;> exact mul_comm _ _
    rw [eq]
    have h := HK (F := fun _ : Unit => D) (fun _ => hD) (fun _ => djet) () l hl x
    exact h.trans ((mul_le_mul_of_nonneg_left (hA' x) K0.le).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg H0.le A0.le)) (by positivity)))
  · intro x z
    have h := system_cutoff_derivative hr C₀ δ α' α (matchedWeight k a κ Q) i j x z
    by_cases hj : j = i <;> simpa [G, cutoffWeight, rowWeight, M, β, penaltyArgument, hj] using h
  · intro x
    have hP : Continuous (fun z : ℝ => (x, z)) := continuous_const.prodMk continuous_id
    have h := hs.continuous.comp hP
    exact h
  · intro x l _ a b
    exact (continuous_cutoff_jet hs x l).aestronglyMeasurable
  · intro x z l hl
    exact (hH ha ha' hκ hκ' hQ hq k β (le_refl _) z l hl x).trans
      ((mul_le_mul_of_nonneg_left (hA x) H0.le).trans (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg K0.le A0'.le)) (by positivity)))


/-- A single constant works for all systems in the Gaussian comparison.
It precedes the rate, the variance, and the choice of row. -/
theorem weighted_systems (hr : 2 ≤ r) {aMin aMax C₀ δ α' α : ℝ}
    (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r,
      Last.Comp.Smo (linearSystem δ α' α (matchedWeight k a κ Q)) C ∧
      ∀ i j : Fin r, Last.Comp.Smo (nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j) C := by
  let first : Fin r := ⟨0, by omega⟩
  obtain ⟨C, C0, hC⟩ := linear_weighted_jets hr first (aMax := aMax)
    (α' := α') (α := α) hmin hδ
  choose D D0 hD using fun i j : Fin r =>
    nonlinear_weighted_jets hr i j (aMax := aMax) (α' := α') (α := α) hmin hδ hC₀
  let e := ∑ p : Fin r × Fin r, D p.1 p.2
  have e0 : 0 ≤ e := sum_nonneg fun p _ => (D0 p.1 p.2).le
  refine ⟨C + e, add_pos_of_pos_of_nonneg C0 e0, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k
  refine ⟨(hC ha ha' hκ hκ' hQ hq k).mono (le_add_of_nonneg_right e0), ?_⟩
  intro i j
  have hij : D i j ≤ e := by
    exact single_le_sum (f := fun p : Fin r × Fin r => D p.1 p.2)
      (fun p _ => (D0 p.1 p.2).le) (mem_univ (i, j))
  exact (hD i j ha ha' hκ hκ' hQ hq k).mono (hij.trans (le_add_of_nonneg_left C0.le))

end
end Nonlinear
