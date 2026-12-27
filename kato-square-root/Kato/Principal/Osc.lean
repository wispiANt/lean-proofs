module

/- oscillation of `(H¹)ⁿ` fields over pairs of cubes, by translations. informal-proof.md 5 ii. -/
public import Kato.Principal.Tools
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

@[expose] public section

open MeasureTheory TauCeti Filter
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

namespace Kato

variable {n : ℕ}

theorem comp_apply_ae (i : Fin n) (v : L2V n) : ∀ᵐ x, comp i v x = v x i :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- Sum of the squared gradients. -/
def gradSq (w : Fin n → H1g n) : ℝ≥0∞ := ∑ i, ‖(sys n).D (w i)‖ₑ ^ 2

theorem translate_vec (v : L2V n) (w : Fin n → H1g n) (hw : ∀ i, comp i v = (sys n).j (w i))
    (h : E n) : ∫⁻ x, ‖v (x + h) - v x‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 * gradSq w := by
  have h1 : ∀ᵐ x, ∀ i, v x i = (sys n).j (w i) x := by
    refine ae_all_iff.2 fun i => ?_
    rw [← hw i]
    exact (comp_apply_ae i v).mono fun x hx => hx.symm
  have h2 : ∀ᵐ x, ∀ i, v (x + h) i = (sys n).j (w i) (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x, ‖v (x + h) - v x‖ₑ ^ 2 =
      ∑ i, ‖(sys n).j (w i) (x + h) - (sys n).j (w i) x‖ₑ ^ 2 := by
    filter_upwards [h1, h2] with x a b
    rw [PiLp.eNorm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply, a i, b i]
  rw [lintegral_congr_ae h3, lintegral_finsetSum, gradSq, Finset.mul_sum]
  · exact Finset.sum_le_sum fun i _ => translate_le (w i) h
  · intro i _
    have hm := (Lp.stronglyMeasurable ((sys n).j (w i))).measurable
    exact ((hm.comp (measurable_add_const h)).sub hm).eNorm.pow_const 2

theorem jensen_cube (k : ℤ) (m : Fin n → ℤ) (v : L2V n) (c : EuclideanSpace ℂ (Fin n)) :
    ‖c - ⨍ x in cube k m, v x‖ₑ ^ 2 ≤
      (volume (cube k m))⁻¹ * ∫⁻ x in cube k m, ‖c - v x‖ₑ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (cube k m)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top k m)
  have : NeZero (volume.restrict (cube k m)) :=
    ⟨by simpa using volume_cube_ne_zero k m⟩
  set μ' := (volume.restrict (cube k m) Set.univ)⁻¹ • volume.restrict (cube k m) with hμ
  have hi : Integrable (fun x => v x) (volume.restrict (cube k m)) :=
    ((Lp.memLp v).restrict (cube k m)).integrable one_le_two
  have hi' : Integrable (fun x => v x) μ' := hi.to_average
  have hp : IsProbabilityMeasure μ' := isProbabilityMeasureSMul
  have e : c - ⨍ x in cube k m, v x = ∫ x, (c - v x) ∂μ' := by
    rw [integral_sub (integrable_const _) hi', integral_const, probReal_univ, one_smul]
    rfl
  have h := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := μ') (fun x => c - v x)
    (r := 2) one_le_two
  simp only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.rpow_two] at h
  rw [e]
  refine h.trans_eq ?_
  rw [hμ, lintegral_smul_measure, Measure.restrict_apply_univ, smul_eq_mul]

/-- The differences `y - x` for `x ∈ cube k m` and `y ∈ cube k (m + p)`. -/
def diffBox (k : ℤ) (p : Fin n → ℤ) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.Icc (fun i => ((p i : ℝ) - 1) * 2 ^ k) fun i => ((p i : ℝ) + 1) * 2 ^ k

theorem measurableSet_diffBox (k : ℤ) (p : Fin n → ℤ) : MeasurableSet (diffBox k p) :=
  measurableSet_Icc.preimage (WithLp.measurable_ofLp 2 _)

theorem volume_diffBox (k : ℤ) (p m : Fin n → ℤ) :
    volume (diffBox k p) = 2 ^ n * volume (cube k m) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [diffBox, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, volume_cube,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow]
  have : ∀ i, ((p i : ℝ) + 1) * 2 ^ k - ((p i : ℝ) - 1) * 2 ^ k = 2 * 2 ^ k := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

theorem mem_diffBox {k : ℤ} {m p : Fin n → ℤ} {x h : E n} (hx : x ∈ cube k m)
    (hy : x + h ∈ cube k (m + p)) : h ∈ diffBox k p := by
  rw [mem_cube_iff] at hx hy
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · have a := hx i
    have b := hy i
    simp only [PiLp.add_apply, Pi.add_apply, Int.cast_add] at b
    change _ ≤ _
    nlinarith [a.1, a.2, b.1, b.2]

theorem enorm_diffBox {k : ℤ} {p : Fin n → ℤ} {h : E n} (hh : h ∈ diffBox k p) :
    ‖h‖ₑ ^ 2 ≤ n * wt 2 p * ENNReal.ofReal ((2 ^ k) ^ 2) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [wt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖h i‖ ^ 2 ≤ ∑ _i : Fin n, ((1 + ‖p‖) * 2 ^ k) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a := hh.1 i
        have b := hh.2 i
        have c := norm_le_pi_norm p i
        rw [Int.norm_eq_abs] at c
        have d := abs_le.1 c
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [Real.norm_eq_abs, abs_le]
        dsimp only at a b
        constructor <;> nlinarith
    _ = _ := by simp; ring

/-- Oscillation over pairs of cubes with fixed offset `p`. -/
theorem osc (k : ℤ) (p : Fin n → ℤ) (v : L2V n) (w : Fin n → H1g n)
    (hw : ∀ i, comp i v = (sys n).j (w i)) :
    ∑' m : Fin n → ℤ, ∫⁻ y in cube k (m + p), ‖v y - ⨍ x in cube k m, v x‖ₑ ^ 2 ≤
      2 ^ n * n * wt 2 p * (ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w) := by
  have hvm := (Lp.stronglyMeasurable v).measurable
  set B := diffBox k p
  set V := volume (cube k (0 : Fin n → ℤ)) with hV
  have hVm (m : Fin n → ℤ) : volume (cube k m) = V := by rw [hV, volume_cube, volume_cube]
  have hF : Measurable fun z : E n × E n => ‖v (z.1 + z.2) - v z.1‖ₑ ^ 2 :=
    ((hvm.comp measurable_add).sub (hvm.comp measurable_fst)).eNorm.pow_const 2
  have hG : Measurable fun z : E n × E n => ‖v z.1 - v z.2‖ₑ ^ 2 :=
    ((hvm.comp measurable_fst).sub (hvm.comp measurable_snd)).eNorm.pow_const 2
  have step (m : Fin n → ℤ) : ∫⁻ y in cube k (m + p), ‖v y - ⨍ x in cube k m, v x‖ₑ ^ 2 ≤
      V⁻¹ * ∫⁻ x in cube k m, ∫⁻ h in B, ‖v (x + h) - v x‖ₑ ^ 2 := by
    calc _ ≤ ∫⁻ y in cube k (m + p), V⁻¹ * ∫⁻ x in cube k m, ‖v y - v x‖ₑ ^ 2 := by
          refine lintegral_mono fun y => ?_
          rw [← hVm m]
          exact jensen_cube k m v (v y)
      _ = V⁻¹ * ∫⁻ x in cube k m, ∫⁻ y in cube k (m + p), ‖v y - v x‖ₑ ^ 2 := by
          rw [lintegral_const_mul _ hG.lintegral_prod_right', lintegral_lintegral_swap]
          exact hG.aemeasurable
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          refine setLIntegral_mono' (measurableSet_cube k m) fun x hx => ?_
          rw [← lintegral_indicator (measurableSet_cube _ _),
            ← lintegral_indicator (measurableSet_diffBox k p),
            ← lintegral_add_left_eq_self _ x]
          refine lintegral_mono fun h => ?_
          by_cases hy : x + h ∈ cube k (m + p)
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (mem_diffBox hx hy)]
          · rw [Set.indicator_of_notMem hy]; exact zero_le
  calc _ ≤ ∑' m : Fin n → ℤ, V⁻¹ * ∫⁻ x in cube k m, ∫⁻ h in B, ‖v (x + h) - v x‖ₑ ^ 2 :=
        tsum_le_tsum step
    _ = V⁻¹ * ∫⁻ h in B, ∫⁻ x, ‖v (x + h) - v x‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left, ← lintegral_cubes k, lintegral_lintegral_swap]
        exact hF.aemeasurable
    _ ≤ V⁻¹ * ∫⁻ _h in B, n * wt 2 p * ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w := by
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono' (measurableSet_diffBox k p) fun h hh => ?_
        exact (translate_vec v w hw h).trans (by gcongr; exact enorm_diffBox hh)
    _ = (V⁻¹ * V) * (2 ^ n * n * wt 2 p * (ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w)) := by
        rw [setLIntegral_const, volume_diffBox k p 0]; ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel (volume_cube_ne_zero _ _) (volume_cube_ne_top _ _), one_mul]

end Kato
