module

/- Square function bound for `A_k (1 - P_k)`. informal-proof.md sections 4d and 5iii, by the pieces
`P_s h - P_{2s} h` and a discrete Schur test. -/
public import Kato.Space.Smooth.Average
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

@[expose] public section

open MeasureTheory TauCeti Filter
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

namespace Kato.R3

variable {n : ℕ}

/-! ### Discrete Schur test -/

/-- `2^{-|i|/2}`. -/
def wg (i : ℤ) : ℝ := (√2)⁻¹ ^ i.natAbs

theorem wg_nonneg (i : ℤ) : 0 ≤ wg i := by unfold wg; positivity

theorem wg_sq (i : ℤ) : wg i ^ 2 = (2 ^ i.natAbs)⁻¹ := by
  rw [wg, ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt zero_le_two, inv_pow]

theorem inv_two_pow_le_wg (i : ℤ) : ((2 : ℝ) ^ i.natAbs)⁻¹ ≤ wg i := by
  have h1 : wg i ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))
  rw [← wg_sq]; nlinarith [wg_nonneg i]

theorem summable_wg : Summable wg := by
  have h : Summable fun m : ℕ => (√2)⁻¹ ^ m := summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt] <;> norm_num))
  exact Summable.of_nat_of_neg (by simpa [wg] using h) (by simpa [wg] using h)

/-- Total weight. -/
def Sg : ℝ≥0∞ := ∑' i, ENNReal.ofReal (wg i)

theorem Sg_ne_top : Sg ≠ ⊤ := summable_wg.tsum_ofReal_ne_top

theorem schur (g : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, (∑' j : ℤ, ENNReal.ofReal (wg (j - k)) * g j) ^ 2 ≤ Sg ^ 2 * ∑' j, g j ^ 2 := by
  have h := lintegral_rpow_lintegral_mul_le (μ := (Measure.count : Measure ℤ))
    (ν := (Measure.count : Measure ℤ)) (k := fun k j => ENNReal.ofReal (wg (j - k))) (g := g)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    one_le_two (A := Sg) (B := Sg)
    (.of_forall fun k => by
      rw [lintegral_count]
      exact ((Equiv.subRight k).tsum_eq fun i => ENNReal.ofReal (wg i)).le)
    (.of_forall fun j => by
      rw [lintegral_count]
      exact ((Equiv.subLeft j).tsum_eq fun i => ENNReal.ofReal (wg i)).le)
  simp only [lintegral_count, ENNReal.rpow_two] at h
  norm_num at h
  rwa [← pow_two] at h

/-! ### One piece -/

theorem two_zpow_sub {j k : ℤ} (h : j ≤ k) : (2 : ℝ) ^ j / 2 ^ k = (2 ^ (j - k).natAbs)⁻¹ := by
  rw [← zpow_sub₀ two_ne_zero, ← zpow_natCast, ← zpow_neg]
  congr 1; omega

/-- `1 - P_k` on `L²`. -/
def TT (n : ℕ) (k : ℤ) : L2 n →L[ℂ] L2 n :=
  ContinuousLinearMap.id ℂ (L2 n) - (sys n).j ∘L P n (2 ^ k)

theorem TT_apply (k : ℤ) (h : L2 n) : TT n k h = h - (sys n).j (P n (2 ^ k) h) := rfl

theorem piece {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) (hn : 1 ≤ n) (h : L2 n) (j k : ℤ) :
    nA k (TT n k ((sys n).j (pc (sys n) h j))) ≤
      ENNReal.ofReal (√(4 * n * (4 * (n * M) ^ 2 + 2)) + 2) *
        (ENNReal.ofReal (wg (j - k)) *
          ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1))) := by
  have hj : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hw := wg_nonneg (j - k)
  have hγ : 0 ≤ bb (sys n) h j + bb (sys n) h (j + 1) :=
    add_nonneg (bb_nonneg _ _) (bb_nonneg _ _)
  have hD := norm_D_pc_le (S := sys n) h j
  have hg := norm_pc_sq_le (S := sys n) h j
  have hF := norm_ff_le (S := sys n) h j
  have hdiv := isDiv_pc (S := sys n) h j
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity)]
  set γ := bb (sys n) h j + bb (sys n) h (j + 1)
  set c := √(4 * n * (4 * (n * M) ^ 2 + 2)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hwi := inv_two_pow_le_wg (j - k)
  rcases le_total k j with hkj | hjk
  · refine (nA_le _ _).trans ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_sub_pp_le (S := sys n) hk (pc (sys n) h j)
    refine h1.trans ?_
    have e := two_zpow_sub hkj
    rw [← Int.natAbs_neg, neg_sub] at e
    calc 2 ^ k * ‖(sys n).D (pc (sys n) h j)‖
        = 2 ^ k / 2 ^ j * (2 ^ j * ‖(sys n).D (pc (sys n) h j)‖) := by field_simp
      _ ≤ wg (j - k) * γ := by rw [e]; gcongr
      _ ≤ (c + 2) * (wg (j - k) * γ) := le_mul_of_one_le_left (by positivity) (by linarith)
  · have e := two_zpow_sub hjk
    have h1 : nA k ((sys n).j (pc (sys n) h j)) ≤ ENNReal.ofReal (c * (wg (j - k) * γ)) := by
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity)]
      refine (nA_div hM0 hM hn hdiv k hj).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [e, mul_pow c, mul_pow (wg (j - k)), wg_sq, hc, Real.sq_sqrt (by positivity)]
      have a1 : (n * (M / 2 ^ j)) ^ 2 * ‖ff (sys n) h j‖ ^ 2 ≤
          (n * (M / 2 ^ j)) ^ 2 * (2 * 2 ^ j * γ) ^ 2 := by gcongr
      have a2 : (n * (M / 2 ^ j)) ^ 2 * (2 * 2 ^ j * γ) ^ 2 = 4 * (n * M) ^ 2 * γ ^ 2 := by
        field_simp; ring
      calc _ ≤ 4 * n * ((2 : ℝ) ^ (j - k).natAbs)⁻¹ *
            (4 * (n * M) ^ 2 * γ ^ 2 + 2 * γ ^ 2) := by
              exact mul_le_mul_of_nonneg_left (add_le_add (a1.trans_eq a2) hg) (by positivity)
        _ = _ := by ring
    have h2 : ‖(sys n).j (P n (2 ^ k) ((sys n).j (pc (sys n) h j)))‖ₑ ≤
        ENNReal.ofReal (2 * (wg (j - k) * γ)) := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_pp_div_le hk hdiv).trans ?_)
      calc _ ≤ 2 * 2 ^ j * γ / 2 ^ k := by gcongr
        _ = 2 * (2 ^ j / 2 ^ k * γ) := by ring
        _ ≤ _ := by rw [e]; gcongr
    rw [TT_apply, sub_eq_add_neg, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (nA_add _ _ _).trans (add_le_add h1 ((nA_le _ _).trans ?_))
    rwa [eNorm_neg]

theorem piece_sum {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) (hn : 1 ≤ n) (h : L2 n) (k : ℤ) :
    nA k (TT n k h) ≤ ENNReal.ofReal (√(4 * n * (4 * (n * M) ^ 2 + 2)) + 2) *
        ∑' j, (ENNReal.ofReal (wg (j - k)) *
          ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1))) := by
  rw [← ENNReal.tsum_mul_left]
  set R := ∑' j, ENNReal.ofReal (√(4 * n * (4 * (n * M) ^ 2 + 2)) + 2) *
    (ENNReal.ofReal (wg (j - k)) * ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1)))
  have hlim := tendsto_sum_pc (S := sys n) (sys_D_eq_zero hn) h
  have h1 : Tendsto (fun N : ℕ => ‖TT n k (h -
      (sys n).j (∑ j ∈ Finset.Ico (-(N : ℤ)) N, pc (sys n) h j))‖ₑ + R) atTop (𝓝 (0 + R)) := by
    have h2 : Tendsto (fun N : ℕ => TT n k (h -
        (sys n).j (∑ j ∈ Finset.Ico (-(N : ℤ)) N, pc (sys n) h j))) atTop (𝓝 0) := by
      have := ((TT n k).continuous.tendsto _).comp ((tendsto_const_nhds (x := h)).sub hlim)
      rwa [sub_self, map_zero] at this
    have h3 := (continuous_eNorm.tendsto (0 : L2 n)).comp h2
    rw [eNorm_zero] at h3
    exact h3.add_const R
  rw [zero_add] at h1
  refine ge_of_tendsto' h1 fun N => ?_
  set f := (sys n).j (∑ j ∈ Finset.Ico (-(N : ℤ)) N, pc (sys n) h j) with hf
  have e : TT n k h = TT n k (h - f) + ∑ j ∈ Finset.Ico (-(N : ℤ)) N,
      TT n k ((sys n).j (pc (sys n) h j)) := by
    rw [← map_sum, ← map_sum, ← hf, ← map_add, sub_add_cancel]
  rw [e]
  refine (nA_add _ _ _).trans (add_le_add (nA_le _ _) ((nA_sum _ _ _).trans ?_))
  exact (Finset.sum_le_sum fun j _ => piece hM0 hM hn h j k).trans (sum_le_tsum _)

/-- Scalar form of 5iii. -/
theorem scalar_bound (hn : 1 ≤ n) : ∃ C : ℝ≥0, ∀ h : L2 n,
    ∑' k : ℤ, nA k (h - (sys n).j (P n (2 ^ k) h)) ^ 2 ≤ C * ‖h‖ₑ ^ 2 := by
  obtain ⟨M, hM1, hM⟩ := exists_deriv_bump1
  have hM0 : 0 ≤ M := by linarith
  set c := ENNReal.ofReal (√(4 * n * (4 * (n * M) ^ 2 + 2)) + 2)
  have hct : c ^ 2 * (Sg ^ 2 * 16) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top Sg_ne_top) (by norm_num))
  refine ⟨(c ^ 2 * (Sg ^ 2 * 16)).toNNReal, fun h => ?_⟩
  rw [ENNReal.coe_toNNReal hct]
  have hγ : ∑' j, ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1)) ^ 2 ≤
      16 * ‖h‖ₑ ^ 2 := by
    have hb := tsum_bb (S := sys n) h
    have hb' : ∑' j, ENNReal.ofReal (bb (sys n) h (j + 1)) ^ 2 =
        ∑' j, ENNReal.ofReal (bb (sys n) h j) ^ 2 :=
      (Equiv.addRight (1 : ℤ)).tsum_eq fun j => ENNReal.ofReal (bb (sys n) h j) ^ 2
    calc _ ≤ ∑' j, (2 * ENNReal.ofReal (bb (sys n) h j) ^ 2 +
          2 * ENNReal.ofReal (bb (sys n) h (j + 1)) ^ 2) := by
          refine tsum_le_tsum fun j => ?_
          have h0 := bb_nonneg (S := sys n) h j
          have h1 := bb_nonneg (S := sys n) h (j + 1)
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow h0,
            ← ENNReal.ofReal_pow h1, two_mul, two_mul, ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (bb (sys n) h j - bb (sys n) h (j + 1))]
      _ = 4 * ∑' j, ENNReal.ofReal (bb (sys n) h j) ^ 2 := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hb', ← add_mul]
          norm_num
      _ ≤ 4 * (4 * ‖h‖ₑ ^ 2) := by gcongr
      _ = _ := by rw [← mul_assoc]; norm_num
  calc _ ≤ ∑' k : ℤ, (c * ∑' j, (ENNReal.ofReal (wg (j - k)) *
        ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1)))) ^ 2 := by
        refine tsum_le_tsum fun k => ?_
        have := piece_sum hM0 hM hn h k
        rw [TT_apply] at this
        gcongr
    _ = c ^ 2 * ∑' k : ℤ, (∑' j, (ENNReal.ofReal (wg (j - k)) *
        ENNReal.ofReal (bb (sys n) h j + bb (sys n) h (j + 1)))) ^ 2 := by
        simp_rw [mul_pow, ENNReal.tsum_mul_left]
    _ ≤ c ^ 2 * (Sg ^ 2 * (16 * ‖h‖ₑ ^ 2)) := by
        gcongr; exact (schur _).trans (by gcongr)
    _ = _ := by ring

/-! ### Components -/

theorem enorm_sq_lp {G : Type*} [NormedAddCommGroup G] (f : Lp G 2 (volume : Measure (E n))) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, enorm_sq_eq' _ (Lp.aestronglyMeasurable f)]

theorem enorm_sq_comp (F : L2V n) : ‖F‖ₑ ^ 2 = ∑ i, ‖comp i F‖ₑ ^ 2 := by
  simp_rw [enorm_sq_lp]
  rw [← lintegral_finsetSum' _ fun i _ => (Lp.aestronglyMeasurable _).eNorm.pow_const 2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => comp_ae i F] with x hx
  rw [PiLp.eNorm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

theorem lintegral_avg_comp (k : ℤ) (F : L2V n) :
    ∫⁻ y, ‖avg k F y‖ₑ ^ 2 = ∑ i, nA k (comp i F) ^ 2 := by
  simp_rw [nA_sq]
  rw [← lintegral_finsetSum' _ fun i _ => (aesm_avg k _).eNorm.pow_const 2]
  refine lintegral_congr fun x => ?_
  rw [PiLp.eNorm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [avg, avg, setAverage_eq, setAverage_eq, PiLp.smul_apply]
  congr 1
  have := (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).integral_comp_comm
    (integrable_cube k (dyadicIndex k x.ofLp) F)
  refine this.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (comp_ae i F)] with y hy
  rw [hy]; rfl

/-- 5iii: dyadic versus smooth averages. -/
theorem _root_.Kato.avg_sub_smooth (n : ℕ) : ∃ C : ℝ≥0, ∀ x : H1g n,
    ∑' k : ℤ, ∫⁻ y, ‖avg k ((sys n).D (x - P n (2 ^ k) ((sys n).j x))) y‖ₑ ^ 2 ≤
      C * ‖(sys n).D x‖ₑ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun x => ?_⟩
    have h (k : ℤ) (y : E 0) : avg k ((sys 0).D (x - P 0 (2 ^ k) ((sys 0).j x))) y = 0 :=
      Subsingleton.elim _ _
    simp only [h]; simp
  obtain ⟨C, hC⟩ := scalar_bound hn
  refine ⟨C, fun x => ?_⟩
  simp_rw [lintegral_avg_comp]
  rw [Summable.tsum_finsetSum fun i _ => CompleteLattice.summable, enorm_sq_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq (tsum_congr fun k => ?_)) (hC _)
  rw [map_sub, map_sub, comp_D_P (zpow_pos two_pos k)]

end Kato.R3
