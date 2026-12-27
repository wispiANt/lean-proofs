module

/- from test fields on each cube to the dyadic Carleson embedding. informal-proof.md section 6, (CB), iv. -/
public import Mathlib.MeasureTheory.Function.Floor
public import Kato.Principal
public import TauCeti.Analysis.Normed.Module.Cone
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.StoppingTime
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Carleson
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace Kato.R5

variable {n : ℕ}

/-! ### Transfer between `EuclideanSpace` and `Fin n → ℝ` -/

theorem emb_toLp : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding

theorem lint_cube (k : ℤ) (m : Fin n → ℤ) (f : E n → ℝ≥0∞) :
    ∫⁻ x in dyadicCube k m, f (WithLp.toLp 2 x) = ∫⁻ x in cube k m, f x :=
  (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb emb_toLp f (cube k m)

theorem int_cube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℤ) (m : Fin n → ℤ)
    (f : E n → F) : ∫ x in dyadicCube k m, f (WithLp.toLp 2 x) = ∫ x in cube k m, f x :=
  (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb emb_toLp f (cube k m)

theorem vol_cube (k : ℤ) (m : Fin n → ℤ) : volume (dyadicCube k m) = volume (cube k m) := by
  simpa using lint_cube k m (fun _ => 1)

theorem avg_cube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℤ) (m : Fin n → ℤ)
    (f : E n → F) : ⨍ x in dyadicCube k m, f (WithLp.toLp 2 x) = ⨍ x in cube k m, f x := by
  rw [setAverage_eq, setAverage_eq, int_cube, Measure.real, Measure.real, vol_cube]

theorem dyadicScale_two_zpow (j : ℤ) : dyadicScale ((2 : ℝ) ^ j) = j := by
  rw [dyadicScale_def, ← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num), Int.ceil_intCast]

theorem dyadicAverage_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℤ)
    (f : E n → F) (x : Fin n → ℝ) :
    dyadicAverage (fun y => f (WithLp.toLp 2 y)) x (2 ^ j) = avg j f (WithLp.toLp 2 x) := by
  rw [dyadicAverage_def, dyadicScale_two_zpow, avg_cube]; rfl

/-! ### The measure -/

/-- `Σ_k ‖γ_k‖² dx ⊗ δ_{2ᵏ}`. -/
def nu (γ : ℤ → E n → EuclideanSpace ℂ (Fin n)) : Measure ((Fin n → ℝ) × ℝ) :=
  Measure.sum fun j : ℤ =>
    (volume.withDensity fun x => ‖γ j (WithLp.toLp 2 x)‖ₑ ^ 2).map fun x => (x, (2 : ℝ) ^ j)

/-- `γ` as a function on the half space. -/
def Gam (γ : ℤ → E n → EuclideanSpace ℂ (Fin n)) (p : (Fin n → ℝ) × ℝ) : EuclideanSpace ℂ (Fin n) :=
  γ (dyadicScale p.2) (WithLp.toLp 2 p.1)

variable {γ : ℤ → E n → EuclideanSpace ℂ (Fin n)}

theorem Gam_zpow (x : Fin n → ℝ) (j : ℤ) : Gam γ (x, (2 : ℝ) ^ j) = γ j (WithLp.toLp 2 x) := by
  simp only [Gam, dyadicScale_two_zpow]

theorem measurable_Gam (hγ : ∀ k, Measurable (γ k)) : Measurable (Gam γ) := by
  have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => dyadicScale p.2 := by
    simp only [dyadicScale_def, Real.logb]
    exact Int.measurable_ceil.comp ((Real.measurable_log.comp measurable_snd).div_const _)
  exact measurable_select (F := fun j (p : (Fin n → ℝ) × ℝ) => γ j (WithLp.toLp 2 p.1))
    (fun j => (hγ j).comp (emb_toLp.measurable.comp measurable_fst)) h1

theorem nu_apply {S : Set ((Fin n → ℝ) × ℝ)} (hS : MeasurableSet S) :
    nu γ S = ∑' j : ℤ, ∫⁻ x in {x | (x, (2 : ℝ) ^ j) ∈ S}, ‖γ j (WithLp.toLp 2 x)‖ₑ ^ 2 := by
  have h (j : ℤ) : Measurable fun x : Fin n → ℝ => (x, (2 : ℝ) ^ j) :=
    measurable_id.prodMk measurable_const
  rw [nu, Measure.sum_apply _ hS]
  refine tsum_congr fun j => ?_
  rw [Measure.map_apply (h j) hS, withDensity_apply _ (h j hS)]
  rfl

theorem nu_restrict (hγ : ∀ k, Measurable (γ k)) : (nu γ).restrict {p | Gam γ p ≠ 0} = nu γ := by
  have h0 : MeasurableSet {p | Gam γ p = 0} := measurable_Gam hγ (measurableSet_singleton 0)
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simp only [ne_eq, Set.mem_ofPred_eq, not_not]
  rw [nu_apply h0, tsum_eq_zero_iff]
  intro j
  have h1 : MeasurableSet {x : Fin n → ℝ | (x, (2 : ℝ) ^ j) ∈ {p | Gam γ p = 0}} :=
    (measurable_id.prodMk measurable_const) h0
  rw [setLIntegral_congr_fun (g := fun _ => 0) h1 fun x hx => ?_, lintegral_zero]
  have : Gam γ (x, (2 : ℝ) ^ j) = 0 := hx
  rw [Gam_zpow] at this
  simp [this]

theorem box_iff {k j : ℤ} {m : Fin n → ℤ} {x : Fin n → ℝ} :
    (x, (2 : ℝ) ^ j) ∈ dyadicCarlesonBox k m ↔ x ∈ dyadicCube k m ∧ j ≤ k := by
  rw [mem_dyadicCarlesonBox, zpow_le_zpow_iff_right₀ one_lt_two]
  exact and_congr_right fun _ => and_iff_right (zpow_pos two_pos j)

/-- The level-`j` slice of the Carleson box over `cube k m`. -/
def slice (k : ℤ) (m : Fin n → ℤ) (j : ℤ) : Set (E n) := {x | x ∈ cube k m ∧ j ≤ k}

theorem slice_of_le {k j : ℤ} (h : j ≤ k) (m : Fin n → ℤ) : slice k m j = cube k m := by
  ext x; simp [slice, h]

theorem slice_of_not_le {k j : ℤ} (h : ¬j ≤ k) (m : Fin n → ℤ) : slice k m j = ∅ := by
  ext x; simp [slice, h]

theorem lint_slice (k j : ℤ) (m : Fin n → ℤ) (f : E n → ℝ≥0∞) :
    ∫⁻ x in {x | (x, (2 : ℝ) ^ j) ∈ dyadicCarlesonBox k m}, f (WithLp.toLp 2 x) =
      ∫⁻ x in slice k m j, f x := by
  simp only [box_iff]
  exact (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb emb_toLp f (slice k m j)

/-- A test field for the cube `cube k m` and the direction `w`. -/
def IsTest (γ : ℤ → E n → EuclideanSpace ℂ (Fin n)) (M : ℝ) (Cs : ℝ≥0) (k : ℤ) (m : Fin n → ℤ)
    (w : EuclideanSpace ℂ (Fin n)) (F : L2V n) : Prop :=
  ∫ x in cube k m, ‖F x‖ ^ 2 ≤ M * volume.real (cube k m) ∧
  7 / 8 ≤ (⟪w, ⨍ x in cube k m, F x⟫_ℂ).re ∧
  ∑' j : ℤ, ∫⁻ x in slice k m j, ‖⟪γ j x, avg j F x⟫_ℂ‖ₑ ^ 2 ≤ Cs * volume (cube k m)

/-- One cone. -/
theorem cone_bound {M : ℝ} (hM : 0 < M) {Cs : ℝ≥0} (hγ : ∀ k, Measurable (γ k))
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ ≤ 1) (h : ∀ k m, ∃ F, IsTest γ M Cs k m w F) :
    ((nu γ).restrict {p | Gam γ p ≠ 0 ∧
      ‖‖Gam γ p‖⁻¹ • Gam γ p - w‖ ≤ stoppingTimeDensity M (7 / 8)}).dyadicCarlesonNorm ≤
      4 * Cs / ENNReal.ofReal (stoppingTimeDensity M (7 / 8)) := by
  have hη : 0 < stoppingTimeDensity M (7 / 8) := stoppingTimeDensity_pos hM (by norm_num)
  refine Measure.dyadicCarlesonNorm_le_div_of_sawtooth _ (ENNReal.ofReal_pos.2 hη).ne' fun k m => ?_
  obtain ⟨F, h1, h2, h3⟩ := h k m
  have hF : MemLp (fun y => F (WithLp.toLp 2 y)) 2 volume :=
    (Lp.memLp F).comp_measurePreserving (PiLp.volume_preserving_toLp (Fin n))
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_stoppingCubes_sawtooth (𝕜 := ℂ) (M := M) (β := 7 / 8)
    (k := k) (m := m) hw (hF.restrict _)
    (by rw [int_cube k m fun x => ‖F x‖ ^ 2, Measure.real, vol_cube]; exact h1) (by norm_num)
    (by rw [avg_cube k m F]; exact h2)
  refine ⟨T, fun p hp => (hT1 p hp).2, hT2, hT3, ?_⟩
  set cone := {p | Gam γ p ≠ 0 ∧
      ‖‖Gam γ p‖⁻¹ • Gam γ p - w‖ ≤ stoppingTimeDensity M (7 / 8)}
  have hG := measurable_Gam hγ
  have mcone : MeasurableSet cone :=
    ((hG (measurableSet_singleton 0)).compl).inter
      (measurableSet_le ((hG.norm.inv.smul hG).sub_const w).norm measurable_const)
  have mS : MeasurableSet (dyadicCarlesonBox k m \ ⋃ p ∈ T, dyadicCarlesonBox p.1 p.2) :=
    (measurableSet_dyadicCarlesonBox k m).diff
      (MeasurableSet.biUnion T.to_countable fun p _ => measurableSet_dyadicCarlesonBox p.1 p.2)
  rw [Measure.restrict_apply mS, nu_apply (mS.inter mcone)]
  calc _ ≤ ∑' j : ℤ, ∫⁻ x in slice k m j, 4 * ‖⟪γ j x, avg j F x⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_le_tsum fun j => ?_
        rw [← lint_slice k j m fun x => 4 * ‖⟪γ j x, avg j F x⟫_ℂ‖ₑ ^ 2]
        refine (setLIntegral_mono' ((measurable_id.prodMk measurable_const) (mS.inter mcone))
          fun x hx => ?_).trans (lintegral_mono_set fun x hx => hx.1.1)
        have h4 := (hT4 _ hx.1).2.2 (Gam γ (x, (2 : ℝ) ^ j)) (Or.inr hx.2.2)
        change _ ≤ 2 * ‖⟪_, dyadicAverage (fun y => F (WithLp.toLp 2 y)) x (2 ^ j)⟫_ℂ‖ at h4
        rw [dyadicAverage_eq j F x, Gam_zpow] at h4
        have h5 := ENNReal.ofReal_le_ofReal h4
        rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ofReal_norm] at h5
        refine (pow_le_pow_left₀ zero_le h5 2).trans (le_of_eq ?_)
        rw [mul_pow]; norm_num
    _ = 4 * ∑' j : ℤ, ∫⁻ x in slice k m j, ‖⟪γ j x, avg j F x⟫_ℂ‖ₑ ^ 2 := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => lintegral_const_mul' _ _ (by simp)
    _ ≤ 4 * (Cs * volume (cube k m)) := by gcongr
    _ = _ := by rw [vol_cube, mul_assoc]

/-- Packing for `a_Q = ∫_Q ‖γ_Q‖²` from the Carleson measure bound. -/
theorem packing (hn : 1 ≤ n) (k : ℤ) (m : Fin n → ℤ) :
    ∑' q : {q : ℤ × (Fin n → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m},
      ∫⁻ x in dyadicCube q.1.1 q.1.2, ‖γ q.1.1 (WithLp.toLp 2 x)‖ₑ ^ 2 ≤
      nu γ (dyadicCarlesonBox k m) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [nu_apply (measurableSet_dyadicCarlesonBox k m),
    tsum_subtype {q : ℤ × (Fin n → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m}
      fun q => ∫⁻ x in dyadicCube q.1 q.2, ‖γ q.1 (WithLp.toLp 2 x)‖ₑ ^ 2, tsum_prod']
  refine tsum_le_tsum fun j => ?_
  by_cases hj : j ≤ k
  · have : {x : Fin n → ℝ | (x, (2 : ℝ) ^ j) ∈ dyadicCarlesonBox k m} = dyadicCube k m := by
      ext x; simp only [Set.mem_ofPred_eq, box_iff, hj, and_true]
    rw [this, setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset hj,
      tsum_subtype {m' | dyadicCube j m' ⊆ dyadicCube k m}
        fun m' => ∫⁻ x in dyadicCube j m', ‖γ j (WithLp.toLp 2 x)‖ₑ ^ 2]
    exact le_of_eq (tsum_congr fun m' => rfl)
  · refine le_of_eq_of_le (tsum_eq_zero_iff.2 fun m' => ?_) zero_le
    exact Set.indicator_of_notMem (fun h => hj (le_of_dyadicCube_subset h)) _

/-- **T(b) for principal parts**: test fields on all cubes imply the embedding. -/
theorem embedding_of_tests (n : ℕ) (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) (Cs : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ γ : ℤ → E n → EuclideanSpace ℂ (Fin n), (∀ k, Measurable (γ k)) →
      (∀ k m w, ‖w‖ = 1 → ∃ F, IsTest γ M Cs k m w F) →
      ∀ F : L2V n, ∑' k : ℤ, ∫⁻ y, ‖⟪γ k y, avg k F y⟫_ℂ‖ₑ ^ 2 ≤ C * ‖F‖ₑ ^ 2 := by
  have hη : 0 < stoppingTimeDensity M (7 / 8) := stoppingTimeDensity_pos hM (by norm_num)
  obtain ⟨W, hW1, hW2⟩ := exists_finset_sphere_cone_cover (E := EuclideanSpace ℂ (Fin n)) hη
  have hB : 4 * (W.card * (4 * (Cs : ℝ≥0∞) / ENNReal.ofReal (stoppingTimeDensity M (7 / 8)))) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
        (ENNReal.ofReal_pos.2 hη).ne'))
  lift 4 * (W.card * (4 * (Cs : ℝ≥0∞) / ENNReal.ofReal (stoppingTimeDensity M (7 / 8)))) to ℝ≥0
    using hB with C hC
  refine ⟨C, fun γ hγ h F => ?_⟩
  have h1 := Measure.dyadicCarlesonNorm_restrict_support_le_of_cone_cover (nu γ) (Gam γ) hW2
    fun w hw => cone_bound hM hγ (hW1 w hw).le fun k m => h k m w (hW1 w hw)
  rw [nu_restrict hγ] at h1
  have h2 := tsum_mul_enorm_setAverage_sq_le
    (a := fun q => ∫⁻ x in dyadicCube q.1 q.2, ‖γ q.1 (WithLp.toLp 2 x)‖ₑ ^ 2)
    (fun k m => (packing hn k m).trans (Measure.dyadicCarlesonNorm_le_iff.1 h1 k m))
    (fun y => F (WithLp.toLp 2 y))
  rw [← hC, tsum_prod', (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb emb_toLp
    fun x => ‖F x‖ₑ ^ 2, ← enorm_sq_eq] at h2
  refine (tsum_le_tsum fun k => ?_).trans h2
  rw [lintegral_cubes k]
  refine tsum_le_tsum fun m => ?_
  rw [lint_cube k m fun x => ‖γ k x‖ₑ ^ 2, avg_cube k m F,
    ← lintegral_mul_const _ ((hγ k).eNorm.pow_const 2)]
  refine setLIntegral_mono' (measurableSet_cube k m) fun y hy => ?_
  rw [avg_eq hy, ← mul_pow]
  exact pow_le_pow_left₀ zero_le (eNorm_inner_le_eNorm (𝕜 := ℂ) _ _) 2

end Kato.R5
