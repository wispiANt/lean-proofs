module

public import Joined.G4Half.NearSuper
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The near-half estimate `E H² ≤ C e^θ`, uniformly in the dimension. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent, `exp(-3(r-1))/(4r)`. -/
noncomputable def expo (r : ℝ) : ℝ := 1 / (4 * r) * rexp (-(3 * (r - 1)))

lemma expo_pos {r : ℝ} (hr : 2 ≤ r) : 0 < expo r := by unfold expo; positivity

lemma continuousAt_V {f : E → ℝ} (hf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {s : ℝ} (hs : 0 < s) {x : E}
    (hp : 0 < heat f s x) (hp1 : heat f s x < 1) :
    ContinuousAt (fun p : ℝ × E ↦ V f p.1 p.2) (s, x) :=
  (show ContinuousAt probit (heat f s x) from continuousAt_probit hp hp1).comp_of_eq
    (continuousAt_heat hf h0 h1 hs x) rfl

lemma continuousAt_rowV {A : Set E} (hA : MeasurableSet A)
    (hA0 : 0 < (stdGaussian E).real A) (hA1 : (stdGaussian E).real A < 1) (α : ℝ) (i : ι)
    {p : ℝ × Rows ι E} (ht : 0 < 1 - p.1) :
    ContinuousAt (fun p : ℝ × Rows ι E ↦ V (ind A) (1 - p.1) (rot α p.2 i)) p := by
  have h2 : ContinuousAt (fun q : ℝ × E ↦ V (ind A) q.1 q.2) (1 - p.1, rot α p.2 i) :=
    continuousAt_V (measurable_ind hA) (ind_nonneg A) (ind_le_one A) ht
      (heat_ind_pos hA hA0 ht _) (heat_ind_lt_one hA hA1 ht _)
  have h3 : Continuous fun p : ℝ × Rows ι E ↦ ((1 - p.1, rot α p.2 i) : ℝ × E) :=
    (by fun_prop : Continuous fun p : ℝ × Rows ι E ↦ 1 - p.1).prodMk
      ((continuous_rot α i).comp continuous_snd)
  exact ContinuousAt.comp (g := fun q : ℝ × E ↦ V (ind A) q.1 q.2)
    (f := fun p : ℝ × Rows ι E ↦ ((1 - p.1, rot α p.2 i) : ℝ × E)) h2 h3.continuousAt

lemma continuous_rowV {A : Set E} (hA : MeasurableSet A)
    (hA0 : 0 < (stdGaussian E).real A) (hA1 : (stdGaussian E).real A < 1) (α : ℝ) (i : ι)
    {s : ℝ} (ht : 0 < 1 - s) :
    Continuous fun z : Rows ι E ↦ V (ind A) (1 - s) (√s • rot α z i) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have h2 := continuousAt_V (measurable_ind hA) (ind_nonneg A) (ind_le_one A) ht
    (heat_ind_pos hA hA0 ht (√s • rot α z i)) (heat_ind_lt_one hA hA1 ht _)
  have h3 : Continuous fun z : Rows ι E ↦ ((1 - s, √s • rot α z i) : ℝ × E) :=
    continuous_const.prodMk ((continuous_rot α i).const_smul _)
  exact ContinuousAt.comp (g := fun q : ℝ × E ↦ V (ind A) q.1 q.2)
    (f := fun z : Rows ι E ↦ ((1 - s, √s • rot α z i) : ℝ × E)) h2 h3.continuousAt

set_option maxHeartbeats 800000 in
/-- The supersolution bound for the rows. -/
lemma psi_bound (hcard : 2 ≤ Fintype.card ι) {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : ι → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (hA0 : 0 < (stdGaussian E).real A) (hA1 : (stdGaussian E).real A < 1)
    {α η s₁ : ℝ} (hα : α ^ 2 * (1 - 1 / (Fintype.card ι : ℝ)) = 1) (hη : 0 < η)
    (hs0 : 0 ≤ s₁) (hs1 : s₁ ≤ 1 - 1 / ((Fintype.card ι : ℝ) - 1)) :
    Integrable (fun z : Rows ι E ↦ Psi (ind A) α (expo (Fintype.card ι))
      (1 / (4 * (Fintype.card ι : ℝ))) ((Fintype.card ι : ℝ) - 1) η s₁ (√s₁ • z))
      (stdGaussian (Rows ι E)) ∧
    ∫ z : Rows ι E, Psi (ind A) α (expo (Fintype.card ι)) (1 / (4 * (Fintype.card ι : ℝ)))
      ((Fintype.card ι : ℝ) - 1) η s₁ (√s₁ • z) ∂(stdGaussian (Rows ι E)) ≤
    Psi (ind A) α (expo (Fintype.card ι)) (1 / (4 * (Fintype.card ι : ℝ)))
      ((Fintype.card ι : ℝ) - 1) η 0 (0 : Rows ι E) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  have hr2 : (2 : ℝ) ≤ r := by rw [hr]; exact_mod_cast hcard
  have hL : 0 < r - 1 := by linarith
  have hm := measurable_ind hA
  have h0 := ind_nonneg A
  have h1 := ind_le_one A
  have hlt : ∀ s, s ≤ s₁ → 0 < 1 - s := by
    intro s hs
    have : 0 < 1 / (r - 1) := by positivity
    linarith
  have hsum : ∀ s, s ≤ s₁ → ∀ z : Rows ι E, ∑ i, V (ind A) (1 - s) (rot α z i) ≤ 0 :=
    fun s hs z ↦ sum_score_nonpos hcard hA hno hA0 hA1 (hlt s hs) (sum_rot α z)
  have hκ : 0 < 1 / (4 * r) := by positivity
  refine compare (Pi.orthonormalBasis fun _ : ι ↦ stdOrthonormalBasis ℝ E) hs0 ?_
    (fun s _ x ↦ (exp_pos _).le) ?_
  · intro p hp
    have hp2 : p.1 ≤ s₁ := hp.1.2
    have ht := hlt _ hp2
    have hVc : ∀ i, ContinuousAt
        (fun p : ℝ × Rows ι E ↦ V (ind A) (1 - p.1) (rot α p.2 i)) p :=
      fun i ↦ continuousAt_rowV hA hA0 hA1 α i ht
    have hsumc : ContinuousAt (fun p : ℝ × Rows ι E ↦
        ∑ i, V (ind A) (1 - p.1) (rot α p.2 i)) p := tendsto_finsetSum _ fun i _ ↦ hVc i
    have hsqc : ContinuousAt (fun p : ℝ × Rows ι E ↦
        ∑ i, V (ind A) (1 - p.1) (rot α p.2 i) ^ 2) p :=
      tendsto_finsetSum _ fun i _ ↦ (hVc i).pow 2
    have hpos : η - ∑ i, V (ind A) (1 - p.1) (rot α p.2 i) ≠ 0 := by
      have := hsum _ hp2 p.2; linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold Psi
    refine ContinuousAt.rexp (((continuousAt_const.mul
      ((continuousAt_const.sub hsumc).log hpos)).add (ContinuousAt.mul ?_ hsqc)).add ?_)
    · exact Continuous.continuousAt (by fun_prop)
    · exact Continuous.continuousAt (by fun_prop)
  · intro s hs z
    have ht := hlt _ hs.2.le
    have hexp : 1 / (4 * r) * rexp (-(3 * (r - 1)) * s) ≤ 1 / (4 * r) := by
      refine mul_le_of_le_one_right hκ.le (exp_le_one_iff.2 ?_)
      have := mul_nonneg hL.le hs.1; nlinarith
    refine psi_super hcard hm h0 h1 (by linarith) (fun x ↦ heat_ind_pos hA hA0 ht x)
      (fun x ↦ heat_ind_lt_one hA hA1 ht x) hα hL.le ?_ (hsum s hs.2.le) hη (expo_pos hr2) ?_ ?_
      hexp z
    · rw [div_le_iff₀ ht]
      have h3 : 1 / (r - 1) ≤ 1 - s := by linarith [hs.2]
      rw [div_le_iff₀ hL] at h3; linarith
    · unfold expo
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hκ.le
      have : s ≤ 1 := by linarith
      nlinarith
    · have h3 : expo r ≤ 1 / (4 * r) := by
        unfold expo
        exact mul_le_of_le_one_right hκ.le (exp_le_one_iff.2 (by linarith))
      refine h3.trans ?_
      gcongr; linarith

omit [DecidableEq ι] in
/-- Pointwise: `H²` is at most a constant times the supersolution. -/
lemma sq_le_psi {u : ι → ℝ} {θ a η r L s : ℝ} (hr : r = (Fintype.card ι : ℝ)) (hu : ∑ i, u i ≤ 0)
    (hη : 0 < η) (hη1 : η ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθa : θ ≤ a) (hL : 0 ≤ L)
    (hs1 : s ≤ 1) :
    (∑ i, u i) ^ 2 ≤ (3 + 2 * r / θ) * rexp L *
      rexp (θ * log (η - ∑ i, u i) + a * ∑ i, u i ^ 2 + -L * s) := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  set S := ∑ i, u i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  set h := η - ∑ i, u i with hh
  have hh0 : 0 < h := by linarith
  have h1 : (∑ i, u i) ^ 2 ≤ r * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := u)
    rwa [Finset.card_univ, ← hr] at this
  have h2 : (∑ i, u i) ^ 2 ≤ h ^ 2 := by rw [hh]; nlinarith
  have h3 : h ^ 2 ≤ 2 + 2 * (r * S) := by
    have : h ^ 2 ≤ 2 * η ^ 2 + 2 * (∑ i, u i) ^ 2 := by
      rw [hh]; nlinarith [sq_nonneg (η + ∑ i, u i)]
    nlinarith
  have h4 : h ^ 2 = rexp (θ * log h) * rexp ((2 - θ) * log h) := by
    rw [← exp_add, show θ * log h + (2 - θ) * log h = log h + log h by ring, exp_add,
      exp_log hh0]; ring
  have h5 : rexp ((2 - θ) * log h) ≤ 3 + 2 * (r * S) := by
    rcases le_total h 1 with h6 | h6
    · have : rexp ((2 - θ) * log h) ≤ 1 := exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos hh0.le h6))
      nlinarith [mul_nonneg hr0 hS0]
    · have : rexp ((2 - θ) * log h) ≤ h ^ 2 := by
        have e : h ^ 2 = rexp (2 * log h) := by
          rw [show 2 * log h = log h + log h by ring, exp_add, exp_log hh0]; ring
        rw [e]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg h6))
      linarith
  have h7 : 3 + 2 * (r * S) ≤ (3 + 2 * r / θ) * rexp (a * S) := by
    have h8 : θ * S ≤ rexp (a * S) := by
      have h9 : θ * S ≤ a * S := mul_le_mul_of_nonneg_right hθa hS0
      linarith [add_one_le_exp (a * S)]
    have h10 : 1 ≤ rexp (a * S) := one_le_exp (mul_nonneg (hθ0.le.trans hθa) hS0)
    have h11 : 2 * (r * S) = 2 * r / θ * (θ * S) := by field_simp
    have h12 : 2 * r / θ * (θ * S) ≤ 2 * r / θ * rexp (a * S) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    rw [h11]; linarith
  have h13 : 1 ≤ rexp L * rexp (-L * s) := by
    rw [← exp_add]; exact one_le_exp (by nlinarith)
  have hC : 0 ≤ 3 + 2 * r / θ := by positivity
  calc (∑ i, u i) ^ 2 ≤ rexp (θ * log h) * rexp ((2 - θ) * log h) := h2.trans h4.le
    _ ≤ rexp (θ * log h) * ((3 + 2 * r / θ) * rexp (a * S)) := by
        gcongr; exact h5.trans h7
    _ ≤ rexp (θ * log h) * ((3 + 2 * r / θ) * rexp (a * S)) * (rexp L * rexp (-L * s)) :=
        le_mul_of_one_le_right (by positivity) h13
    _ = _ := by rw [exp_add, exp_add]; ring

/-- Scores near one half. -/
lemma probit_near_half {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 10) :
    -(5 * e) ≤ probit (1 / 2 - e) ∧ probit (1 / 2 - e) ≤ 0 := by
  have hp : (0 : ℝ) < 1 / 2 - e := by linarith
  have hp1 : 1 / 2 - e < 1 := by linarith
  constructor
  · rw [le_probit_iff hp hp1, Phi_neg]
    have h2 := Phi_sub (a := 0) (b := 5 * e)
    have h3 : ∫ _t in (0 : ℝ)..(5 * e), (1 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..(5 * e), phi t := by
      refine intervalIntegral.integral_mono_on (by linarith) (by simp)
        (continuous_phi.intervalIntegrable _ _) fun t ht ↦ ?_
      have h4 : t ≤ 1 / 2 := by linarith [ht.2]
      have h5 : phi (1 / 2) ≤ phi t := phi_le_of_abs_le (by
        rw [abs_of_nonneg ht.1, abs_of_nonneg (by norm_num)]; exact h4)
      refine le_trans ?_ h5
      rw [phi_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h6 : √(2 * π) ≤ 3 := by
        rw [sqrt_le_left (by norm_num)]; nlinarith [pi_lt_four]
      have h7 := add_one_le_exp (-(1 / 2 : ℝ) ^ 2 / 2)
      linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
    rw [Phi_zero] at h2
    linarith
  · rw [probit_le_iff hp hp1, Phi_zero]; linarith

/-- The constant. -/
noncomputable def nearC (r : ℝ) : ℝ :=
  (3 + 2 * r / expo r) * rexp (r - 1) * rexp 1 * (5 * r) ^ expo r

set_option maxHeartbeats 1600000 in
/-- **Near-half estimate**, on the space of independent rows. -/
theorem near_half_rows (hcard : 2 ≤ Fintype.card ι) {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : ι → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (hA0 : 2 / 5 ≤ (stdGaussian E).real A)
    {α s : ℝ} (hα : α ^ 2 * (1 - 1 / (Fintype.card ι : ℝ)) = 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 - 1 / ((Fintype.card ι : ℝ) - 1)) :
    (∀ z : Rows ι E, ∑ i, V (ind A) (1 - s) (√s • rot α z i) ≤ 0) ∧
    Integrable (fun z : Rows ι E ↦ (∑ i, V (ind A) (1 - s) (√s • rot α z i)) ^ 2)
      (stdGaussian (Rows ι E)) ∧
    ∫ z : Rows ι E, (∑ i, V (ind A) (1 - s) (√s • rot α z i)) ^ 2 ∂(stdGaussian (Rows ι E)) ≤
      nearC (Fintype.card ι) * (1 / 2 - (stdGaussian E).real A) ^ expo (Fintype.card ι) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  have hr2 : (2 : ℝ) ≤ r := by rw [hr]; exact_mod_cast hcard
  have hhalf : (stdGaussian E).real A ≤ 1 / 2 := by
    have h1 := no_zero_sum_le hcard (fun _ ↦ hA) hno (a := fun _ : ι ↦ probit ((stdGaussian E).real A))
    by_contra hcon
    push Not at hcon
    have h2 : 0 < (stdGaussian E).real A := by linarith
    have h3 : (stdGaussian E).real A < 1 := by
      refine lt_of_le_of_ne measureReal_le_one fun h ↦ ?_
      have := no_zero_sum_le hcard (fun _ ↦ hA) hno (a := fun _ : ι ↦ 1) (fun _ ↦ by
        rw [h]; exact (Phi_lt_one _).le)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hr] at this
      linarith
    have h4 := h1 fun _ ↦ (Phi_probit h2 h3).le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hr] at h4
    have h5 : 0 < probit ((stdGaussian E).real A) := by
      rw [lt_probit_iff h2 h3, Phi_zero]; exact hcon
    nlinarith
  have hpos : 0 < (stdGaussian E).real A := by linarith
  have hlt : (stdGaussian E).real A < 1 := by linarith
  have ht : 0 < 1 - s := by
    have : 0 < 1 / (r - 1) := by have : 0 < r - 1 := by linarith
                                 positivity
    linarith
  have hsum : ∀ z : Rows ι E, ∑ i, V (ind A) (1 - s) (√s • rot α z i) ≤ 0 := by
    intro z
    refine sum_score_nonpos hcard hA hno hpos hlt ht ?_
    rw [← Finset.smul_sum, sum_rot, smul_zero]
  have hθ0 := expo_pos hr2
  set θ := expo r with hθ
  have hκ : (1 : ℝ) / (4 * r) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hθ1 : θ ≤ 1 / 8 := by
    refine le_trans ?_ hκ
    rw [hθ]; unfold expo
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))
  set K := (3 + 2 * r / θ) * rexp (r - 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ η, 0 < η → η ≤ 1 → ∀ z : Rows ι E,
      (∑ i, V (ind A) (1 - s) (√s • rot α z i)) ^ 2 ≤
        K * Psi (ind A) α θ (1 / (4 * r)) (r - 1) η s (√s • z) := by
    intro η h1 h2 z
    unfold Psi
    simp only [rot_smul]
    refine sq_le_psi hr (hsum z) h1 h2 hθ0 (by linarith) ?_ (by linarith) (by linarith)
    rw [hθ]; unfold expo
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have : s ≤ 1 := by linarith
    nlinarith
  have hVc : ∀ i, Continuous fun z : Rows ι E ↦ V (ind A) (1 - s) (√s • rot α z i) :=
    fun i ↦ continuous_rowV hA hpos hlt α i ht
  have hint : Integrable (fun z : Rows ι E ↦ (∑ i, V (ind A) (1 - s) (√s • rot α z i)) ^ 2)
      (stdGaussian (Rows ι E)) := by
    have h1 := (psi_bound hcard hA hno hpos hlt hα one_pos hs0 hs1).1.const_mul K
    refine h1.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
    · exact ((continuous_finsetSum _ fun i _ ↦ hVc i).pow 2).aestronglyMeasurable
    · rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt 1 one_pos le_rfl z
  refine ⟨hsum, hint, ?_⟩
  set e := 1 / 2 - (stdGaussian E).real A with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 / 10 := by linarith
  obtain ⟨hu1, hu2⟩ := probit_near_half he0 he1
  have hstart : ∀ i, V (ind A) (1 - 0) (rot α (0 : Rows ι E) i) = probit (1 / 2 - e) := by
    intro i
    rw [rot_zero, V, heat_ind hA, he]
    simp
  have hbd : ∀ η, 0 < η → η ≤ 1 →
      ∫ z : Rows ι E, (∑ i, V (ind A) (1 - s) (√s • rot α z i)) ^ 2 ∂(stdGaussian (Rows ι E)) ≤
        K * (rexp 1 * (η + 5 * r * e) ^ θ) := by
    intro η h1 h2
    obtain ⟨i1, i2⟩ := psi_bound hcard hA hno hpos hlt hα h1 hs0 hs1
    refine (integral_mono hint (i1.const_mul K) (hpt η h1 h2)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (i2.trans ?_) hK0
    unfold Psi
    simp only [hstart, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hr, mul_zero, exp_zero,
      mul_one, add_zero]
    set u := probit (1 / 2 - e)
    have h3 : 0 < η - r * u := by nlinarith
    have h4 : η - r * u ≤ η + 5 * r * e := by nlinarith
    rw [add_comm, exp_add, rpow_def_of_pos (h3.trans_le h4), mul_comm θ]
    refine mul_le_mul (exp_le_exp.2 ?_) (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le
    · have h5 : 1 / (4 * r) * (r * u ^ 2) = u ^ 2 / 4 := by field_simp
      rw [h5]; nlinarith
    · exact mul_le_mul_of_nonneg_right (log_le_log h3 h4) hθ0.le
  have hlim : Tendsto (fun η : ℝ ↦ K * (rexp 1 * (η + 5 * r * e) ^ θ)) (𝓝[>] 0)
      (𝓝 (K * (rexp 1 * (0 + 5 * r * e) ^ θ))) := by
    have h1 : Continuous fun η : ℝ ↦ K * (rexp 1 * (η + 5 * r * e) ^ θ) := by
      refine continuous_const.mul (continuous_const.mul ?_)
      exact (by fun_prop : Continuous fun η : ℝ ↦ η + 5 * r * e).rpow_const
        fun _ ↦ Or.inr hθ0.le
    exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim ?_).trans (le_of_eq ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
    exact hbd η hη.1 hη.2.le
  · rw [zero_add, mul_rpow (by positivity) he0, nearC, hK]; ring

omit [DecidableEq ι] in
/-- Independent standard Gaussian rows. -/
lemma map_rows : (Measure.pi fun _ : ι ↦ stdGaussian E).map (WithLp.toLp 2) =
    stdGaussian (Rows ι E) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_pi]
  simp only [charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end HalfBound
