module

public import FixedProof.GaussianFillLaw
public import FixedProof.SystemsDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The mean of the Gaussian weight given the score of one row: `exp(-a r/(r-1) y²)` times a constant that does not depend on the row. -/
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Nonlinear
variable {r : ℕ}

/-- row `i` has the score `y`, the others share `-y`, with the normal contrast of the variables `g` scaled by `√(Q/r)` -/
noncomputable def fill (i : Fin r) (Q y : ℝ) (g : Fin r → ℝ) : Fin r → ℝ := fun l =>
  if l = i then y else -y / ((r : ℝ) - 1) + √(Q / r) * (g l - (∑ j ∈ univ.erase i, g j) / ((r : ℝ) - 1))

/-- the mean of `H` given that row `i` has the score `y` -/
noncomputable def barP (i : Fin r) (Q : ℝ) (H : (Fin r → ℝ) → ℝ) (y : ℝ) : ℝ := ∫ g, H (fill i Q y g) ∂Measure.pi fun _ : Fin r => gaussianReal 0 1

/-- Radial Gaussian weight, before normalization. -/
noncomputable def gw (a : ℝ) (x : Fin r → ℝ) : ℝ :=
  Real.exp (-a * ∑ l, x l ^ 2)


/-- the mean of the other normal variables -/
noncomputable def gbar (i : Fin r) (g : Fin r → ℝ) : ℝ := (∑ j ∈ univ.erase i, g j) / ((r : ℝ) - 1)

/-- the squared contrast of the other normal variables -/
noncomputable def SS (i : Fin r) (g : Fin r → ℝ) : ℝ := ∑ l ∈ univ.erase i, (g l - gbar i g) ^ 2

theorem card_erase' (i : Fin r) : (((univ : Finset (Fin r)).erase i).card : ℝ) = (r : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by have := i.2; omega), Nat.cast_one]

theorem sum_fill_sq (hr : 2 ≤ r) {Q : ℝ} (hQ : 0 ≤ Q) (i : Fin r) (y : ℝ) (g : Fin r → ℝ) :
    ∑ l, fill i Q y g l ^ 2 = y ^ 2 * (r / ((r : ℝ) - 1)) + Q / r * SS i g := by
  have b0 : (0 : ℝ) < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                        linarith
  have r0 : (0 : ℝ) < r := by linarith
  have s2 : √(Q / r) ^ 2 = Q / r := Real.sq_sqrt (by positivity)
  rw [← add_sum_erase _ _ (mem_univ i)]
  have e : ∀ l ∈ (univ : Finset (Fin r)).erase i, fill i Q y g l ^ 2 = (y / ((r : ℝ) - 1)) ^ 2 - 2 * (y / ((r : ℝ) - 1)) * √(Q / r) * (g l - gbar i g) + Q / r * (g l - gbar i g) ^ 2 := fun l hl => by
    unfold fill; rw [ite_eq_right (ne_of_mem_erase hl)]; unfold gbar
    rw [add_sq, mul_pow, s2]; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, ← mul_sum, nsmul_eq_mul, card_erase']
  have z : ∑ l ∈ (univ : Finset (Fin r)).erase i, (g l - gbar i g) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase']; unfold gbar; field_simp; ring
  unfold fill; rw [ite_eq_left rfl, z, SS]; field_simp; ring

/-- the constant -/
noncomputable def kap (i : Fin r) (a Q : ℝ) : ℝ := ∫ g, Real.exp (-a * (Q / r * SS i g)) ∂Measure.pi fun _ : Fin r => gaussianReal 0 1

theorem barP_gw (hr : 2 ≤ r) {Q : ℝ} (hQ : 0 ≤ Q) (a : ℝ) (i : Fin r) (y : ℝ) :
    barP i Q (gw a) y = Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2) * kap i a Q := by
  unfold barP kap gw
  rw [← integral_const_mul]
  congr 1; funext g
  rw [sum_fill_sq hr hQ, ← Real.exp_add]; congr 1; ring

theorem SS_swap (i j : Fin r) (g : Fin r → ℝ) : SS i (fun l => g (Equiv.swap i j l)) = SS j g := by
  have hb : ∀ f : Fin r → ℝ, ∑ l ∈ (univ : Finset (Fin r)).erase i, f (Equiv.swap i j l) = ∑ l ∈ (univ : Finset (Fin r)).erase j, f l := fun f => by
    refine sum_nbij' (fun l => Equiv.swap i j l) (fun l => Equiv.swap i j l) (fun l hl => ?_) (fun l hl => ?_) (fun l _ => by simp) (fun l _ => by simp) (fun _ _ => rfl)
    · rw [mem_erase] at hl ⊢; refine ⟨fun h => hl.1 ?_, mem_univ _⟩
      have := congrArg (Equiv.swap i j) h; simpa using this
    · rw [mem_erase] at hl ⊢; refine ⟨fun h => hl.1 ?_, mem_univ _⟩
      have := congrArg (Equiv.swap i j) h; simpa using this
  have m : gbar i (fun l => g (Equiv.swap i j l)) = gbar j g := by unfold gbar; rw [hb g]
  unfold SS; rw [m]; exact hb fun l => (g l - gbar j g) ^ 2

theorem kap_swap (i j : Fin r) (a Q : ℝ) : kap i a Q = kap j a Q := by
  have hp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) (Equiv.swap i j)) (Measure.pi fun _ : Fin r => gaussianReal 0 1) (Measure.pi fun _ : Fin r => gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin r => gaussianReal 0 1) (Equiv.swap i j)
  have h := hp.integral_comp' (fun g : Fin r → ℝ => Real.exp (-a * (Q / r * SS j g)))
  unfold kap
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) h
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) (Equiv.swap i j) g) = fun l => g (Equiv.swap i j l) := by
    funext l; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  dsimp only
  rw [e, Equiv.swap_comm, SS_swap]

theorem kap_le (i : Fin r) {a Q : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) : kap i a Q ≤ 1 := by
  unfold kap
  have : ∫ _g, (1 : ℝ) ∂(Measure.pi fun _ : Fin r => gaussianReal 0 1) = 1 := by simp
  rw [← this]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => (Real.exp_pos _).le) (integrable_const 1) (Filter.Eventually.of_forall fun g => ?_)
  refine Real.exp_le_one_iff.mpr ?_
  have : 0 ≤ SS i g := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ Q / r * SS i g := by positivity
  nlinarith

theorem SS_le (hr : 2 ≤ r) (i : Fin r) (g : Fin r → ℝ) : SS i g ≤ ∑ l, g l ^ 2 := by
  let I := (univ : Finset (Fin r)).erase i
  have card0 : (I.card : ℝ) ≠ 0 := by
    rw [show (I.card : ℝ) = (r : ℝ) - 1 from card_erase' i]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have eq : gbar i g = (∑ l ∈ I, g l) / I.card := by
    unfold gbar
    rw [show (I.card : ℝ) = (r : ℝ) - 1 from card_erase' i]
  have h : SS i g ≤ ∑ l ∈ I, g l ^ 2 := by
    unfold SS
    rw [eq]
    change (∑ l ∈ I, (g l - (∑ j ∈ I, g j) / I.card) ^ 2) ≤ _
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
      ← mul_sum]
    have h (s : ℝ) : 0 ≤ s ^ 2 / (I.card : ℝ) := by positivity
    have e : 2 * (∑ j ∈ I, g j) * ((∑ j ∈ I, g j) / I.card) -
        (I.card : ℝ) * ((∑ j ∈ I, g j) / I.card) ^ 2 =
        (∑ j ∈ I, g j) ^ 2 / I.card := by field_simp; ring
    linarith only [e, h (∑ j ∈ I, g j)]
  exact h.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _)

theorem int_sq (l : Fin r) : ∫ g, g l ^ 2 ∂Measure.pi (fun _ : Fin r => gaussianReal 0 1) = 1 := by
  have hp := measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) l
  have := integral_map (μ := Measure.pi fun _ : Fin r => gaussianReal 0 1) (φ := Function.eval l) (f := fun x : ℝ => x ^ 2) hp.measurable.aemeasurable (by fun_prop)
  rw [hp.map_eq] at this
  simp only [Function.eval] at this
  rw [← this]
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at v
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at v
  simpa using v

theorem int_sq' (l : Fin r) : Integrable (fun g : Fin r → ℝ => g l ^ 2) (Measure.pi fun _ : Fin r => gaussianReal 0 1) := by
  have hp := measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) l
  have : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num)
    simpa using this
  exact hp.integrable_comp_of_integrable this

/-- the constant is at least `1 - a Q` -/
theorem kap_ge (hr : 2 ≤ r) (i : Fin r) {a Q : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) : 1 - a * Q ≤ kap i a Q := by
  have r0 : (0 : ℝ) < r := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                              linarith
  set μ := Measure.pi fun _ : Fin r => gaussianReal 0 1
  have iS : Integrable (fun g : Fin r → ℝ => ∑ l, g l ^ 2) μ := integrable_finsetSum _ fun l _ => int_sq' l
  have mS : Measurable (fun g : Fin r → ℝ => SS i g) := by unfold SS gbar; fun_prop
  have iSS : Integrable (fun g => SS i g) μ := iS.mono' mS.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]; exact SS_le hr i g)
  have k1 : ∫ g, (1 - a * (Q / r * SS i g)) ∂μ ≤ kap i a Q := by
    unfold kap
    refine integral_mono (by fun_prop) ?_ fun g => ?_
    · refine (integrable_const 1).mono' (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ SS i g := sum_nonneg fun _ _ => sq_nonneg _
      have : 0 ≤ Q / r * SS i g := by positivity
      nlinarith
    · have := Real.add_one_le_exp (-a * (Q / r * SS i g)); dsimp only; linarith
  have k2 : ∫ g, SS i g ∂μ ≤ r := by
    calc ∫ g, SS i g ∂μ ≤ ∫ g, ∑ l, g l ^ 2 ∂μ := integral_mono iSS iS fun g => SS_le hr i g
      _ = r := by rw [integral_finsetSum _ fun l _ => int_sq' l]; simp [int_sq]
  rw [integral_sub (integrable_const 1) ((iSS.const_mul (Q / r)).const_mul a), integral_const_mul, integral_const_mul] at k1
  have one : ∫ _g, (1 : ℝ) ∂μ = 1 := by simp [μ]
  rw [one] at k1
  have : a * (Q / r * ∫ g, SS i g ∂μ) ≤ a * Q := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc Q / r * ∫ g, SS i g ∂μ ≤ Q / r * r := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = Q := by field_simp
  linarith

noncomputable def scalarWeight (r : ℕ) (a y : ℝ) : ℝ :=
  Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2)

noncomputable def normalizedWeight (j : Fin r) (a Q : ℝ) (x : Fin r → ℝ) : ℝ :=
  gw a x / kap j a Q

theorem kap_half (hr : 2 ≤ r) (j : Fin r) {a Q : ℝ} (ha : 0 ≤ a)
    (hQ : 0 ≤ Q) (hsmall : a * Q ≤ 1 / 2) : 1 / 2 ≤ kap j a Q := by
  linarith only [kap_ge hr j ha hQ, hsmall]

theorem normalized_mean (hr : 2 ≤ r) (i j : Fin r) {a Q : ℝ}
    (hQ : 0 ≤ Q) (hkap : 0 < kap j a Q) (y : ℝ) :
    barP i Q (normalizedWeight j a Q) y = scalarWeight r a y := by
  unfold barP normalizedWeight
  simp_rw [div_eq_mul_inv, mul_comm _ (kap j a Q)⁻¹]
  rw [integral_const_mul]
  change (kap j a Q)⁻¹ * barP i Q (gw a) y = _
  rw [barP_gw hr hQ, kap_swap i j, scalarWeight]
  field_simp

theorem normalized_fill_cap (hr : 2 ≤ r) (i j : Fin r) {a Q : ℝ}
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hsmall : a * Q ≤ 1 / 2) (y : ℝ) (g : Fin r → ℝ) :
    0 ≤ normalizedWeight j a Q (fill i Q y g) ∧
      normalizedWeight j a Q (fill i Q y g) ≤ 2 * scalarWeight r a y := by
  have hk := kap_half hr j ha hQ hsmall
  have hk0 : 0 < kap j a Q := by linarith
  have ss0 : 0 ≤ SS i g := sum_nonneg fun _ _ => sq_nonneg _
  unfold normalizedWeight gw scalarWeight
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ hk0).mpr
  rw [sum_fill_sq hr hQ]
  have h := Real.exp_le_exp.mpr
    (show -a * (y ^ 2 * (r / ((r : ℝ) - 1)) + Q / r * SS i g) ≤
        -a * (r / ((r : ℝ) - 1)) * y ^ 2 by
      have H : 0 ≤ Q / r * SS i g := by positivity
      linarith only [mul_nonneg ha H])
  refine h.trans ?_
  have q : 1 ≤ 2 * kap j a Q := by linarith
  calc
    _ ≤ Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2) * (2 * kap j a Q) :=
      le_mul_of_one_le_right (Real.exp_pos _).le q
    _ = _ := by ring

theorem filled_coordinate_law {i l : Fin r} (hl : l ≠ i)
    (Q y : ℝ) :
    HasLaw (fun g => fill i Q y g l)
      (gaussianReal (-y / ((r : ℝ) - 1))
        (Real.toNNReal ((Real.sqrt (Q / r)) ^ 2 * (1 - 1 / ((r : ℝ) - 1)))))
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) := by
  have hm : l ∈ (univ : Finset (Fin r)).erase i := mem_erase.mpr ⟨hl, mem_univ _⟩
  simpa only [fill, if_neg hl, card_erase'] using
    Curved.gaussian_filled_coordinate _ hm (-y / ((r : ℝ) - 1)) (Real.sqrt (Q / r))

theorem fill_variance (hr : 2 ≤ r) {Q : ℝ} (hQ : 0 ≤ Q) :
    (Real.toNNReal ((Real.sqrt (Q / r)) ^ 2 * (1 - 1 / ((r : ℝ) - 1))) : ℝ) ≤ Q := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b1 : (1 : ℝ) ≤ r - 1 := by linarith
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have r0 : (0 : ℝ) < r := by linarith
  have z0 : 0 ≤ 1 - 1 / ((r : ℝ) - 1) := sub_nonneg.mpr
    ((div_le_one b0).mpr b1)
  rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ Q / r := mul_le_of_le_one_right (by positivity) (by
      have : 0 ≤ 1 / ((r : ℝ) - 1) := by positivity
      linarith)
    _ ≤ Q := (div_le_iff₀ r0).mpr (by nlinarith only [mul_nonneg hQ (show 0 ≤ (r : ℝ) - 1 by linarith)])

end Nonlinear
