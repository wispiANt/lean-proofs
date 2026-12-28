module

public import FixedProof.Compose.Gauss
public import FixedProof.Compose.Bar
public import FixedProof.Compose.Test57

@[expose] public section

/-! The mean of the Gaussian weight given the score of one row: `exp(-a r/(r-1) y²)` times a constant that does not depend on the row. -/
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Last.Comp
variable {r : ℕ}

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

theorem SS_le (i : Fin r) (g : Fin r → ℝ) : SS i g ≤ ∑ l, g l ^ 2 := by
  have h := (Last.sq_center ((univ : Finset (Fin r)).erase i) g).2
  have e : gbar i g = (∑ y ∈ (univ : Finset (Fin r)).erase i, g y) / (((univ : Finset (Fin r)).erase i).card : ℝ) := by unfold gbar; rw [card_erase']
  unfold SS; rw [e]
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
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]; exact SS_le i g)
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
    calc ∫ g, SS i g ∂μ ≤ ∫ g, ∑ l, g l ^ 2 ∂μ := integral_mono iSS iS fun g => SS_le i g
      _ = r := by rw [integral_finsetSum _ fun l _ => int_sq' l]; simp [int_sq]
  rw [integral_sub (integrable_const 1) ((iSS.const_mul (Q / r)).const_mul a), integral_const_mul, integral_const_mul] at k1
  have one : ∫ _g, (1 : ℝ) ∂μ = 1 := by simp [μ]
  rw [one] at k1
  have : a * (Q / r * ∫ g, SS i g ∂μ) ≤ a * Q := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc Q / r * ∫ g, SS i g ∂μ ≤ Q / r * r := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = Q := by field_simp
  linarith

end Last.Comp
