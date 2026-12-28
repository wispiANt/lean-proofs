module

public import FixedProof.Compose.LayerB
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! The mean of a function of the scores given one of them, as in the paper: a normal contrast with the prescribed total. It is the iterated mean `bar`. -/
open Finset MeasureTheory ProbabilityTheory Complex
open scoped BigOperators

namespace Last.Comp
open LastTools
variable {r : ℕ}

/-- row `i` has the score `y`, the others share `-y`, with the normal contrast of the variables `g` scaled by `√(Q/r)` -/
noncomputable def fill (i : Fin r) (Q y : ℝ) (g : Fin r → ℝ) : Fin r → ℝ := fun l =>
  if l = i then y else -y / ((r : ℝ) - 1) + √(Q / r) * (g l - (∑ j ∈ univ.erase i, g j) / ((r : ℝ) - 1))

/-- the mean of `H` given that row `i` has the score `y` -/
noncomputable def barP (i : Fin r) (Q : ℝ) (H : (Fin r → ℝ) → ℝ) (y : ℝ) : ℝ := ∫ g, H (fill i Q y g) ∂Measure.pi fun _ : Fin r => gaussianReal 0 1

section conv
variable {ι : Type*} [Fintype ι]

/-- the law of the iterated mean -/
noncomputable def nu (w : ℕ → ι → ℝ) (r : ℕ) (Q : ℝ) : ℕ → Measure (ι → ℝ)
  | 0 => Measure.dirac 0
  | m + 1 => (gau.map fun z => (√(((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q) * z) • dirr w r (r - (m + 2))) ∗ nu w r Q m

instance nu_prob (w : ℕ → ι → ℝ) (r : ℕ) (Q : ℝ) : ∀ m, IsProbabilityMeasure (nu w r Q m)
  | 0 => by unfold nu; infer_instance
  | m + 1 => by
    have := nu_prob w r Q m
    have : IsProbabilityMeasure (gau.map fun z => (√(((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q) * z) • dirr w r (r - (m + 2))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    unfold nu; infer_instance

theorem GG_nu {w : ℕ → ι → ℝ} {Q C : ℝ} {H : (ι → ℝ) → ℝ} {n : ℕ} (h : Bw (n + 1) H C) : ∀ m v, GG w r Q H m v = ∫ x, H (v + x) ∂nu w r Q m
  | 0, v => by simp [GG, nu]
  | m + 1, v => by
    have hc : Continuous H := h.2.1.continuous
    have : IsProbabilityMeasure (gau.map fun z => (√(((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q) * z) • dirr w r (r - (m + 2))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hi : ∀ (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ], Integrable (fun x => H (v + x)) μ := fun μ _ =>
      (integrable_const C).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.le _)
    have := nu_prob w r Q (m + 1)
    rw [nu] at this ⊢
    rw [integral_conv (hi _), integral_map (by fun_prop) ?_]
    · change ∫ z, GG w r Q H m _ ∂gau = _
      congr 1; funext z
      rw [GG_nu h m]; simp only [add_assoc]
    · refine (StronglyMeasurable.integral_prod_right (f := fun x y => H (v + (x + y))) ?_).aestronglyMeasurable
      exact (by fun_prop : Continuous fun p : (ι → ℝ) × (ι → ℝ) => H (v + (p.1 + p.2))).stronglyMeasurable

theorem cf_line (s : ℝ) (u : ι → ℝ) (L : StrongDual ℝ (ι → ℝ)) : charFunDual (gau.map fun z => (s * z) • u) L = cexp (-((s * L u) ^ 2 / 2 : ℝ)) := by
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  have := charFun_gaussianReal (μ := 0) (v := 1) (s * L u)
  rw [charFun_apply_real] at this
  refine Eq.trans ?_ (this.trans ?_)
  · congr 1; funext z; congr 2; rw [map_smul, smul_eq_mul]; push_cast; ring
  · congr 1; push_cast; ring

/-- the sum of squares about the mean, one term at a time -/
theorem helmert (b : ℕ → ℝ) : ∀ m, m + 1 ≤ r → ∑ j ∈ Ico (r - (m + 1)) r, b j ^ 2 - (∑ j ∈ Ico (r - (m + 1)) r, b j) ^ 2 / (m + 1) =
    ∑ k ∈ range m, (((k + 2 : ℕ) - 1 : ℝ) / (k + 2 : ℕ)) * (b (r - (k + 2)) - (1 / ((r : ℝ) - (r - (k + 2) : ℕ) - 1)) * ∑ j ∈ Ico (r - (k + 2) + 1) r, b j) ^ 2
  | 0, h => by rw [show Ico (r - (0 + 1)) r = {r - 1} by ext x; rw [mem_Ico, mem_singleton]; omega]; simp
  | m + 1, h => by
    rw [sum_range_succ, ← helmert b m (by omega), show r - (m + 2) + 1 = r - (m + 1) by omega, sum_eq_sum_Ico_succ_bot (show r - (m + 1 + 1) < r by omega), sum_eq_sum_Ico_succ_bot (show r - (m + 1 + 1) < r by omega),
      show r - (m + 1 + 1) + 1 = r - (m + 1) by omega, Nat.cast_sub (show m + 2 ≤ r by omega)]
    set S := ∑ j ∈ Ico (r - (m + 1)) r, b j
    push_cast
    have : (0 : ℝ) < m + 1 := by positivity
    have : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [show (r : ℝ) - (r - (m + 2)) - 1 = m + 1 by ring]
    field_simp; ring

theorem cf_nu {w : ℕ → ι → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (L : StrongDual ℝ (ι → ℝ)) : ∀ m, charFunDual (nu w r Q m) L =
    cexp (-((Q / r * ∑ k ∈ range m, (((k + 2 : ℕ) - 1 : ℝ) / (k + 2 : ℕ)) * L (dirr w r (r - (k + 2))) ^ 2) / 2 : ℝ))
  | 0 => by rw [nu, charFunDual_dirac]; simp
  | m + 1 => by
    have : IsProbabilityMeasure (gau.map fun z => (√(((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q) * z) • dirr w r (r - (m + 2))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have h0 : 0 ≤ ((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q := by
      have : (0 : ℝ) ≤ ((m + 2 : ℕ) - 1 : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ m := by positivity
        linarith
      positivity
    rw [nu, charFunDual_conv, cf_line, cf_nu hQ L m, ← Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_neg, sum_range_succ, mul_pow, Real.sq_sqrt h0]
    congr 2
    rw [mul_comm ((m + 2 : ℕ) : ℝ) (r : ℝ), ← div_div]
    ring
end conv

theorem sum_wo {E : Type*} [AddCommGroup E] (i : Fin r) (hr : 0 < r) (f : (Fin r → ℝ) → E) : ∑ k ∈ Ico 1 r, f (wo i hr k) = ∑ l ∈ univ.erase i, f (ev l) := by
  have h1 : ∑ k ∈ range r, f (wo i hr k) = ∑ l, f (ev l) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (wo i hr k)) r, ← Equiv.sum_comp (Equiv.swap i ⟨0, hr⟩)]
    refine sum_congr rfl fun l _ => ?_
    unfold wo; rw [dite_eq_left (Fin.is_lt _), Fin.eta, Equiv.swap_apply_self]
  have h2 : wo i hr 0 = ev i := by unfold wo; rw [dite_eq_left hr, Equiv.swap_apply_right]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hr, h2, ← add_sum_erase _ _ (mem_univ i)] at h1
  exact add_left_cancel h1

/-- the contrast as a linear map -/
noncomputable def fl (i : Fin r) (Q : ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fill i Q 0
      map_add' := fun g g' => by
        funext l; simp only [fill, Pi.add_apply, sum_add_distrib]; split
        · simp
        · ring
      map_smul' := fun c g => by
        funext l; simp only [fill, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; split
        · simp
        · ring }

theorem fl_apply (i : Fin r) (Q : ℝ) (g : Fin r → ℝ) : fl i Q g = fill i Q 0 g := rfl

theorem dual_eq (L : StrongDual ℝ (Fin r → ℝ)) (x : Fin r → ℝ) : L x = ∑ l, x l * L (ev l) := by
  conv_lhs => rw [show x = ∑ l, x l • ev l by
    funext j; rw [Finset.sum_apply]; unfold ev; simp [Pi.single_apply]]
  rw [map_sum]; simp only [map_smul, smul_eq_mul]

theorem fill_eq (i : Fin r) (hr : 0 < r) (Q y : ℝ) (g : Fin r → ℝ) : fill i Q y g = y • dirr (wo i hr) r 0 + fl i Q g := by
  have h2 : wo i hr 0 = ev i := by unfold wo; rw [dite_eq_left hr, Equiv.swap_apply_right]
  have h3 := sum_wo i hr fun x => x
  funext l
  rw [fl_apply]; unfold dirr
  rw [zero_add, h3, h2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  have e : ∑ j ∈ univ.erase i, (ev j : Fin r → ℝ) l = if l = i then 0 else 1 := by
    unfold ev; simp only [Pi.single_apply, sum_ite_eq, mem_erase, mem_univ, and_true]
    by_cases h : l = i <;> simp [h]
  rw [e]; unfold fill ev; rw [Pi.single_apply]
  by_cases h : l = i
  · simp [h]
  · simp [h]; ring

theorem cf_fl (i : Fin r) (hr : 2 ≤ r) {Q : ℝ} (hQ : 0 ≤ Q) (L : StrongDual ℝ (Fin r → ℝ)) :
    charFunDual ((Measure.pi fun _ : Fin r => gaussianReal 0 1).map (fl i Q)) L =
      cexp (-((Q / r * (∑ l ∈ univ.erase i, L (ev l) ^ 2 - (∑ l ∈ univ.erase i, L (ev l)) ^ 2 / ((r : ℝ) - 1))) / 2 : ℝ)) := by
  have r1 : (0 : ℝ) < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                        linarith
  have Q0 : 0 ≤ Q / r := by positivity
  set A := ∑ l ∈ univ.erase i, L (ev l) with hA
  rw [charFunDual_map, charFunDual_pi]
  have co : ∀ (j : Fin r) (t : ℝ), L (fl i Q (Pi.single j t)) = t * (if j = i then 0 else √(Q / r) * (L (ev j) - A / ((r : ℝ) - 1))) := fun j t => by
    rw [dual_eq L, fl_apply]
    rw [← add_sum_erase _ _ (mem_univ i)]
    have z : fill i Q 0 (Pi.single j t) i = 0 := by unfold fill; simp
    rw [z, zero_mul, zero_add]
    have e : ∀ l ∈ univ.erase i, fill i Q 0 (Pi.single j t) l * L (ev l) =
        √(Q / r) * ((if l = j then t else 0) * L (ev l) - (if j = i then 0 else t) / ((r : ℝ) - 1) * L (ev l)) := fun l hl => by
      unfold fill
      rw [ite_eq_right (ne_of_mem_erase hl)]
      have : ∑ k ∈ univ.erase i, (Pi.single j t : Fin r → ℝ) k = if j = i then 0 else t := by
        simp only [Pi.single_apply, sum_ite_eq', mem_erase, mem_univ, and_true]
        by_cases h : j = i <;> simp [h]
      rw [this, Pi.single_apply]; ring
    rw [sum_congr rfl e, ← mul_sum, sum_sub_distrib, ← mul_sum, ← hA]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_erase, mem_univ, and_true]
    by_cases h : j = i <;> simp [h]
    ring
  have one : ∀ j : Fin r, charFunDual (gaussianReal 0 1) ((L.comp (fl i Q)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin r => ℝ) j)) =
      cexp (-((if j = i then 0 else Q / r * (L (ev j) - A / ((r : ℝ) - 1)) ^ 2) / 2 : ℝ)) := fun j => by
    set c : ℝ := if j = i then 0 else √(Q / r) * (L (ev j) - A / ((r : ℝ) - 1)) with hc
    have := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at this
    rw [charFunDual_apply]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext t; congr 2
      have : ((L.comp (fl i Q)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin r => ℝ) j)) t = c * t := by
        change L (fl i Q (Pi.single j t)) = _
        rw [co, mul_comm]
      rw [this]; push_cast; ring
    · have : c ^ 2 = if j = i then 0 else Q / r * (L (ev j) - A / ((r : ℝ) - 1)) ^ 2 := by
        rw [hc]; split
        · simp
        · rw [mul_pow, Real.sq_sqrt Q0]
      rw [← this]; congr 1; push_cast; ring
  rw [prod_congr rfl fun j _ => one j, ← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_neg]
  simp only [← Complex.ofReal_neg]
  rw [← Complex.ofReal_sum]; congr 1
  rw [sum_neg_distrib, ← sum_div, ← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl, zero_add,
    sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj), ← mul_sum]
  congr 3
  have cc : ((univ.erase i).card : ℝ) = (r : ℝ) - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, cc]
  rw [← hA]; field_simp; ring

/-- **the two definitions agree** -/
theorem bar_eq (i : Fin r) (hr : 0 < r) (hr2 : 2 ≤ r) {Q C : ℝ} (hQ : 0 ≤ Q) {H : (Fin r → ℝ) → ℝ} {n : ℕ} (h : Bw (n + 1) H C) (y : ℝ) : barP i Q H y = bar hr i Q H y := by
  unfold bar
  rw [GG_nu h]
  have key : (Measure.pi fun _ : Fin r => gaussianReal 0 1).map (fl i Q) = nu (wo i hr) r Q (r - 2) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [cf_fl i hr2 hQ, cf_nu hQ]
    congr 4
    have h1 := helmert (r := r) (fun k => L (wo i hr k)) (r - 2) (by omega)
    rw [show r - (r - 2 + 1) = 1 by omega, sum_wo i hr fun x : Fin r → ℝ => L x ^ 2, sum_wo i hr fun x : Fin r → ℝ => L x] at h1
    have c : ((r - 2 : ℕ) : ℝ) + 1 = r - 1 := by rw [Nat.cast_sub hr2]; push_cast; ring
    rw [c] at h1
    rw [h1]
    refine congrArg (Q / r * ·) (sum_congr rfl fun k _ => ?_)
    unfold dirr
    rw [map_sub L, map_smul L, map_sum L, smul_eq_mul]
  rw [← key, integral_map (by fun_prop) ((by have := h.2.1.continuous; fun_prop : Continuous fun x => H (y • dirr (wo i hr) r 0 + x)).aestronglyMeasurable)]
  unfold barP
  simp only [← fill_eq]

end Last.Comp
