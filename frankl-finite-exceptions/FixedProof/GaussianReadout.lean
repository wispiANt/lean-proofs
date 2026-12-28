module

public import FixedProof.GaussianNormalize
public import FixedProof.GaussianCross
public import FixedProof.GaussianRowMask
public import FixedProof.Masks
public import FixedProof.Penalty
public import FixedProof.Systems

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Nonlinear
noncomputable section

variable {r : ℕ}

def standardLaw (r : ℕ) : Measure (Fin r → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (r : ℕ) : IsProbabilityMeasure (standardLaw r) := by unfold standardLaw; infer_instance

def matchedWeight (j : Fin r) (a κ Q : ℝ) (x : Fin r → ℝ) : ℝ :=
  normalizedWeight j a Q x - κ * normalizedWeight j (4 * a) Q x

def distinguishedMean (δ α' α : ℝ) (i : Fin r) (Q : ℝ) (W : (Fin r → ℝ) → ℝ) (y : ℝ) : ℝ :=
  barP i Q (rowWeight δ α' α W i) y

def crossMean (C₀ δ α' α : ℝ) (i : Fin r) (Q : ℝ) (W : (Fin r → ℝ) → ℝ) (y z : ℝ) : ℝ :=
  ∑ l ∈ univ.erase i, barP i Q (fun x =>
    rowWeight δ α' α W l x * penalty C₀ (x l) (-((r : ℝ) - 1) * (z - x i)) /
      ((r : ℝ) - 1)) y

theorem fill_self (i : Fin r) (Q y : ℝ) (g : Fin r → ℝ) : fill i Q y g i = y := by
  simp [fill]

theorem continuous_fill (i : Fin r) (Q y : ℝ) : Continuous (fill i Q y) := by
  apply continuous_pi fun j => ?_
  by_cases hj : j = i
  · simpa only [fill, if_pos hj] using (continuous_const : Continuous (fun _ : Fin r → ℝ => y))
  · simp only [fill, hj, if_false]
    fun_prop

theorem fill_zero_off {i l : Fin r} (hl : l ≠ i) (y : ℝ) (g : Fin r → ℝ) :
    fill i 0 y g l = -y / ((r : ℝ) - 1) := by
  simp [fill, hl]

theorem matchedWeight_nonneg (hr : 2 ≤ r) (j : Fin r) {a κ Q : ℝ}
    (ha : 0 ≤ a) (hκ : κ ≤ 1 / 4) (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2)
    (x : Fin r → ℝ) : 0 ≤ matchedWeight j a κ Q x := by
  have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg ha hQ]
  have hka := kap_half hr j ha hQ hq'
  have hka0 : 0 < kap j a Q := by linarith
  have h := Curved.gaussian_weight_cap (a := a) (E := ∑ l, x l ^ 2)
    ha (sum_nonneg fun _ _ => sq_nonneg _) hka0 (kap_le j ha hQ)
    (kap_half hr j (by positivity) hQ hq) hκ
  apply sub_nonneg.mpr
  simpa only [normalizedWeight, gw, neg_mul, mul_assoc] using
    h.trans (div_le_self (by positivity) (by norm_num))

theorem matchedWeight_continuous (j : Fin r) (a κ Q : ℝ) :
    Continuous (matchedWeight j a κ Q) := by
  unfold matchedWeight normalizedWeight gw
  fun_prop

theorem matchedWeight_cap (hr : 2 ≤ r) (i j : Fin r) {a κ Q : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2)
    (y : ℝ) (g : Fin r → ℝ) :
    matchedWeight j a κ Q (fill i Q y g) ≤ 2 * scalarWeight r a y := by
  have hs : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg ha hQ]
  exact (sub_le_self _ (mul_nonneg hκ
    (normalized_fill_cap hr i j (by positivity) hQ hq y g).1)).trans
    (normalized_fill_cap hr i j ha hQ hs y g).2

theorem normalized_integrable (hr : 2 ≤ r) (i j : Fin r) {a Q : ℝ}
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hq : a * Q ≤ 1 / 2) (y : ℝ) :
    Integrable (fun g => normalizedWeight j a Q (fill i Q y g)) (standardLaw r) := by
  have hm : Continuous (fun x => normalizedWeight j a Q x) := by
    unfold normalizedWeight gw
    fun_prop
  refine (integrable_const (2 * scalarWeight r a y)).mono'
    (hm.comp (continuous_fill i Q y)).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have h := normalized_fill_cap hr i j ha hQ hq y g
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem matchedWeight_mean (hr : 2 ≤ r) (i j : Fin r) {a κ Q : ℝ}
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2) (y : ℝ) :
    barP i Q (matchedWeight j a κ Q) y = scalarWeight r a y - κ * scalarWeight r (4 * a) y := by
  have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg ha hQ]
  have hka := kap_half hr j ha hQ hq'
  have hk4 := kap_half hr j (by positivity : 0 ≤ 4 * a) hQ hq
  change (∫ g, normalizedWeight j a Q (fill i Q y g) -
    κ * normalizedWeight j (4 * a) Q (fill i Q y g) ∂standardLaw r) = _
  rw [integral_sub (normalized_integrable hr i j ha hQ hq' y)
    ((normalized_integrable hr i j (by positivity) hQ hq y).const_mul κ), integral_const_mul]
  change barP i Q (normalizedWeight j a Q) y - κ * barP i Q (normalizedWeight j (4 * a) Q) y = _
  rw [normalized_mean hr i j hQ (by linarith only [hka]),
    normalized_mean hr i j hQ (by linarith only [hk4])]

theorem crossMean_zero (hr : 2 ≤ r) {δ α' α C₀ : ℝ} (hδ : 0 < δ)
    (hα' : 0 ≤ α') (hgap : α' < α) (hα : α < 1)
    (i : Fin r) (W : (Fin r → ℝ) → ℝ) (y z : ℝ) :
    crossMean C₀ δ α' α i 0 W y z = 0 := by
  unfold crossMean
  apply sum_eq_zero
  intro l hl
  have hli : l ≠ i := ne_of_mem_erase hl
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b1 : (1 : ℝ) ≤ r - 1 := by linarith
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have mask0 (g : Fin r → ℝ) : mask δ α' α l (fill i 0 y g) = 0 := by
    by_contra hm
    obtain ⟨hpos, hsep⟩ := mask_support hδ hα' hgap hm
    have sep := hsep i hli.symm
    rw [fill_self, fill_zero_off hli, abs_div, abs_neg, abs_of_pos b0] at sep
    have upper : α * (|y| / ((r : ℝ) - 1)) ≤ |y| :=
      (mul_le_of_le_one_left (by positivity) hα.le).trans
        ((div_le_iff₀ b0).mpr (by nlinarith only [mul_nonneg (abs_nonneg y) (show 0 ≤ (r : ℝ) - 1 - 1 by linarith)]))
    exact (not_lt_of_ge upper) sep
  simp [barP, rowWeight, mask0]

theorem distinguished_lower (hr : 2 ≤ r) {C₀ δ α' α : ℝ}
    (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) (hmean : 1 / ((r : ℝ) - 1) < α')
    (hgap : α' < α) :
    ∃ qmax > 0, ∀ {a κ Q : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
      (hQ : 0 ≤ Q) (hq : Q ≤ qmax) (hsmall : 4 * a * Q ≤ 1 / 2)
      (i j : Fin r) (y : ℝ) (hy : 2 * δ ≤ |y|)
      (hcorrection : κ * scalarWeight r (4 * a) y ≤
        scalarWeight r a y * (Real.exp (-(slope C₀ y) / 2) / 4)),
      scalarWeight r a y * (1 - Real.exp (-(slope C₀ y) / 2) / 2) ≤
        distinguishedMean δ α' α i Q (matchedWeight j a κ Q) y := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have hα' : 0 ≤ α' := (by positivity : 0 ≤ 1 / ((r : ℝ) - 1)).trans hmean.le
  obtain ⟨qmax, hqmax, H⟩ := Curved.gaussian_row_mask (J := Fin (r - 1))
    (α := α') (α' := 1 / ((r : ℝ) - 1)) hmean hδ hC₀ (by norm_num : (0 : ℝ) < 2)
  refine ⟨qmax, hqmax, ?_⟩
  intro a κ Q ha hκ hκ' hQ hq hsmall i j y hy hcorrection
  let W := matchedWeight j a κ Q
  let μ := standardLaw r
  have nonnegW := matchedWeight_nonneg hr j ha hκ' hQ hsmall
  have whole := matchedWeight_mean (κ := κ) hr i j ha hQ hsmall y
  have Wint : Integrable (fun g => W (fill i Q y g)) μ := by
    have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg ha hQ]
    exact (normalized_integrable hr i j ha hQ hq' y).sub
      ((normalized_integrable hr i j (by positivity) hQ hsmall y).const_mul κ)
  have result : scalarWeight r a y - κ * scalarWeight r (4 * a) y -
      scalarWeight r a y * (Real.exp (-(slope C₀ y) / 2) / 4) ≤
        distinguishedMean δ α' α i Q W y := by
    rcases hQ.eq_or_lt with hzero | hpositive
    · subst Q
      have full (g : Fin r → ℝ) : mask δ α' α i (fill i 0 y g) = 1 := by
        apply mask_one hδ hα' hgap (by rw [fill_self]; exact hy)
        intro l hl
        rw [fill_self, fill_zero_off hl, abs_div, abs_neg, abs_of_pos b0, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hmean.le) (abs_nonneg _)
      have hEq : distinguishedMean δ α' α i 0 W y = barP i 0 W y := by
        simp [distinguishedMean, barP, rowWeight, full]
      rw [hEq, whole]
      apply sub_le_self
      unfold scalarWeight
      positivity
    · let e : Fin (r - 1) ≃ ↑((univ : Finset (Fin r)).erase i) :=
        (Finset.equivFinOfCardEq (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin])).symm
      let X := fun l : Fin (r - 1) => fun g => fill i Q y g (e l).1
      let v := Real.toNNReal ((Real.sqrt (Q / r)) ^ 2 * (1 - 1 / ((r : ℝ) - 1)))
      have hX (l : Fin (r - 1)) : Measurable (X l) :=
        ((continuous_apply _).comp (continuous_fill i Q y)).measurable
      have law (l : Fin (r - 1)) : HasLaw (X l) (gaussianReal (-y / ((r : ℝ) - 1)) v) μ :=
        filled_coordinate_law (ne_of_mem_erase (e l).2) Q y
      have hv : (v : ℝ) ≤ Q := fill_variance hr hQ
      have hμ : |-y / ((r : ℝ) - 1)| ≤ (1 / ((r : ℝ) - 1)) * |y| := by
        rw [abs_div, abs_neg, abs_of_pos b0, div_eq_mul_inv, one_div, mul_comm]
      let maskG := fun g => mask δ α' α i (fill i Q y g)
      have mm : Measurable maskG := ((continuous_mask hδ i).comp (continuous_fill i Q y)).measurable
      apply H μ hpositive hq (by linarith : δ ≤ |y|) (Real.exp_pos _).le
        X (fun _ => -y / ((r : ℝ) - 1)) (fun _ => v) law hX (fun _ => hv)
        (fun _ => hμ) _ maskG mm Wint
        (fun g => ⟨nonnegW _, matchedWeight_cap hr i j ha hκ hQ hsmall y g⟩)
        (fun g => ⟨mask_nonneg δ α' α i _, mask_le_one δ α' α i _⟩) ?_ whole.ge
      · intro g good
        apply mask_one hδ hα' hgap (by rw [fill_self]; exact hy)
        intro l hl
        have eq := good (e.symm ⟨l, mem_erase.mpr ⟨hl, mem_univ l⟩⟩)
        simpa only [X, Equiv.apply_symm_apply, Subtype.coe_mk, fill_self] using eq.le
  linarith only [result, hcorrection]

end
end Nonlinear
