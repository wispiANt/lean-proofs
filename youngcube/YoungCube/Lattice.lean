/-
Adapted from BinaryFourier/Lattice.lean in VjekoKovac/lean-binary-fourier
(d7263e8cda4702b10f2eaea0099899b1b5a1a9d0), Apache-2.0.
Changes: real lattice inputs, mixed exponents, fixed dimension, and
sharp lower bounds using product tests.
-/
module
public import YoungCube.Defs
public import BinaryFourier.Lattice
import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory BinaryFourier
open scoped ENNReal
namespace YoungCube

private def liftReal {α : Type} (f : α → ℝ) (x : α) : ℂ := f x

private lemma lift_norm {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : ℝ≥0∞) (f : α → ℝ) :
    eLpNorm f p Measure.count = eLpNorm (liftReal f) p Measure.count :=
  eLpNorm_congr_norm_ae (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun x => by simp [liftReal])

private lemma lift_conv {d} (F G : BinaryFourier.Lattice d → ℝ) :
    liftReal (fun z => ∑' y, F (z-y) * G y) = latticeConvolution (liftReal F) (liftReal G) := by
  funext z
  simp [liftReal, latticeConvolution, Complex.ofReal_tsum]

theorem bound_of_cube {d : ℕ} {p q C : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : ∀ f g : Cube d → ℂ, cubeNorm 2 (convolution f g) ≤ C * (cubeNorm p f * cubeNorm q g)) :
    Bound d p q C := by
  intro F G hF hG
  have hs (H : BinaryFourier.Lattice d → ℝ) (hh : Function.support H ⊆ Set.range embed) :
      Function.support (liftReal H) ⊆ Set.range embed := by
    simpa [Function.support, liftReal] using hh
  rw [lift_norm 2, lift_norm p F, lift_norm q G, lift_conv,
    ← zeroExtension_restrict embed_injective _ (hs F hF),
    ← zeroExtension_restrict embed_injective _ (hs G hG),
    lattice_convolution, zeroExtension_norm ternaryEmbed_injective _ (by norm_num),
    zeroExtension_norm embed_injective _ (zero_lt_one.trans_le hp),
    zeroExtension_norm embed_injective _ (zero_lt_one.trans_le hq)]
  exact h _ _

private def extend {d} (f : Cube d → ℝ) : BinaryFourier.Lattice d → ℝ :=
  Function.extend embed f (fun _ => 0)

private lemma extend_support {d} (f : Cube d → ℝ) :
    Function.support (extend f) ⊆ Set.range embed := by
  intro x hx
  by_contra hn
  exact hx (Function.extend_apply' _ _ _ hn)

private lemma lift_extend {d} (f : Cube d → ℝ) :
    liftReal (extend f) = zeroExtension embed (liftReal f) := by
  funext x
  by_cases hx : x ∈ Set.range (@embed d)
  · obtain ⟨a,rfl⟩ := hx
    simp [liftReal, extend, embed_injective.extend_apply, zeroExtension_apply embed_injective]
  · simp [liftReal, extend, Function.extend_apply' _ _ _ hx, zeroExtension_off _ _ hx]

private theorem real_test {d} {p q C : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Bound d p q C) (f g : Cube d → ℝ) :
    cubeNorm 2 (convolution (liftReal f) (liftReal g)) ≤
      C * (cubeNorm p (liftReal f) * cubeNorm q (liftReal g)) := by
  have H := h _ _ (extend_support f) (extend_support g)
  rw [lift_norm 2, lift_norm p (extend f), lift_norm q (extend g), lift_conv,
    lift_extend, lift_extend, lattice_convolution,
    zeroExtension_norm ternaryEmbed_injective _ (by norm_num),
    zeroExtension_norm embed_injective _ (zero_lt_one.trans_le hp),
    zeroExtension_norm embed_injective _ (zero_lt_one.trans_le hq)] at H
  exact H

private def power {n : ℕ} (d : ℕ) (f : Fin n → ℂ) (x : Fin d → Fin n) : ℂ :=
  ∏ i, f (x i)

private lemma power_conv (d : ℕ) (a b c e : ℝ) :
    convolution (power d (liftReal ![a,b])) (power d (liftReal ![c,e])) =
      power d (liftReal ![a*c,a*e+b*c,b*e]) := by
  classical
  let f := liftReal ![a,b]
  let g := liftReal ![c,e]
  let w (k : Fin 3) (x y : Fin 2) := if x.val + y.val = k.val then f x * g y else 0
  have hw (k : Fin 3) : liftReal ![a*c,a*e+b*c,b*e] k = ∑ x, ∑ y, w k x y := by
    fin_cases k <;> norm_num [w, f, g, liftReal, Fin.sum_univ_two]
  funext z
  change convolution (power d f) (power d g) z = ∏ i, liftReal ![a*c,a*e+b*c,b*e] (z i)
  simp_rw [hw]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [w, Fintype.prod_ite_zero, Finset.prod_mul_distrib, power]

private lemma power_enorm {n d : ℕ} (f : Fin n → ℂ) (x : Fin d → Fin n) :
    ‖power d f x‖ₑ = ∏ i, ‖f (x i)‖ₑ := by
  unfold power
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, eNorm_mul, ih]

private lemma power_norm {n : ℕ} [NeZero n] (d : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Fin n → ℂ) : cubeNorm p (power d f) = cubeNorm p f ^ d := by
  have hm := (measurable_of_countable (power d f)).aestronglyMeasurable (μ := Measure.count)
  have hf := (measurable_of_countable f).aestronglyMeasurable (μ := Measure.count)
  unfold cubeNorm
  by_cases ht : p = ⊤
  · subst p
    rw [eLpNorm_exponent_top hm, eLpNorm_exponent_top hf, eLpNormEssSup_count, eLpNormEssSup_count]
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖ₑ)
      Finset.univ_nonempty
    apply le_antisymm
    · apply iSup_le
      intro x
      rw [power_enorm]
      calc
        _ ≤ ∏ _ : Fin d, ⨆ i, ‖f i‖ₑ := Finset.prod_le_prod fun i _ =>
          le_iSup (fun j => ‖f j‖ₑ) (x i)
        _ = _ := by simp
    · refine le_trans ?_ (le_iSup (fun x => ‖power d f x‖ₑ) (fun _ => k))
      rw [power_enorm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left' (iSup_le fun i => hk i (Finset.mem_univ _)) _
  have hp0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht hf, lintegral_count, lintegral_count,
    tsum_fintype, tsum_fintype]
  simp_rw [power_enorm, ← ENNReal.prod_rpow_of_nonneg ENNReal.toReal_nonneg]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (j : Fin n) => ‖f j‖ₑ ^ p.toReal),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast_mul,
    mul_comm, ENNReal.rpow_mul_natCast]

private lemma norm_sq {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) (f : Fin n → ℂ) :
    (cubeNorm p f).toReal ^ 2 = (∑ i, ‖f i‖ ^ p.toReal) ^ (2 / p.toReal) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' ht
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count, tsum_fintype,
    ← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun i _ =>
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by finiteness))]
  simp only [← ENNReal.toReal_rpow, toReal_eNorm]
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

private lemma pair_norm {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cubeNorm p (liftReal ![a,b])).toReal ^ 2 = pairSq p a b := by
  unfold pairSq
  split_ifs with ht
  · subst p
    rw [cubeNorm, eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
      eLpNormEssSup_count]
    have h (f : Fin 2 → ℝ≥0∞) : (⨆ i, f i) = max (f 0) (f 1) := by
      apply le_antisymm
      · apply iSup_le
        intro i
        fin_cases i <;> simp
      · exact max_le (le_iSup f _) (le_iSup f _)
    rw [h]
    simp [liftReal, ← ofReal_norm, abs_of_nonneg ha, abs_of_nonneg hb,
      ← ENNReal.ofReal_max, ENNReal.toReal_ofReal (le_max_of_le_left ha)]
  · rw [norm_sq hp ht]
    simp [Fin.sum_univ_two, liftReal, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma out_norm (a b c e : ℝ) :
    (cubeNorm 2 (liftReal ![a*c,a*e+b*c,b*e])).toReal ^ 2 = outSq a b c e := by
  rw [norm_sq (by norm_num) (by norm_num)]
  norm_num [Fin.sum_univ_three, liftReal, outSq, sq_abs]
  ring

private lemma cube_finite {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Fin 2 → ℂ) : cubeNorm p f ≠ ⊤ := by
  refine (lt_of_le_of_lt (cubeNorm_antitone zero_lt_one hp f) ?_).ne
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count, tsum_fintype]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  rw [Fin.sum_univ_two]
  finiteness

private lemma lift_power (d : ℕ) (f : Fin 2 → ℝ) :
    liftReal (fun x : Cube d => ∏ i, f (x i)) = power d (liftReal f) := by
  funext x
  simp [liftReal, power]

theorem bound_test {d : ℕ} {p q C : ℝ≥0∞} (_hd : 0 < d) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Bound d p q C) (hc : C ≠ ⊤) (a b c e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c) (he : 0 ≤ e) :
    outSq a b c e ^ d ≤ C.toReal^2 * (pairSq p a b * pairSq q c e)^d := by
  have H := real_test hp hq h (fun x => ∏ i, ![a,b] (x i)) (fun x => ∏ i, ![c,e] (x i))
  rw [lift_power, lift_power, power_conv, power_norm d (by norm_num : (1 : ℝ≥0∞) ≤ 2),
    power_norm d hp, power_norm d hq] at H
  have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (cube_finite hp _)) (ENNReal.pow_ne_top (cube_finite hq _)))) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at H'
  rw [← out_norm, ← pair_norm hp ha hb, ← pair_norm hq hc' he]
  convert pow_le_pow_left₀ (by positivity) H' 2 using 1 <;> ring

theorem scalar_of_bound {d : ℕ} {p q : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Bound d p q 1) : Scalar p q 1 := by
  intro a b c e ha hb hc he
  have H := bound_test hd hp hq h ENNReal.one_ne_top a b c e ha hb hc he
  simp only [ENNReal.toReal_one, one_pow, one_mul] at H ⊢
  exact (pow_le_pow_iff_left₀ (by unfold outSq; positivity)
    (by rw [← pair_norm hp ha hb, ← pair_norm hq hc he]; positivity) hd.ne').mp H

end YoungCube
