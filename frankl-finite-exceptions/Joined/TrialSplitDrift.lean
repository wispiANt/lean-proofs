module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Joined.TrialRankTails

@[expose] public section

open Finset
open scoped BigOperators NNReal

namespace Window.Pairs

theorem trial_nested_expect_cauchy {Γ Ω : Type*}
    (aggregates : Finset Γ) (orders : Γ → Finset Ω) (f g : Γ → Ω → ℝ) :
    (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, f a x * g a x) ^ 2 ≤
      (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, f a x ^ 2) *
        (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, g a x ^ 2) := by
  let u (a : Γ) := Real.sqrt (𝔼 x ∈ orders a, f a x ^ 2)
  let v (a : Γ) := Real.sqrt (𝔼 x ∈ orders a, g a x ^ 2)
  let w (a : Γ) := 𝔼 x ∈ orders a, f a x * g a x
  have hu (a : Γ) : u a ^ 2 = 𝔼 x ∈ orders a, f a x ^ 2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hv (a : Γ) : v a ^ 2 = 𝔼 x ∈ orders a, g a x ^ 2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hw (a : Γ) : |w a| ≤ u a * v a := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs, mul_pow, hu, hv]
    exact expect_mul_sq_le_sq_mul_sq (orders a) (f a) (g a)
  have hs :
      |𝔼 a ∈ aggregates, w a| ≤ 𝔼 a ∈ aggregates, u a * v a :=
    (abs_expect_le aggregates w).trans (expect_le_expect fun a _ => hw a)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hh
  refine hh.trans ?_
  simpa only [hu, hv] using expect_mul_sq_le_sq_mul_sq aggregates u v

/-- Fourth-moment and rank-deviation control for the masked conditional
split drift in §32.6(2) and §32.6(3). The indicator may depend on the
same split as the drift. q bounds the fourth root of its probability. -/
theorem trial_masked_drift_L2 {Γ Ω : Type*}
    (aggregates : Finset Γ) (orders : Γ → Finset Ω)
    (drift : Γ → Ω → ℝ) (deviates : Γ → Ω → Bool) (E q : ℝ)
    (horders : ∀ a ∈ aggregates, (orders a).Nonempty)
    (hdrift : (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, drift a x ^ 4) ≤ E ^ 4)
    (htail : (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, if deviates a x then (1 : ℝ) else 0) ≤ q ^ 4) :
    (𝔼 a ∈ aggregates, (𝔼 x ∈ orders a, if deviates a x then drift a x else 0) ^ 2) ≤ E ^ 2 * q ^ 2 := by
  let m (a : Γ) (x : Ω) : ℝ := if deviates a x then 1 else 0
  let f (a : Γ) (x : Ω) := if deviates a x then drift a x else 0
  have hJ (a : Γ) (ha : a ∈ aggregates) :
      (𝔼 x ∈ orders a, f a x) ^ 2 ≤ 𝔼 x ∈ orders a, drift a x ^ 2 * m a x := by
    have h := expect_mul_sq_le_sq_mul_sq (orders a) (f a) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, expect_const (horders a ha)] at h
    refine h.trans (expect_le_expect fun x _ => ?_)
    cases h : deviates a x <;> simp [f, m, h]
  refine (expect_le_expect hJ).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, (drift a x ^ 2) ^ 2) *
        (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, m a x ^ 2) :=
      trial_nested_expect_cauchy aggregates orders (fun a x => drift a x ^ 2) m
    _ ≤ E ^ 4 * q ^ 4 := by
      apply mul_le_mul _ _ (expect_nonneg fun a _ => expect_nonneg fun x _ => sq_nonneg _) (by positivity)
      · simpa only [← pow_mul] using hdrift
      · refine le_trans (expect_le_expect fun a _ => expect_le_expect fun x _ => ?_) htail
        cases h : deviates a x <;> simp [m, h]
    _ = _ := by ring

private theorem contrast_taylor_error (F F' : ℝ → ℝ)
    (hderiv : ∀ x, HasDerivAt F (F' x) x) (B : ℝ≥0) (hB : LipschitzWith B F')
    (t h : ℝ) :
    |F (t + h) - F t - F' t * h| ≤ (B : ℝ) * h ^ 2 := by
  let rem (u : ℝ) := F (t + u * h) - F t - u * (h * F' t)
  let D (u : ℝ) := h * (F' (t + u * h) - F' t)
  have hd (u : ℝ) : HasDerivAt rem (D u) u := by
    have hh : HasDerivAt (fun v : ℝ => t + v * h) h u := by
      simpa only [one_mul, id_eq] using (((hasDerivAt_id u).mul_const h).const_add t)
    have hd := ((hderiv (t + u * h)).comp u hh).sub_const (F t)
    have hm := hd.sub ((hasDerivAt_id u).mul_const (h * F' t))
    convert hm using 1
    · funext v
      rfl
    · dsimp only [D]
      ring
  have hD : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖D u‖ ≤ (B : ℝ) * h ^ 2 := by
    intro u hu
    have hu' : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
    have hl := hB.dist_le_mul (t + u * h) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at hl
    simp only [Real.norm_eq_abs, D, abs_mul]
    calc
      _ ≤ |h| * ((B : ℝ) * (|u| * |h|)) :=
        mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ ≤ |h| * ((B : ℝ) * (1 * |h|)) := by gcongr
      _ = (B : ℝ) * |h| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hD u ⟨hu.1, hu.2.le⟩)
  rw [Real.norm_eq_abs] at he
  simpa only [rem, one_mul, zero_mul, add_zero, sub_self, sub_zero, mul_comm h (F' t)] using he

/-- The split weight at fixed aggregate total varies only through
the contrast. Averaging Taylor's estimate costs the mean contrast
increment and a term quadratic in the uniform step bound. -/
theorem trial_conditional_step_drift {Ω : Type*} (steps : Finset Ω)
    (F F' : ℝ → ℝ) (step : Ω → ℝ) (t H P bias : ℝ)
    (B : ℝ≥0)
    (hderiv : ∀ x, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul) F (F' x) x)
    (hB : LipschitzWith B F')
    (hn : steps.Nonempty) (hstep : ∀ x ∈ steps, |step x| ≤ H / P)
    (hbias : |𝔼 x ∈ steps, step x| ≤ bias) :
    |𝔼 x ∈ steps, (F (t + step x) - F t)| ≤ |F' t| * bias + (B : ℝ) * (H / P) ^ 2 := by
  let rem (x : Ω) := F (t + step x) - F t - F' t * step x
  have he :
      (𝔼 x ∈ steps, (F (t + step x) - F t)) =
        F' t * (𝔼 x ∈ steps, step x) + (𝔼 x ∈ steps, rem x) := by
    calc
      _ = 𝔼 x ∈ steps, (F' t * step x + rem x) := by
        apply expect_congr rfl
        intro x _
        dsimp only [rem]
        ring
      _ = _ := by
        rw [expect_add_distrib]
        simp only [expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hbias (abs_nonneg _)
  · exact (abs_expect_le steps rem).trans (expect_le hn fun x hx =>
      (contrast_taylor_error F F' hderiv B hB t (step x)).trans (mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hstep x hx) 2) B.coe_nonneg))

private theorem expect_square_add_le {Γ : Type*} (aggregates : Finset Γ)
    (f g : Γ → ℝ) (R T : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hf : (𝔼 a ∈ aggregates, f a ^ 2) ≤ R ^ 2)
    (hg : (𝔼 a ∈ aggregates, g a ^ 2) ≤ T ^ 2) :
    (𝔼 a ∈ aggregates, (f a + g a) ^ 2) ≤ (R + T) ^ 2 := by
  have hm : (𝔼 a ∈ aggregates, f a * g a) ≤ R * T := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hR hT)
    rw [mul_pow]
    exact (expect_mul_sq_le_sq_mul_sq aggregates f g).trans
      (mul_le_mul hf hg (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have hre :
      (𝔼 a ∈ aggregates, (f a + g a) ^ 2) =
        (𝔼 a ∈ aggregates, f a ^ 2) + 2 * (𝔼 a ∈ aggregates, f a * g a) +
          (𝔼 a ∈ aggregates, g a ^ 2) := by
    simp only [add_sq, mul_assoc, expect_eq_sum_div_card,
      sum_add_distrib, ← mul_sum]
    ring
  rw [hre]
  linarith only [hf, hg, hm, sq_nonneg (R + T), show (R + T) ^ 2 = R ^ 2 + 2 * (R * T) + T ^ 2 by ring]

/-- Accumulate the conditional split normalization drift of §32.6(2)
in squared L², starting at the fixed-split normalizer. The exact
conditional telescoping identity is an input. The drift fourth moments
must hold on the split law used for its corresponding mask. -/
theorem trial_split_normalizer_L2 {Γ Ω : Type*}
    (aggregates : Finset Γ) (ranks : Finset ℤ) (orders : ℤ → Γ → Finset Ω)
    (drift : ℤ → Γ → Ω → ℝ) (deviates : ℤ → Γ → Ω → Bool)
    (normal center : Γ → ℝ) (C E S A K : ℝ) (q : ℤ → ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K)
    (horders : ∀ i ∈ ranks, ∀ a ∈ aggregates, (orders i a).Nonempty)
    (hq : ∀ i ∈ ranks, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ ranks, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (hcenter : (𝔼 a ∈ aggregates, center a ^ 2) ≤ E ^ 2)
    (hdrift : ∀ i ∈ ranks,
      (𝔼 a ∈ aggregates, 𝔼 x ∈ orders i a, drift i a x ^ 4) ≤ (C / K) ^ 4)
    (htail : ∀ i ∈ ranks,
      (𝔼 a ∈ aggregates, 𝔼 x ∈ orders i a, if deviates i a x then (1 : ℝ) else 0) ≤ q i ^ 4) :
    let d (i : ℤ) (a : Γ) := 𝔼 x ∈ orders i a, if deviates i a x then drift i a x else 0
    (∀ a ∈ aggregates, normal a - 1 = center a + ∑ i ∈ ranks, d i a) →
    (𝔼 a ∈ aggregates, (normal a - 1) ^ 2) ≤ (E + 64 * A * C * S / K) ^ 2 := by
  classical
  intro d htel
  let b (i : ℤ) := C / K * q i
  have hB (i : ℤ) (hi : i ∈ ranks) : 0 ≤ b i :=
    mul_nonneg (div_nonneg hC hK.le) (hq i hi).1
  have hlocal (i : ℤ) (hi : i ∈ ranks) :
      (𝔼 a ∈ aggregates, d i a ^ 2) ≤ b i ^ 2 := by
    simpa only [b, mul_pow] using trial_masked_drift_L2 aggregates (orders i)
      (drift i) (deviates i) (C / K) (q i) (horders i hi) (hdrift i hi) (htail i hi)
  have hsum (s : Finset ℤ) (hs : s ⊆ ranks) :
      (𝔼 a ∈ aggregates, (∑ i ∈ s, d i a) ^ 2) ≤ (∑ i ∈ s, b i) ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hi' := hs (mem_insert_self i s)
      have hs' : s ⊆ ranks := fun _ hj => hs (mem_insert_of_mem hj)
      simp only [sum_insert hi]
      exact expect_square_add_le aggregates _ _ _ _ (hB i hi')
        (sum_nonneg fun j hj => hB j (hs' hj)) (hlocal i hi') (ih hs')
  have hmass : (∑ i ∈ ranks, q i) ≤ 64 * A * S := by
    simpa using trial_rank_tail_sum ranks S A q hS hA hq hM 0 (by decide)
  have hlimit : (∑ i ∈ ranks, b i) ≤ 64 * A * C * S / K := by
    simp only [b, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left hmass (div_nonneg hC hK.le)).trans_eq ?_
    ring
  calc
    _ = 𝔼 a ∈ aggregates, (center a + ∑ i ∈ ranks, d i a) ^ 2 :=
      expect_congr rfl fun a ha => congrArg (fun v : ℝ => v ^ 2) (htel a ha)
    _ ≤ (E + ∑ i ∈ ranks, b i) ^ 2 := expect_square_add_le aggregates _ _ _ _ hE
      (sum_nonneg hB) hcenter (hsum ranks subset_rfl)
    _ ≤ _ := pow_le_pow_left₀ (add_nonneg hE (sum_nonneg hB)) (add_le_add le_rfl hlimit) 2

/-- The weighted one-step Taylor comparison of §32.6. Separate the
unshifted overlap comparison, the first-order score correction and
the quadratic spending on the same supported test. -/
theorem trial_weighted_overlap_taylor {Ω : Type*}
    (overlap disjoint : Finset Ω) (x step test : Ω → ℝ)
    (F F' : Ω → ℝ → ℝ) (B : ℝ≥0) (H P E₀ E₁ W : ℝ)
    (hderiv : ∀ a t, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul) (F a) (F' a t) t)
    (hLip : ∀ a, LipschitzWith B (F' a))
    (hstep : ∀ a ∈ overlap, |step a| ≤ H / P)
    (hbase : |(𝔼 a ∈ overlap, test a * F a (x a)) -
        (𝔼 a ∈ disjoint, test a * F a (x a))| ≤ E₀)
    (hlinear : |𝔼 a ∈ overlap, test a * F' a (x a) * step a| ≤ E₁)
    (htest : (𝔼 a ∈ overlap, |test a|) ≤ W) :
    |(𝔼 a ∈ overlap, test a * F a (x a + step a)) -
      (𝔼 a ∈ disjoint, test a * F a (x a))| ≤
        E₀ + E₁ + (B : ℝ) * (H / P) ^ 2 * W := by
  let r (a : Ω) := F a (x a + step a) - F a (x a) - F' a (x a) * step a
  let B₀ := (B : ℝ) * (H / P) ^ 2
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hpt (a : Ω) (ha : a ∈ overlap) : |test a * r a| ≤ B₀ * |test a| := by
    rw [abs_mul, mul_comm B₀]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (contrast_taylor_error (F a) (F' a) (hderiv a) B (hLip a) (x a) (step a)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hstep a ha) 2) B.coe_nonneg)
  have hr : |𝔼 a ∈ overlap, test a * r a| ≤ B₀ * W := by
    refine (abs_expect_le overlap _).trans ((expect_le_expect hpt).trans ?_)
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left htest hB₀
  have hsplit :
      (𝔼 a ∈ overlap, test a * F a (x a + step a)) =
      (𝔼 a ∈ overlap, test a * F a (x a)) +
        (𝔼 a ∈ overlap, test a * F' a (x a) * step a) +
        (𝔼 a ∈ overlap, test a * r a) := by
    rw [← expect_add_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun a _ => by dsimp only [r]; ring
  rw [hsplit]
  rw [show
      (𝔼 a ∈ overlap, test a * F a (x a)) +
        (𝔼 a ∈ overlap, test a * F' a (x a) * step a) +
        (𝔼 a ∈ overlap, test a * r a) -
        (𝔼 a ∈ disjoint, test a * F a (x a)) =
      ((𝔼 a ∈ overlap, test a * F a (x a)) -
        (𝔼 a ∈ disjoint, test a * F a (x a))) +
        (𝔼 a ∈ overlap, test a * F' a (x a) * step a) +
        (𝔼 a ∈ overlap, test a * r a) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hbase hlinear)) hr)

end Window.Pairs
