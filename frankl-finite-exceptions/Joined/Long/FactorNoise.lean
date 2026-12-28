module

public import Joined.Long.ScoreNoise
public import Joined.PrivateRankAverageBounds

@[expose] public section

/-! The noise of a sum of fields with external factors: check (3) of §33.5. The changes of
the factors cost `O(R/P)`, and at the stop the factors may be replaced by their values at
score zero. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem weighted_mul_le {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {A B : ℝ}
    (hf : ∑ x, w x * (f x)^2 ≤ A) (hg : ∑ x, w x * (g x)^2 ≤ B) :
    ∑ x, w x * (|f x| * |g x|) ≤ Real.sqrt A * Real.sqrt B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => Real.sqrt (w x) * |f x|)
    (fun x => Real.sqrt (w x) * |g x|)
  have e1 : ∀ x, Real.sqrt (w x) * |f x| * (Real.sqrt (w x) * |g x|) = w x * (|f x| * |g x|) := by
    intro x
    calc _ = (Real.sqrt (w x) * Real.sqrt (w x)) * (|f x| * |g x|) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hw x)]
  have e2 (f : Ω → ℝ) : ∀ x, (Real.sqrt (w x) * |f x|)^2 = w x * (f x)^2 := by
    intro x; rw [mul_pow, Real.sq_sqrt (hw x), sq_abs]
  simp only [e1, e2] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

theorem weighted_abs_le {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h1 : ∑ x, w x = 1) {A : ℝ} (hf : ∑ x, w x * (f x)^2 ≤ A) :
    ∑ x, w x * |f x| ≤ Real.sqrt A := by
  simpa using weighted_mul_le w f (fun _ => 1) hw hf (B := 1) (by simp [h1])

theorem noiseBudget_mono {C κ c₁ e e' q : ℝ} (hC : 0 ≤ C) (h : e ≤ e') :
    noiseBudget C κ c₁ e q ≤ noiseBudget C κ c₁ e' q := by
  unfold noiseBudget
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ?_) le_rfl
  have : 0 ≤ ∑' j : ℕ, (2 * (j : ℝ)) * (Real.sqrt (1 / (1 + κ/2)))^j :=
    tsum_nonneg fun _ => by positivity
  positivity

/-- Upper bound for the mean noise error. -/
noncomputable def factorNoiseBudget (C κ c₁ ε S R K P : ℝ) : ℝ :=
  C^2 * Real.sqrt (noiseBudget (C^3) κ c₁ ε (R^2 / K)) + ε * Real.sqrt (40000 * C) +
    C^3 / P * (Real.sqrt (16 * C * S^2 + 8 * C^2 * R^2) * Real.sqrt (40000 * C)) +
    C^3 * R / P * Real.sqrt (40000 * C)

/-- Algebra of the noise at one outcome. -/
theorem factor_noise_point {ι : Type*} [Fintype ι] (w g g' V V' θ : ι → ℝ) {C N ε x δ z : ℝ}
    (hC : 0 ≤ C) (hw : ∀ ν, 0 ≤ w ν) (hsum : ∑ ν, w ν ≤ C)
    (hg : ∀ ν, |g ν| ≤ C) (hone : |∑ ν, w ν * (g ν * θ ν) - 1| ≤ ε + C^3 * x)
    (hgg : ∀ ν, |g' ν - g ν| ≤ C * δ) (hδ : 0 ≤ δ) (hV : ∀ ν, |V' ν| ≤ C * N) (hN : 0 ≤ N) :
    |∑ ν, w ν * (g' ν * V' ν) - ∑ ν, w ν * (g ν * V ν) - z| ≤
      ∑ ν, w ν * (C * |V' ν - V ν - θ ν * z|) + (ε + C^3 * x) * |z| + C^3 * N * δ := by
  have he : ∑ ν, w ν * (g' ν * V' ν) - ∑ ν, w ν * (g ν * V ν) - z =
      ∑ ν, w ν * (g ν * (V' ν - V ν - θ ν * z)) + (∑ ν, w ν * (g ν * θ ν) - 1) * z +
        ∑ ν, w ν * ((g' ν - g ν) * V' ν) := by
    rw [sub_mul, sum_mul, one_mul, add_sub_assoc', sub_add_eq_add_sub, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun ν _ => by ring
  rw [he]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw ν), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg ν) (abs_nonneg _)) (hw ν)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hone (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun ν => w ν * (C * δ * (C * N))) fun ν _ => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (hw ν), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hgg ν) (hV ν) (abs_nonneg _)
        (by positivity)) (hw ν)
    · rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

theorem factor_sum_near_one {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (g : ι → ℝ → ℝ) {C ε x : ℝ}
    (hC : 0 ≤ C) (hw : ∀ ν, 0 ≤ w ν) (hsum : ∑ ν, w ν ≤ C) (hθ : ∀ ν, |θ ν| ≤ C)
    (hlip : ∀ ν x y, |g ν x - g ν y| ≤ C * |x - y|)
    (h0 : |∑ ν, w ν * (g ν 0 * θ ν) - 1| ≤ ε) :
    |∑ ν, w ν * (g ν x * θ ν) - 1| ≤ ε + C^3 * |x| := by
  have he : ∑ ν, w ν * (g ν x * θ ν) - 1 = (∑ ν, w ν * (g ν 0 * θ ν) - 1) +
      ∑ ν, w ν * ((g ν x - g ν 0) * θ ν) := by
    rw [sub_add_eq_add_sub, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun ν _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add h0 ((abs_sum_le_sum_abs _ _).trans ?_))
  refine (sum_le_sum (g := fun ν => w ν * (C * |x| * C)) fun ν _ => ?_).trans ?_
  · rw [abs_mul, abs_of_nonneg (hw ν), abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hθ ν) (abs_nonneg _) (by positivity)) (hw ν)
    simpa using hlip ν x 0
  · rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem factor_noise {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} {W : ℕ}
    {R κ c₁ C S P ε : ℝ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hP : 0 < P) (hC : 1 ≤ C)
    (hS : 1 ≤ S) (hSR : S ≤ R) (F : FactorFields a) (hF : F.Good b C κ S R)
    (c : Fin a.n → ℝ) (hc : ∀ x, |c x| ≤ C) (hcen : CenteredOnParts b c)
    (hcoef : ∑ x, (c x)^2 ≤ C * (a.r : ℝ) * S^2)
    (hrI : (a.r : ℝ) * ((b.K : ℝ) / b.m) ≤ 2) (hrO : (a.r : ℝ) * ((b.g : ℝ) / b.N) ≤ 2)
    (hcut : ∀ o u, |f.cutoff o u| ≤ (W : ℤ))
    (he : ∀ ν, F.centralError b c ν ≤ ε * S^2)
    (hone : ∀ t, |∑ ν, F.weight ν * (F.factor ν 0 t * F.slope ν) - 1| ≤ ε) :
    (∑ x : PairRoundingOutcome b f.count,
      let o := x.1
      let o' := pairRoundingRelabel o x.2.2.1
      let s := max (f.cutoff o x.2.2.2) (f.cutoff o' x.2.2.2)
      pairRoundingOutcomeWeight f (1/(((4 : ℕ) : ℝ)*S^2)) x *
        |F.value b c P ((chainOfOrders o').row s) - F.value b c P ((chainOfOrders o).row s) -
          (score c ((chainOfOrders o').row 0) - score c ((chainOfOrders o).row 0))|) ≤
      factorNoiseBudget C κ c₁ ε S R b.K P := by
  classical
  have hC0 : 0 ≤ C := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 ≤ R := by linarith
  set p := 1/(((4 : ℕ) : ℝ)*S^2) with hpdef
  have hS2 : 1 ≤ S^2 := by nlinarith only [hS]
  have hp : p ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hm := hb.m_le
  let w := pairRoundingOutcomeWeight f p
  have hw (x) : 0 ≤ w x := pair_rounding_weight_nonneg f hf p hp x
  have hw1 : ∑ x, w x = 1 := pair_rounding_outcome_mass f hf p hp
  let st (o σ : ChainOrders b) (u : Fin f.count) : ℤ :=
    max (f.cutoff o u) (f.cutoff (pairRoundingRelabel o σ) u)
  have hst (o σ u) : |st o σ u| ≤ (W : ℤ) := by
    have h1 := abs_le.mp (hcut o u)
    have h2 := abs_le.mp (hcut (pairRoundingRelabel o σ) u)
    exact abs_le.mpr ⟨h1.1.trans (le_max_left _ _), max_le h1.2 h2.2⟩
  let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
  let dZ (x : PairRoundingOutcome b f.count) := Z (pairRoundingRelabel x.1 x.2.2.1) - Z x.1
  let sc (x : PairRoundingOutcome b f.count) := score c ((chainOfOrders x.1).row (st x.1 x.2.2.1 x.2.2.2))
  let sc' (x : PairRoundingOutcome b f.count) :=
    score c ((chainOfOrders (pairRoundingRelabel x.1 x.2.2.1)).row (st x.1 x.2.2.1 x.2.2.2))
  let V (ν : Fin F.groups) (x : PairRoundingOutcome b f.count) :=
    F.group b ν ((chainOfOrders x.1).row (st x.1 x.2.2.1 x.2.2.2))
  let V' (ν : Fin F.groups) (x : PairRoundingOutcome b f.count) :=
    F.group b ν ((chainOfOrders (pairRoundingRelabel x.1 x.2.2.1)).row (st x.1 x.2.2.1 x.2.2.2))
  -- the four energies
  have hdZ : ∑ x, w x * (dZ x)^2 ≤ 40000 * C :=
    score_noise f hf hb hC0 hS c hcoef hrI hrO (fun _ _ _ => 0) (fun _ _ _ => by simp)
  have hsc : ∑ x, w x * (sc' x - sc x)^2 ≤ 40000 * C :=
    score_noise f hf hb hC0 hS c hcoef hrI hrO st hst
  have hZ : ∑ x, w x * (|Z x.1| + 2 * C * W)^2 ≤ 16 * C * S^2 + 8 * C^2 * R^2 := by
    have h1 : ∑ x, w x * (Z x.1)^2 = 𝔼 o, (Z o)^2 := by
      have := pair_rounding_outcome_marginal f p hp (fun o _ => (Z o)^2) false
      simp only [Bool.false_eq_true, if_false] at this
      rw [this, private_rank_average_by_choice]
      simp only [← sum_mul, hf.2.1, one_mul]
    have h2 := central_score_energy hb hC0 c hcen hcoef hrI hrO
    have h3 : (W : ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb.W_le 2
    have h4 (x : PairRoundingOutcome b f.count) :
        w x * (|Z x.1| + 2 * C * W)^2 ≤ 2 * (w x * (Z x.1)^2) + w x * (8 * C^2 * R^2) := by
      have h5 : (|Z x.1| + 2 * C * W)^2 ≤ 2 * (Z x.1)^2 + 8 * C^2 * R^2 := by
        rw [← sq_abs (Z x.1)]
        nlinarith only [sq_nonneg (|Z x.1| - 2 * C * W),
          mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]
      have := mul_le_mul_of_nonneg_left h5 (hw x)
      linarith
    refine (sum_le_sum fun x _ => h4 x).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, hw1, h1]
    have : 𝔼 o, (Z o)^2 ≤ 8 * C * S^2 := h2
    linarith
  have hgr (ν : Fin F.groups) : ∑ x, w x * (V' ν x - V ν x - F.slope ν * dZ x)^2 ≤
      noiseBudget (C^3) κ c₁ ε (R^2 / b.K) := by
    have hC3 : C ≤ C^3 := by nlinarith only [hC, sq_nonneg (C-1), mul_nonneg hC0 (sub_nonneg.mpr hC)]
    have h := group_noise f hf hb hκ hc₁ (pow_nonneg hC0 3) hS hSR (F.field ν) (hF.test_le ν)
      (hF.room ν) ((hF.deviation_le ν).trans (mul_le_mul_of_nonneg_right hC3 hS0.le)) hcut
      (F.base ν) (fun x => F.slope ν * c x)
      ⟨by rw [← mul_sum, hcen.1, mul_zero], by rw [← mul_sum, hcen.2, mul_zero]⟩ (by
        simp only [mul_pow, ← mul_sum]
        have h1 : (F.slope ν)^2 ≤ C^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF.slope_le ν) 2
        refine (mul_le_mul h1 hcoef (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
        ring) hrI hrO
    have hsl (X : Row a.n) : score (fun x => F.slope ν * c x) X = F.slope ν * score c X := by
      simp only [score, mul_sum]
    simp only [hsl] at h
    refine le_trans (le_of_eq ?_) (h.trans (noiseBudget_mono (pow_nonneg hC0 3) ?_))
    · refine sum_congr rfl fun x _ => ?_
      simp only [w, V, V', dZ, Z, st, FactorFields.group]; ring
    · exact (div_le_iff₀ (by positivity)).mpr (he ν)
  -- pointwise
  have hpt (x : PairRoundingOutcome b f.count) :
      |F.value b c P ((chainOfOrders (pairRoundingRelabel x.1 x.2.2.1)).row (st x.1 x.2.2.1 x.2.2.2)) -
        F.value b c P ((chainOfOrders x.1).row (st x.1 x.2.2.1 x.2.2.2)) - dZ x| ≤
      ∑ ν, F.weight ν * (C * |V' ν x - V ν x - F.slope ν * dZ x|) + ε * |dZ x| +
        C^3 / P * (|(|Z x.1| + 2 * C * W)| * |dZ x|) + C^3 * R / P * |sc' x - sc x| := by
    have hx : |sc x / P| ≤ (|Z x.1| + 2 * C * W) / P := by
      rw [abs_div, abs_of_pos hP]
      refine div_le_div_of_nonneg_right ?_ hP.le
      have hsW := abs_le.mp (hst x.1 x.2.2.1 x.2.2.2)
      have h1 : |sc x - Z x.1| ≤ 2 * C * W := by
        rcases le_total (st x.1 x.2.2.1 x.2.2.2) 0 with h | h
        · refine (chain_score_step hm c hC0 hc x.1 h).trans
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact_mod_cast (show 0 - st x.1 x.2.2.1 x.2.2.2 ≤ (W : ℤ) by omega)
        · rw [abs_sub_comm]
          refine (chain_score_step hm c hC0 hc x.1 h).trans
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact_mod_cast (show st x.1 x.2.2.1 x.2.2.2 - 0 ≤ (W : ℤ) by omega)
      have h2 := abs_add_le (Z x.1) (sc x - Z x.1)
      rw [add_sub_cancel] at h2; linarith
    have h0 := factor_sum_near_one F.weight F.slope
      (fun ν y => F.factor ν y (st x.1 x.2.2.1 x.2.2.2)) (x := sc x / P) hC0
      hF.weight_nonneg hF.weight_sum hF.slope_le
      (fun ν y z => hF.factor_lip ν y z _) (hone _)
    have h1 := factor_noise_point F.weight (fun ν => F.factor ν (sc x / P) (st x.1 x.2.2.1 x.2.2.2))
      (fun ν => F.factor ν (sc' x / P) (st x.1 x.2.2.1 x.2.2.2)) (fun ν => V ν x) (fun ν => V' ν x) F.slope
      (N := R) (δ := |sc' x - sc x| / P) (z := dZ x) (ε := ε)
      (x := (|Z x.1| + 2 * C * W) / P) hC0 hF.weight_nonneg hF.weight_sum
      (fun ν => hF.factor_le ν _ _)
      (h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity))))
      (fun ν => (hF.factor_lip ν _ _ _).trans_eq (by rw [← sub_div, abs_div, abs_of_pos hP]))
      (by positivity) (fun ν => group_le hF ν _) hR0
    have h2 : 0 ≤ |Z x.1| + 2 * C * W := by positivity
    rw [abs_of_nonneg h2]
    have hoff (o : ChainOrders b) : rowOffset b ((chainOfOrders o).row
        (st x.1 x.2.2.1 x.2.2.2)) = st x.1 x.2.2.1 x.2.2.2 := by
      have h3 := abs_le.mp (hst x.1 x.2.2.1 x.2.2.2)
      exact row_offset_chain hm o (by have := hb.inner; omega) (by have := hb.inside; omega)
    simp only [FactorFields.value, add_sub_add_left_eq_sub, hoff]
    refine h1.trans_eq ?_
    ring
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw x)).trans ?_
  have hsplit (x : PairRoundingOutcome b f.count) :
      w x * (∑ ν, F.weight ν * (C * |V' ν x - V ν x - F.slope ν * dZ x|) + ε * |dZ x| +
        C^3 / P * (|(|Z x.1| + 2 * C * W)| * |dZ x|) + C^3 * R / P * |sc' x - sc x|) =
      ∑ ν, F.weight ν * (C * (w x * |V' ν x - V ν x - F.slope ν * dZ x|)) + ε * (w x * |dZ x|) +
        C^3 / P * (w x * (|(|Z x.1| + 2 * C * W)| * |dZ x|)) + C^3 * R / P * (w x * |sc' x - sc x|) := by
    rw [mul_add, mul_add, mul_add, mul_sum]
    congr 1
    · congr 1
      · congr 1
        · exact sum_congr rfl fun ν _ => by ring
        · ring
      · ring
    · ring
  simp only [hsplit, sum_add_distrib, ← mul_sum]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hone 0)
  unfold factorNoiseBudget
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum (g := fun ν => F.weight ν * (C * Real.sqrt
      (noiseBudget (C^3) κ c₁ ε (R^2 / b.K)))) fun ν _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (weighted_abs_le w _ hw hw1 (hgr ν)) hC0)
      (hF.weight_nonneg ν)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hF.weight_sum (by positivity)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (weighted_abs_le w _ hw hw1 hdZ) hε
  · exact mul_le_mul_of_nonneg_left (weighted_mul_le w _ _ hw hZ hdZ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (weighted_abs_le w _ hw hw1 hsc) (by positivity)

end WindowLong
