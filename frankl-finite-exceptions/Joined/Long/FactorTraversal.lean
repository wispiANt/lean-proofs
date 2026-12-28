module

public import Joined.Long.FactorStep
public import Joined.Long.GroupMaximal
public import Joined.PairRoundingConditioning
public import Joined.PrivateProjectionEnergy

@[expose] public section

/-! The two stopped paths of a sum of fields with external factors (§33.5, check (1)). -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem chain_score_eq {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (c : Fin a.n → ℝ)
    (o : ChainOrders b) (i : ℤ) :
    score c ((chainOfOrders o).row i) =
      score (fun x => c (rankPairInside b hm x)) (orderedPrefix o.1 ((b.K : ℤ) + i).toNat) +
      score (fun x => c (rankPairOutside b hm x)) (orderedPrefix o.2 ((b.g : ℤ) - i).toNat) := by
  rw [chain_row_as_rank_pair hm, central_score_part_sum hm c]

theorem chain_score_step {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (c : Fin a.n → ℝ)
    {C₀ : ℝ} (h0 : 0 ≤ C₀) (hc : ∀ x, |c x| ≤ C₀) (o : ChainOrders b) {i j : ℤ} (hij : i ≤ j) :
    |score c ((chainOfOrders o).row i) - score c ((chainOfOrders o).row j)| ≤
      2 * C₀ * ((j - i : ℤ) : ℝ) := by
  rw [chain_score_eq hm, chain_score_eq hm]
  have h1 := score_prefix_step (fun x => c (rankPairInside b hm x)) h0 (fun x => hc _) o.1
    (show ((b.K : ℤ) + i).toNat ≤ ((b.K : ℤ) + j).toNat by omega)
  have h2 := score_prefix_step (fun x => c (rankPairOutside b hm x)) h0 (fun x => hc _) o.2
    (show ((b.g : ℤ) - j).toNat ≤ ((b.g : ℤ) - i).toNat by omega)
  have e1 : ((((b.K : ℤ) + j).toNat - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) ≤ ((j - i : ℤ) : ℝ) := by
    exact_mod_cast (show ((((b.K : ℤ) + j).toNat - ((b.K : ℤ) + i).toNat : ℕ) : ℤ) ≤ j - i by omega)
  have e2 : ((((b.g : ℤ) - i).toNat - ((b.g : ℤ) - j).toNat : ℕ) : ℝ) ≤ ((j - i : ℤ) : ℝ) := by
    exact_mod_cast (show ((((b.g : ℤ) - i).toNat - ((b.g : ℤ) - j).toNat : ℕ) : ℤ) ≤ j - i by omega)
  have h1' := abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left e1 h0))
  have h2' := abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left e2 h0))
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- The constant in the drift bound of 24.4. -/
noncomputable def driftConstant (κ : ℝ) : ℝ :=
  192 * (∑' j : ℕ, (2 * (j : ℝ)) * (Real.sqrt (1 / (1 + κ/2)))^j)

theorem driftConstant_nonneg (κ : ℝ) : 0 ≤ driftConstant κ :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

/-- Change of a factor in one step. -/
noncomputable def factorStepSize (C R P : ℝ) : ℝ := 2 * C^2 / P + C / R

/-- Bound for the second moment of one step of a group. -/
noncomputable def groupSquare (C κ c₁ S R K : ℝ) : ℝ :=
  C * R * (4 * driftConstant κ * (C * S) / K + 2 * (C * R) / (κ * c₁ * K))

/-- Bound for the size of a group after one step. -/
noncomputable def groupSize (C κ c₁ S R K : ℝ) : ℝ := 4 * (C * S) + 1 + groupSquare C κ c₁ S R K

noncomputable def driftBudget (C κ c₁ S R K P : ℝ) : ℝ :=
  2 * C * (C * (2 * driftConstant κ * (C * S) / K) + factorStepSize C R P * groupSize C κ c₁ S R K)

noncomputable def squareBudget (C κ c₁ S R K P : ℝ) : ℝ :=
  2 * C^2 * (2 * C^2 * groupSquare C κ c₁ S R K +
    2 * ((factorStepSize C R P)^2 * (C * R)) * groupSize C κ c₁ S R K)

theorem expect_sq_of_sqrt {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {d : ℝ}
    (h : Real.sqrt (𝔼 x ∈ S, (f x)^2) ≤ d) : 𝔼 x ∈ S, (f x)^2 ≤ d^2 := by
  rw [← Real.sq_sqrt (expect_nonneg fun x _ => sq_nonneg (f x))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem expect_weighted_sq {Ω ι : Type*} (S : Finset Ω) (hS : S.Nonempty) (s : Finset ι)
    (w : ι → ℝ) (f : ι → Ω → ℝ) {A p e q : ℝ} (hA0 : 0 ≤ A) (hq : 0 ≤ q)
    (hw : ∀ ν ∈ s, 0 ≤ w ν) (hA : ∑ ν ∈ s, w ν ≤ A)
    (hf : ∀ ν ∈ s, 𝔼 x ∈ S, (f ν x)^2 ≤ q) :
    𝔼 x ∈ S, (∑ ν ∈ s, w ν * (p * f ν x + e))^2 ≤ A^2 * (2 * p^2 * q + 2 * e^2) := by
  refine (expect_le_expect fun x _ => weighted_sq_le s w (fun ν => p * f ν x + e) hw hA).trans ?_
  rw [← mul_expect, expect_sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  refine (sum_le_sum (g := fun ν => w ν * (2 * p^2 * q + 2 * e^2)) fun ν hν => ?_).trans ?_
  · rw [← mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (hw ν hν)
    refine (expect_le_expect (g := fun x => 2 * p^2 * (f ν x)^2 + 2 * e^2) fun x _ => ?_).trans ?_
    · nlinarith only [sq_nonneg (p * f ν x - e)]
    · rw [expect_add_distrib, ← mul_expect, expect_const hS]
      have := mul_le_mul_of_nonneg_left (hf ν hν) (show 0 ≤ 2 * p^2 by positivity)
      linarith
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hA (by positivity)

/-- The change of a factor against the fields after the step. -/
theorem factor_remainder {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (h V V' : Ω → ℝ)
    {δ N M Γ : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N) (hh : ∀ x ∈ S, |h x| ≤ δ)
    (hV' : ∀ x ∈ S, |V' x| ≤ N) (hV : ∀ x ∈ S, |V x| ≤ M)
    (hΓ : 𝔼 x ∈ S, (V' x - V x)^2 ≤ Γ) :
    𝔼 x ∈ S, |h x * V' x| ≤ δ * (M + 1 + Γ) ∧
    𝔼 x ∈ S, (h x * V' x)^2 ≤ δ^2 * N * (M + 1 + Γ) := by
  have h1 : 𝔼 x ∈ S, |V' x| ≤ M + 1 + Γ := by
    refine (expect_le_expect (g := fun x => (M + 1) + (V' x - V x)^2) fun x hx => ?_).trans ?_
    · have h2 := abs_add_le (V x) (V' x - V x)
      rw [add_sub_cancel] at h2
      have h3 : |V' x - V x| ≤ 1 + (V' x - V x)^2 := by
        rw [← sq_abs]; nlinarith only [sq_nonneg (|V' x - V x| - 1), abs_nonneg (V' x - V x)]
      linarith [hV x hx]
    · rw [expect_add_distrib, expect_const hS]; linarith
  constructor
  · refine (expect_le_expect (g := fun x => δ * |V' x|) fun x hx => ?_).trans ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hh x hx) (abs_nonneg _)
    · rw [← mul_expect]; exact mul_le_mul_of_nonneg_left h1 hδ
  · refine (expect_le_expect (g := fun x => δ^2 * N * |V' x|) fun x hx => ?_).trans ?_
    · rw [mul_pow, mul_assoc, ← sq_abs, ← sq_abs (V' x)]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hh x hx) 2) ?_ (sq_nonneg _) (sq_nonneg _)
      rw [sq]; exact mul_le_mul_of_nonneg_right (hV' x hx) (abs_nonneg _)
    · rw [← mul_expect]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Norm of a weighted sum of functions with a common norm. -/
theorem weighted_norm_le {Ω ι : Type*} (S : Finset Ω) (hS : S.Nonempty) (s : Finset ι)
    (w : ι → ℝ) (f : ι → Ω → ℝ) {A q : ℝ} (hA0 : 0 ≤ A) (hq : 0 ≤ q)
    (hw : ∀ ν ∈ s, 0 ≤ w ν) (hA : ∑ ν ∈ s, w ν ≤ A)
    (hf : ∀ ν ∈ s, 𝔼 x ∈ S, (f ν x)^2 ≤ q^2) :
    Real.sqrt (𝔼 x ∈ S, (∑ ν ∈ s, w ν * f ν x)^2) ≤ 2 * A * q := by
  have h := expect_weighted_sq S hS s w f (p := 1) (e := 0) hA0 (sq_nonneg q) hw hA hf
  simp only [one_mul, add_zero] at h
  rw [← Real.sqrt_sq (show 0 ≤ 2 * A * q by positivity)]
  refine Real.sqrt_le_sqrt (h.trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg q)]

theorem expect_smul_sq_le {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {p q : ℝ}
    (hf : 𝔼 x ∈ S, (f x)^2 ≤ q^2) : 𝔼 x ∈ S, (p * f x)^2 ≤ (p * q)^2 := by
  simp only [mul_pow, ← mul_expect]; exact mul_le_mul_of_nonneg_left hf (sq_nonneg p)

open Classical in
set_option maxHeartbeats 1600000 in
/-- Envelopes for the steps of a sum of fields with external factors, uniform over the
rectangle. -/
theorem factor_envelopes {a : Parameters} {b : Split a} {W : ℕ} {R κ c₁ C S P : ℝ}
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hP : 0 < P) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (F : FactorFields a) (hF : F.Good b C κ S R) (c : Fin a.n → ℝ)
    (hc : ∀ x, |c x| ≤ C) :
    ∃ B Γ : ChainOrders b → ℝ,
      Real.sqrt (𝔼 o : ChainOrders b, (B o)^2) ≤ driftBudget C κ c₁ S R b.K P ∧
      Real.sqrt (𝔼 o : ChainOrders b, (Γ o)^2) ≤ squareBudget C κ c₁ S R b.K P ∧
      ∀ i : ℤ, -(W : ℤ) < i → i ≤ W → ∀ p : ChainOrders b,
        |finiteHistoryAverage (fun _ => 1)
          (fun o => F.value b c P ((chainOfOrders o).row (i-1)) -
            F.value b c P ((chainOfOrders o).row i)) (backwardChainHistory i) p| ≤ B p ∧
        finiteHistoryAverage (fun _ => 1)
          (fun o => (F.value b c P ((chainOfOrders o).row (i-1)) -
            F.value b c P ((chainOfOrders o).row i))^2) (backwardChainHistory i) p ≤ Γ p := by
  have hR : 0 ≤ R := (Nat.cast_nonneg _).trans hb.W_le
  have hK : (0:ℝ) < b.K := by exact_mod_cast hb.K_pos
  have hD := driftConstant_nonneg κ
  have key (ν : Fin F.groups) := rounding_actual_uniform_controls b hb.m_le (F.field ν) W R κ c₁
    hκ hc₁ hb.W_le hb.gap hb.K_pos hb.g_pos ⟨by have := hb.inner; omega, by have := hb.inner; omega⟩
    hb.inside hb.outside hb.margin (hF.test_le ν) (fun j X => hF.room ν j X)
  beta_reduce at key
  choose B Γ hB hΓ hE using key
  have key' (ν : Fin F.groups) := group_maximal hb hκ (F.field ν) (hF.room ν) (hF.center_zero ν)
  choose M _ hM hM' using key'
  set N := C * R with hN
  set δ := factorStepSize C R P with hδ
  have hN0 : 0 ≤ N := by positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; unfold factorStepSize; positivity
  set d₀ := 2 * driftConstant κ * (C * S) / b.K with hd₀
  set q₀ := groupSquare C κ c₁ S R b.K with hq₀
  have hd₀0 : 0 ≤ d₀ := by positivity
  have hq₀0 : 0 ≤ q₀ := by rw [hq₀]; unfold groupSquare; positivity
  have hBν (ν) : 𝔼 o : ChainOrders b, (B ν o)^2 ≤ d₀^2 := by
    refine expect_sq_of_sqrt _ _ ((hB ν).trans ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF.deviation_le ν) (by positivity)) hK.le
  have hΓν (ν) : 𝔼 o : ChainOrders b, (Γ ν o)^2 ≤ q₀^2 := by
    refine expect_sq_of_sqrt _ _ ((hΓ ν).trans ?_)
    rw [Fintype.card_fin]
    have h1 := hF.count_le ν
    have h2 : 4 * driftConstant κ * (∑ j, (F.field ν j).deviation b) / b.K ≤
        4 * driftConstant κ * (C * S) / b.K := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF.deviation_le ν) (by positivity)) hK.le
    have h3 : 2 * (F.count ν : ℝ) / (κ * c₁ * b.K) ≤ 2 * N / (κ * c₁ * b.K) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 : 0 ≤ ∑ j, (F.field ν j).deviation b := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact mul_le_mul h1 (add_le_add h2 h3)
      (add_nonneg (div_nonneg (mul_nonneg (by positivity) h4) hK.le) (by positivity)) hN0
  have hMν (ν) : 𝔼 o : ChainOrders b, (M ν o)^2 ≤ (4 * (C * S))^2 :=
    (hM ν).trans (pow_le_pow_left₀ (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (hF.deviation_le ν) (by norm_num)) 2)
  set m₀ := groupSize C κ c₁ S R b.K with hm₀
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; unfold groupSize; positivity
  have hNν (ν) : 𝔼 o : ChainOrders b, (M ν o + 1 + Γ ν o)^2 ≤ m₀^2 := by
    have h1 : 𝔼 _o : ChainOrders b, (1:ℝ)^2 ≤ 1^2 := by simp
    exact expect_add_sq_le univ _ _ (by positivity) hq₀0
      (expect_add_sq_le univ _ _ (by positivity) zero_le_one (hMν ν) h1) (hΓν ν)
  refine ⟨fun o => ∑ ν, F.weight ν * (C * B ν o + δ * (M ν o + 1 + Γ ν o)),
    fun o => C * ∑ ν, F.weight ν * (2 * C^2 * Γ ν o + 2 * (δ^2 * N * (M ν o + 1 + Γ ν o))),
    ?_, ?_, ?_⟩
  · exact weighted_norm_le univ univ_nonempty univ F.weight _ hC (by positivity)
      (fun ν _ => hF.weight_nonneg ν) hF.weight_sum fun ν _ =>
        expect_add_sq_le univ _ _ (by positivity) (by positivity)
          (expect_smul_sq_le _ _ (hBν ν)) (expect_smul_sq_le _ _ (hNν ν))
  · simp only [mul_pow C, ← mul_expect]
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    refine (mul_le_mul_of_nonneg_left (weighted_norm_le univ univ_nonempty univ F.weight _ hC
      (q := 2 * C^2 * q₀ + 2 * (δ^2 * N) * m₀) (by positivity)
      (fun ν _ => hF.weight_nonneg ν) hF.weight_sum fun ν _ => ?_) hC).trans_eq ?_
    · simp only [← mul_assoc]
      exact expect_add_sq_le univ _ _ (by positivity) (by positivity)
        (expect_smul_sq_le _ _ (hΓν ν)) (expect_smul_sq_le _ _ (hNν ν))
    · unfold squareBudget; ring
  · intro i hi hi' p
    simp only [finite_history_unweighted_expect] at hE ⊢
    set T := univ.filter fun y : ChainOrders b =>
        backwardChainHistory i y = backwardChainHistory i p with hT
    have hTne : T.Nonempty := ⟨p, by simp [hT]⟩
    have hrow (o : ChainOrders b) (ho : o ∈ T) :
        (chainOfOrders o).row i = (chainOfOrders p).row i :=
      backward_chain_history_row hb.m_le i (by have := hb.inside; omega) (mem_filter.mp ho).2
    have hoff (o : ChainOrders b) : rowOffset b ((chainOfOrders o).row i) = i :=
      row_offset_chain hb.m_le o (by have := hb.inner; omega) (by have := hb.inside; omega)
    have hoff' (o : ChainOrders b) : rowOffset b ((chainOfOrders o).row (i-1)) = i-1 :=
      row_offset_chain hb.m_le o (by have := hb.inner; omega) (by have := hb.inside; omega)
    have hΓ' (ν) : 𝔼 o ∈ T, (F.group b ν ((chainOfOrders o).row (i-1)) -
        F.group b ν ((chainOfOrders o).row i))^2 ≤ Γ ν p := by
      simp only [FactorFields.group]; convert (hE ν i hi hi' p).2
    have hrem (ν) := factor_remainder T hTne
      (fun o => F.factor ν (score c ((chainOfOrders o).row (i-1)) / P) (i-1) -
        F.factor ν (score c ((chainOfOrders o).row i) / P) i)
      (fun o => F.group b ν ((chainOfOrders o).row i))
      (fun o => F.group b ν ((chainOfOrders o).row (i-1))) (M := M ν p) hδ0 hN0
      (fun o _ => by
        have h := chain_score_step hb.m_le c hC hc o (show i - 1 ≤ i by omega)
        have h1 : ((i - (i - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
        rw [h1, mul_one] at h
        refine (abs_sub_le _ (F.factor ν (score c ((chainOfOrders o).row i) / P) (i-1)) _).trans
          (add_le_add ((hF.factor_lip ν _ _ _).trans ?_) (hF.factor_shift ν _ _))
        rw [← sub_div, abs_div, abs_of_pos hP]
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hP.le) hC).trans_eq ?_
        ring)
      (fun o _ => group_le hF ν _)
      (fun o ho => by rw [hrow o ho]; exact hM' ν i (abs_le.mpr ⟨hi.le, hi'⟩) p) (hΓ' ν)
    have := factor_step T univ F.weight
      (fun ν o => F.factor ν (score c ((chainOfOrders o).row i) / P) i)
      (fun ν o => F.factor ν (score c ((chainOfOrders o).row (i-1)) / P) (i-1))
      (fun ν o => F.group b ν ((chainOfOrders o).row i))
      (fun ν o => F.group b ν ((chainOfOrders o).row (i-1)))
      (fun ν => F.factor ν (score c ((chainOfOrders p).row i) / P) i)
      (fun ν => B ν p) (fun ν => Γ ν p) _ _ hC
      (fun ν _ => hF.weight_nonneg ν) hF.weight_sum
      (fun ν _ o ho => by rw [hrow o ho]) (fun ν _ => hF.factor_le ν _ _)
      (fun ν _ => (hrem ν).1) (fun ν _ => (hrem ν).2)
      (fun ν _ => by simp only [FactorFields.group]; convert (hE ν i hi hi' p).1)
      (fun ν _ => hΓ' ν)
    simp only [FactorFields.value, add_sub_add_left_eq_sub, hoff, hoff']
    convert this

open Classical in
/-- Finite form of 24.4(3) for a sum of fields with external factors. -/
theorem factor_traversal {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} {W : ℕ}
    {R κ c₁ C S P : ℝ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hP : 0 < P) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (F : FactorFields a) (hF : F.Good b C κ S R) (c : Fin a.n → ℝ)
    (hc : ∀ x, |c x| ≤ C) (hcut : ∀ o u, |f.cutoff o u| ≤ (W : ℤ))
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (noisy : Bool) (η : ℝ) (hη : 0 < η) :
    (∑ x : PairRoundingOutcome b f.count,
      let o := x.1
      let o' := pairRoundingRelabel o x.2.2.1
      let t := f.cutoff o x.2.2.2
      let s := f.cutoff o' x.2.2.2
      let q := if noisy then o' else o
      let r := f.cutoff q x.2.2.2
      if (η + η^(1/4 : ℝ)) * (1 + |((s - t : ℤ) : ℝ)|) <
          |F.value b c P ((chainOfOrders q).row r) -
            F.value b c P ((chainOfOrders q).row (max t s))|
      then pairRoundingOutcomeWeight f p x else 0) ≤
    (driftBudget C κ c₁ S R b.K P / η)^2 + (squareBudget C κ c₁ S R b.K P / η)^2 +
      4 * Real.sqrt η := by
  obtain ⟨B, Γ, hB, hΓ, hE⟩ := factor_envelopes hb hκ hc₁ hP hC hS F hF c hc
  let G (o _ σ : ChainOrders b) (u : Fin f.count) : ℝ :=
    let o' := pairRoundingRelabel o σ
    let t := f.cutoff o u
    let s := f.cutoff o' u
    let q := if noisy then o' else o
    let r := f.cutoff q u
    if (η + η^(1/4 : ℝ)) * (1 + |((s - t : ℤ) : ℝ)|) <
        |F.value b c P ((chainOfOrders q).row r) -
          F.value b c P ((chainOfOrders q).row (max t s))| then 1 else 0
  have hfin : ∀ π σ u, (𝔼 o : ChainOrders b, G o π σ u) ≤
      (driftBudget C κ c₁ S R b.K P / η)^2 + (squareBudget C κ c₁ S R b.K P / η)^2 +
        4 * Real.sqrt η := by
    intro π σ u
    exact rounding_traversal_envelopes f hf hb.m_le W (by have := hb.inside; omega) hcut
      (F.value b c P) B Γ _ _
      ((Real.sqrt_nonneg _).trans hB) ((Real.sqrt_nonneg _).trans hΓ) hB hΓ hE u σ noisy η hη
  refine (le_of_eq ?_).trans (pair_rounding_outcome_conditional_le f hf p hp G _ hfin)
  refine sum_congr rfl fun x _ => ?_
  simp only [G]
  split_ifs <;> ring

end WindowLong
