module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Probability.Moments.SubGaussian
public import Joined.LastTools.Esymm

@[expose] public section

universe u v w

/-!
# Means over the `k`-subsets of a finite set; Hoeffding's inequality for the size of a section (Lemma 17 (a))
-/

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type u} [decAlpha : DecidableEq α]

/-- The mean of `f X` for a uniform `k`-subset `X` of `M`. -/
noncomputable def smean (M : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  𝔼 X ∈ M.powersetCard k, f X

open Classical in
/-- The probability of `P X` for a uniform `k`-subset `X` of `M`. -/
noncomputable def sprob (M : Finset α) (k : ℕ) (P : Finset α → Prop) : ℝ :=
  smean M k fun X => if P X then 1 else 0

variable {M : Finset α}

lemma smean_eq (M : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    smean M k f = (∑ X ∈ M.powersetCard k, f X) / (M.card.choose k : ℝ) := by
  rw [smean, expect_eq_sum_div_card, card_powersetCard]

lemma smean_congr {k : ℕ} {f g : Finset α → ℝ} (h : ∀ X ⊆ M, X.card = k → f X = g X) :
    smean M k f = smean M k g :=
  expect_congr rfl fun X hX => h X (mem_powersetCard.1 hX).1 (mem_powersetCard.1 hX).2

lemma smean_mono {k : ℕ} {f g : Finset α → ℝ} (h : ∀ X ⊆ M, X.card = k → f X ≤ g X) :
    smean M k f ≤ smean M k g :=
  expect_le_expect fun X hX => h X (mem_powersetCard.1 hX).1 (mem_powersetCard.1 hX).2

lemma smean_nonneg {k : ℕ} {f : Finset α → ℝ} (h : ∀ X ⊆ M, X.card = k → 0 ≤ f X) :
    0 ≤ smean M k f :=
  expect_nonneg fun X hX => h X (mem_powersetCard.1 hX).1 (mem_powersetCard.1 hX).2

lemma smean_const {k : ℕ} (hk : k ≤ M.card) (a : ℝ) : smean M k (fun _ => a) = a :=
  expect_const (powersetCard_nonempty.2 hk) a

lemma smean_add (k : ℕ) (f g : Finset α → ℝ) :
    smean M k (fun X => f X + g X) = smean M k f + smean M k g := expect_add_distrib _ _ _

lemma smean_sub (k : ℕ) (f g : Finset α → ℝ) :
    smean M k (fun X => f X - g X) = smean M k f - smean M k g := expect_sub_distrib _ _ _

lemma smean_mul_left (k : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    smean M k (fun X => a * f X) = a * smean M k f := (mul_expect _ _ _).symm

lemma smean_sum {ι : Type w} (s : Finset ι) (k : ℕ) (f : ι → Finset α → ℝ) :
    smean M k (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, smean M k (f i) := expect_sum_comm _ _ _

lemma sprob_mono {k : ℕ} {P Q : Finset α → Prop} (h : ∀ X ⊆ M, X.card = k → P X → Q X) :
    sprob M k P ≤ sprob M k Q :=
  smean_mono fun X hX hk => by
    by_cases hP : P X
    · simp [hP, h X hX hk hP]
    · simp only [hP, ite_false]; split_ifs <;> norm_num

lemma sprob_nonneg (k : ℕ) (P : Finset α → Prop) : 0 ≤ sprob M k P :=
  smean_nonneg fun X _ _ => by split_ifs <;> norm_num

lemma sprob_le_one {k : ℕ} (hk : k ≤ M.card) (P : Finset α → Prop) : sprob M k P ≤ 1 :=
  (smean_mono fun X _ _ => by split_ifs <;> norm_num).trans_eq (smean_const hk 1)

lemma sprob_or_le (k : ℕ) (P Q : Finset α → Prop) :
    sprob M k (fun X => P X ∨ Q X) ≤ sprob M k P + sprob M k Q := by
  rw [sprob, sprob, sprob, ← smean_add]
  refine smean_mono fun X _ _ => ?_
  by_cases hP : P X <;> by_cases hQ : Q X <;> simp [hP, hQ]

/-- Markov's inequality after a positive transformation. -/
lemma sprob_le_of_le {k : ℕ} {P : Finset α → Prop} {f : Finset α → ℝ} {a : ℝ} (ha : 0 < a)
    (h0 : ∀ X ⊆ M, X.card = k → 0 ≤ f X) (h : ∀ X ⊆ M, X.card = k → P X → a ≤ f X) :
    sprob M k P ≤ smean M k f / a := by
  rw [le_div_iff₀ ha, mul_comm, sprob, ← smean_mul_left]
  refine smean_mono fun X hX hk => ?_
  by_cases hP : P X
  · simpa [hP] using h X hX hk hP
  · simpa [hP] using h0 X hX hk

/-- Uniform subsets are weighted subsets with weights `1`. -/
lemma smean_eq_wmean (k : ℕ) (f : Finset α → ℝ) : smean M k f = wmean M (fun _ => 1) k f := by
  rw [smean_eq, wmean, es]
  simp [card_powersetCard]

/-- Exposing the membership of one label. -/
lemma smean_insert {x : α} (hx : x ∉ M) {k : ℕ} (hk : k ≤ M.card) (f : Finset α → ℝ) :
    smean (insert x M) (k + 1) f =
      (1 - ((k : ℝ) + 1) / (M.card + 1)) * smean M (k + 1) f +
        ((k : ℝ) + 1) / (M.card + 1) * smean M k (fun X => f (insert x X)) := by
  rw [smean_eq, smean_eq, smean_eq, card_insert_of_notMem hx, sum_split _ hx]
  have h1 : ((M.card.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hN : ((M.card : ℝ) + 1) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((M.card + 1).choose (k + 1) : ℝ) * (k + 1) = (M.card + 1) * M.card.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq M.card k).symm
  have h2' : ((M.card + 1).choose (k + 1) : ℝ) = (M.card + 1) * M.card.choose k / (k + 1) := by
    rw [eq_div_iff hk1, h2]
  rcases hk.eq_or_lt with h | h
  · have h3 : M.powersetCard (k + 1) = ∅ := powersetCard_eq_empty.2 (by omega)
    rw [h3, sum_empty, h2', ← h]
    rw [Nat.choose_self]
    field_simp
    simp
  · have h3 : ((M.card.choose (k + 1) : ℕ) : ℝ) * (k + 1) = M.card.choose k * ((M.card : ℝ) - k) := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast Nat.choose_succ_right_eq M.card k
    have h4 : (0 : ℝ) < (M.card : ℝ) - k := by rw [sub_pos]; exact_mod_cast h
    have h3' : ((M.card.choose (k + 1) : ℕ) : ℝ) = M.card.choose k * ((M.card : ℝ) - k) / (k + 1) := by
      rw [eq_div_iff hk1, h3]
    rw [h2', h3']
    field_simp
    ring

/-- Hoeffding's lemma for a two-point law. -/
lemma two_point {q a b : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hm : (1 - q) * a + q * b = 0)
    (hd : |b - a| ≤ 1) (l : ℝ) :
    (1 - q) * Real.exp (l * a) + q * Real.exp (l * b) ≤ Real.exp (l ^ 2 / 8) := by
  classical
  let μ : MeasureTheory.Measure ℝ :=
    ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac a +
      ENNReal.ofReal q • MeasureTheory.Measure.dirac b
  have hμ : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply,
      MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0]; simp⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 - q) * f a + q * f b := by
    intro f
    have hi : ∀ (c : ℝ) (z : ℝ), MeasureTheory.Integrable f
        (ENNReal.ofReal c • MeasureTheory.Measure.dirac z) := fun c z =>
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_add_measure (hi _ _) (hi _ _), MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
    rfl
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
    (X := fun x : ℝ => x) (a := min a b) (b := max a b) aemeasurable_id (by
      rw [MeasureTheory.ae_add_measure_iff]
      constructor <;> refine MeasureTheory.Measure.ae_smul_measure ?_ _ <;>
        rw [MeasureTheory.ae_dirac_eq] <;> simp) (by rw [hint]; exact hm)
  have h := hsub.mgf_le l
  rw [ProbabilityTheory.mgf, hint] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h2 : (((‖max a b - min a b‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b - a) ^ 2 / 4 := by
    push_cast
    rw [max_sub_min_eq_abs, Real.norm_eq_abs, abs_abs, div_pow, sq_abs]; norm_num
  have h3 : (b - a) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (b - a)]
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg l)]

/-- **Lemma 17 (a).** Exponential moments of the size of `X ∩ S`, uniformly in `k`. -/
theorem smean_exp_inter (l : ℝ) (S : Finset α) : ∀ (M : Finset α) (_ : S ⊆ M) (k : ℕ)
    (_ : k ≤ M.card), smean M k (fun X => Real.exp (l * ((X ∩ S).card - k * S.card / M.card))) ≤
      Real.exp (l ^ 2 * S.card / 8) := by
  induction S using Finset.induction_on with
  | empty => intro M _ k hk; simp [smean_const hk]
  | insert x S hx ih =>
    intro M hS k hk
    obtain ⟨M', hxM', rfl⟩ : ∃ M', x ∉ M' ∧ M = insert x M' :=
      ⟨M.erase x, notMem_erase x M, (insert_erase (hS (mem_insert_self _ _))).symm⟩
    have hSM : S ⊆ M' := fun y hy => (mem_insert.1 (hS (mem_insert_of_mem hy))).resolve_left
      (by rintro rfl; exact hx hy)
    have hcard : (insert x M').card = M'.card + 1 := card_insert_of_notMem hxM'
    rcases k with _ | k
    · have : smean (insert x M') 0 (fun X => Real.exp (l * ((X ∩ insert x S).card - (0 : ℕ) *
          (insert x S).card / (insert x M').card))) = 1 := by
        rw [smean, powersetCard_zero, expect_singleton]; norm_num
      rw [this]
      exact Real.one_le_exp (by positivity)
    have hk' : k ≤ M'.card := by omega
    rw [smean_insert hxM' hk', card_insert_of_notMem hxM', card_insert_of_notMem hx]
    set N : ℝ := (M'.card : ℝ) with hN
    set s : ℝ := (S.card : ℝ) with hs
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hkN : (k : ℝ) ≤ N := by rw [hN]; exact_mod_cast hk'
    have hsN : s ≤ N := by rw [hN, hs]; exact_mod_cast card_le_card hSM
    have hN1 : N + 1 ≠ 0 := by positivity
    push_cast
    set q : ℝ := ((k : ℝ) + 1) / (N + 1) with hq
    set m : ℝ := ((k : ℝ) + 1) * (s + 1) / (N + 1) with hm
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    set a : ℝ := ((k : ℝ) + 1) * s / N - m with ha
    set b : ℝ := 1 + (k : ℝ) * s / N - m with hb
    -- the two conditional means
    have e1 : (1 - q) * smean M' (k + 1)
        (fun X => Real.exp (l * ((X ∩ insert x S).card - m))) ≤
        (1 - q) * (Real.exp (l * a) * Real.exp (l ^ 2 * s / 8)) := by
      rcases hk'.eq_or_lt with h | h
      · have : q = 1 := by
          rw [hq, hN, ← h]; exact div_self (by positivity)
        rw [this]; simp
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := ih M' hSM (k + 1) h
      rw [← hN] at this
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Real.exp_pos (l * a)).le)
      rw [← smean_mul_left]
      refine smean_congr fun X hX _ => ?_
      rw [← Real.exp_add, inter_insert_of_notMem fun h => hxM' (hX h)]
      congr 1
      push_cast
      rw [ha]; ring
    have e2 : q * smean M' k
        (fun X => Real.exp (l * ((insert x X ∩ insert x S).card - m))) ≤
        q * (Real.exp (l * b) * Real.exp (l ^ 2 * s / 8)) := by
      refine mul_le_mul_of_nonneg_left ?_ hq0
      have := ih M' hSM k hk'
      rw [← hN] at this
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Real.exp_pos (l * b)).le)
      rw [← smean_mul_left]
      refine smean_congr fun X hX _ => ?_
      rw [← Real.exp_add, ← insert_inter_distrib,
        card_insert_of_notMem fun h => hx (mem_inter.1 h).2]
      congr 1
      push_cast
      rw [hb]; ring
    have h2 : (1 - q) * a + q * b = 0 := by
      rcases hN0.eq_or_lt with h | h
      · have hs' : s = 0 := by linarith
        have hk0 : (k : ℝ) = 0 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        rw [ha, hb, hm, hq, hs', hk0, ← h]; norm_num
      · rw [ha, hb, hm, hq]; field_simp; ring
    have h3 : |b - a| ≤ 1 := by
      have : b - a = 1 - s / N := by rw [ha, hb]; ring
      rw [this, abs_le]
      have h4 : s / N ≤ 1 := div_le_one_of_le₀ hsN hN0
      have h5 : 0 ≤ s / N := by positivity
      constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_right (two_point hq0 hq1 h2 h3 l)
      (Real.exp_pos (l ^ 2 * s / 8)).le
    refine (add_le_add e1 e2).trans ?_
    calc _ = ((1 - q) * Real.exp (l * a) + q * Real.exp (l * b)) * Real.exp (l ^ 2 * s / 8) := by
          ring
      _ ≤ _ := h4
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Tail form of Lemma 17 (a). -/
theorem sprob_inter {S : Finset α} (hS : S ⊆ M) {k : ℕ} (hk : k ≤ M.card) {y : ℝ} (hy : 0 ≤ y) :
    sprob M k (fun X => y ≤ |((X ∩ S).card : ℝ) - k * S.card / M.card|) ≤
      2 * Real.exp (-(2 * y ^ 2 / S.card)) := by
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [h]; simp only [Nat.cast_zero, div_zero, neg_zero, Real.exp_zero]
    linarith [sprob_le_one hk (fun X => y ≤ |((X ∩ S).card : ℝ) - k * (0 : ℕ) / M.card|),
      (by simp : (((0 : ℕ) : ℝ)) = 0)]
  have hs : (0 : ℝ) < S.card := by exact_mod_cast h
  set l : ℝ := 4 * y / S.card with hl
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hs.le
  have key : ∀ l' : ℝ, l' ^ 2 = l ^ 2 →
      sprob M k (fun X => l * y ≤ l' * (((X ∩ S).card : ℝ) - k * S.card / M.card)) ≤
        Real.exp (-(2 * y ^ 2 / S.card)) := by
    intro l' hl'
    refine (sprob_le_of_le (f := fun X => Real.exp (l' * (((X ∩ S).card : ℝ) -
      k * S.card / M.card))) (Real.exp_pos (l * y)) (fun _ _ _ => (Real.exp_pos _).le)
      fun X _ _ h => Real.exp_le_exp.2 h).trans ?_
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (smean_exp_inter l' S M hS k hk).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [hl', hl]; field_simp; ring
  have h1 := key l rfl
  have h2 := key (-l) (by ring)
  refine (sprob_mono (Q := fun X => l * y ≤ l * (((X ∩ S).card : ℝ) - k * S.card / M.card) ∨
    l * y ≤ -l * (((X ∩ S).card : ℝ) - k * S.card / M.card)) fun X _ _ h => ?_).trans
    ((sprob_or_le _ _ _).trans (by linarith))
  rcases le_abs.1 h with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h hl0)
  · right; rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left h hl0

end LastTools
