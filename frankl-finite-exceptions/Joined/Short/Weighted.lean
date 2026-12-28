module

public import Joined.Short.ChainMax
public import Joined.Short.Payment

@[expose] public section

/-! Lemma 30.1(c) on the good event, in finite form. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters}

/-- The facts at one index used in §30. `Ω` bounds all offsets, `M` and `L`
delimit the clip, `C`, `c`, `E` are the constants of the score, the rank
weights and the discrepancy bound (20.1). -/
structure RecoveryFacts (b : Split a) (q : PrecisionScore a.n) (D : Family a.n)
    (M L : ℕ) (Ω C c E : ℝ) : Prop where
  hm : b.m ≤ a.n
  hK : b.K ≤ a.d
  score : ScoreFacts b q C
  one_le : 1 ≤ C
  hc : 0 < c
  hE : 0 < E
  shifted : Shifted D
  feasible : ∀ j : ℤ, |(j : ℝ)| ≤ Ω → Feasible b j
  atoms : ∀ j : ℤ, |(j : ℝ)| ≤ Ω →
    c * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) / b.P ≤ b.W j
  room : ∀ W : ℕ, (W : ℝ) ≤ Ω → 2 ≤ b.K - W ∧ 2 ≤ b.g - W ∧
    (b.K + W) + (b.K + W) ≤ b.m ∧ (b.g + W) + (b.g + W) ≤ b.N
  clip_M : (M : ℝ) ≤ Ω
  clip_L : L ≤ M
  star : 1 ≤ b.cStar ∧ b.cStar ≤ 6
  paid : expectation (slice a.n a.d) (discrepancy b q D 1) ≤ E * (q.budget b / b.P)
  budget : 1 ≤ q.budget b
  large : b.P ^ (3/5 : ℝ) + C + 3 ≤ b.P / 100
  long : 10 * b.P ≤ L
  wide : (L : ℝ) + 4 * (b.P + 1) ≤ Ω

/-- The event outside which the cutoff is close to the central score. -/
def Good (b : Split a) (q : PrecisionScore a.n) (M L : ℕ) (o : ChainOrders b) : Prop :=
  ScoreClose q M L (b.P ^ (3/5 : ℝ)) o ∧ |centralScore q o| ≤ (L : ℝ) / 4

variable {b : Split a} {q : PrecisionScore a.n} {D : Family a.n} {M L : ℕ} {Ω C c E : ℝ}

namespace RecoveryFacts

theorem P_pos (h : RecoveryFacts b q D M L Ω C c E) : 0 < b.P := by
  have h₁ := h.large
  have h₂ : 0 ≤ b.P ^ (3/5 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h₃ := h.one_le
  linarith

theorem P_large (h : RecoveryFacts b q D M L Ω C c E) : 400 ≤ b.P := by
  have h₁ := h.large
  have h₂ : 0 ≤ b.P ^ (3/5 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h₃ := h.one_le
  linarith

theorem feasible_clip (h : RecoveryFacts b q D M L Ω C c E) (j : ℤ) (h₁ : -(M : ℤ) ≤ j)
    (h₂ : j ≤ L) : Feasible b j := by
  refine h.feasible j (le_trans ?_ h.clip_M)
  have h₃ := h.clip_L
  rw [abs_le]
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂.trans (by exact_mod_cast h₃)

/-- On the good event the cutoff is within `P / 10` of the predicted value. -/
theorem gap_le (h : RecoveryFacts b q D M L Ω C c E) {hi lo : ℝ} (hh : 0 ≤ hi)
    (hh' : hi ≤ b.P / 20) (hl : 0 ≤ lo) (hl' : lo ≤ hi) {o : ChainOrders b}
    (ho : Good b q M L o) :
    -(M : ℝ) < centre q o ∧ centre q o ≤ L ∧
      cutoffGap q D hi lo M L o ≤ hi + b.P ^ (3/5 : ℝ) + 1 := by
  have hP := h.P_pos
  have hR : 0 ≤ b.P ^ (3/5 : ℝ) := Real.rpow_nonneg hP.le _
  have hint := abs_le.mp h.score.intercept
  have hz := abs_le.mp ho.2
  have hlong := h.long
  have hlarge := h.large
  have hone := h.one_le
  have hLM : (L : ℝ) ≤ M := by exact_mod_cast h.clip_L
  have h₁ : -(M : ℝ) < centre q o := by unfold centre; linarith
  have h₂ : centre q o ≤ L := by unfold centre; linarith
  have lower := modifiedCutoff_lower (hi := hi) (lo := lo) h.hm h.shifted h.score.step
    h.feasible_clip ho.1 (by change centre q o - hi - _ ≤ _; linarith)
  have upper := modifiedCutoff_upper (hi := hi) (lo := lo) h.hm h.shifted h.score.step
    h.feasible_clip (by linarith) ho.1 (by change _ ≤ centre q o + lo + _; linarith)
  change centre q o - hi - _ - 1 ≤ _ at lower
  change _ ≤ centre q o + lo + _ at upper
  refine ⟨h₁, h₂, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end RecoveryFacts

/-- The weight `φ(x) exp (-A |x|)` at the central score. -/
noncomputable def centralWeight (b : Split a) (q : PrecisionScore a.n) (A : ℝ)
    (o : ChainOrders b) : ℝ :=
  Real.exp (-(b.cStar * (centralScore q o / b.P)^2 / (1 + 1)) - A * |centralScore q o / b.P|)

theorem centralWeight_eq (b : Split a) (q : PrecisionScore a.n) (A : ℝ) (o : ChainOrders b) :
    centralWeight b q A o = Real.exp (-(b.cStar * (centralScore q o / b.P)^2 / 2) -
      A * |centralScore q o / b.P|) := by
  unfold centralWeight
  norm_num

/-- Summing a nonnegative function over disjoint ranks. -/
theorem sum_rank_expectation_le (b : Split a) (J : Finset ℤ) (f : Row a.n → ℝ)
    (hf : ∀ X, 0 ≤ f X) :
    ∑ j ∈ J, b.W j * expectation (b.rank j) f ≤ expectation (slice a.n a.d) f := by
  classical
  have h (j : ℤ) : b.W j * expectation (b.rank j) f =
      (∑ X ∈ b.rank j, f X) / (slice a.n a.d).card := by
    unfold Split.W expectation
    by_cases hc : ((b.rank j).card : ℝ) = 0
    · have : b.rank j = ∅ := card_eq_zero.mp (by exact_mod_cast hc)
      simp [this]
    · field_simp
  simp only [h]
  rw [← sum_div]
  unfold expectation
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun X _ _ => hf X
    intro X hX
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hX
    exact (mem_filter.mp hj).1
  · intro i _ j _ hij
    refine disjoint_left.mpr fun X h₁ h₂ => hij ?_
    exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2

/-- The weight at the centre is dominated by the rank weights nearby. -/
theorem centralWeight_le_atom (h : RecoveryFacts b q D M L Ω C c E) {A : ℝ} (hA : 6 ≤ A)
    (o : ChainOrders b) {j : ℤ} (hj : |(j : ℝ)| ≤ Ω)
    (hjz : |(j : ℝ) - centralScore q o| ≤ b.P) :
    centralWeight b q A o ≤ Real.exp 3 / c * (b.P * b.W j) := by
  have hP := h.P_pos
  have hat := h.atoms j hj
  let x := centralScore q o / b.P
  let y := (j : ℝ) / b.P
  have hxy : |y| ≤ |x| + 1 := by
    have h₁ : |y - x| ≤ 1 := by
      dsimp only [x, y]
      rw [← sub_div, abs_div, abs_of_pos hP]
      exact (div_le_one hP).mpr hjz
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have hsq : y^2 ≤ (|x| + 1)^2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  have hexp : -(b.cStar * x^2 / 2) - A * |x| ≤ 3 + -(b.cStar * (j : ℝ)^2 / (2 * b.P^2)) := by
    have e : b.cStar * (j : ℝ)^2 / (2 * b.P^2) = b.cStar * y^2 / 2 := by
      dsimp only [y]; field_simp
    rw [e]
    have h₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ b.cStar by linarith [h.star.1])
    have h₂ : (|x| + 1)^2 = x^2 + 2 * |x| + 1 := by rw [← sq_abs x]; ring
    rw [h₂] at h₁
    have h₃ := mul_le_mul_of_nonneg_right (h.star.2.trans hA) (abs_nonneg x)
    nlinarith [h.star.2]
  rw [centralWeight_eq]
  calc
    _ ≤ Real.exp (3 + -(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) := Real.exp_le_exp.mpr hexp
    _ = Real.exp 3 / c * (b.P *
        (c * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) / b.P)) := by
      rw [Real.exp_add]
      have := h.hc
      field_simp
    _ ≤ _ := by
      have := h.hc
      gcongr

open Classical in
/-- The part of the gap paid by discrepancies, weighted and averaged. -/
theorem weighted_discrepancy (h : RecoveryFacts b q D M L Ω C c E) {A hi lo : ℝ} (hA : 6 ≤ A)
    (hh : 0 ≤ hi) (hh' : hi ≤ b.P / 20) (hl : 0 ≤ lo) (hl' : lo ≤ hi) :
    expectation (univ : Finset (ChainOrders b)) (fun o => if Good b q M L o then
      centralWeight b q A o * (b.P * ∑ j ∈ paidRanks q D hi lo M L o,
        discrepancy b q D 1 ((chainOfOrders o).row j)) else 0) ≤
      Real.exp 3 / c * E * (b.P * q.budget b) := by
  have hP := h.P_pos
  have hc := h.hc
  let I := Icc (-(M : ℤ)) L
  let κ := Real.exp 3 / c * b.P^2
  have hκ : 0 ≤ κ := by positivity
  have hd (X) : 0 ≤ discrepancy b q D 1 X := discrepancy_nonneg _ _ _ _
  have hW (j : ℤ) : 0 ≤ b.W j := by unfold Split.W; positivity
  have hIΩ (j : ℤ) (hj : j ∈ I) : |(j : ℝ)| ≤ Ω := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    refine le_trans (abs_le.mpr ⟨by exact_mod_cast h₁, ?_⟩) h.clip_M
    exact_mod_cast h₂.trans (by exact_mod_cast h.clip_L)
  have hpt (o : ChainOrders b) : (if Good b q M L o then
      centralWeight b q A o * (b.P * ∑ j ∈ paidRanks q D hi lo M L o,
        discrepancy b q D 1 ((chainOfOrders o).row j)) else 0) ≤
      ∑ j ∈ I, κ * b.W j * discrepancy b q D 1 ((chainOfOrders o).row j) := by
    split_ifs with ho
    · rw [mul_sum, mul_sum]
      refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun j _ _ => mul_nonneg (mul_nonneg hκ (hW j)) (hd _))
      obtain ⟨hjI, hjG⟩ := mem_filter.mp hj
      have hg := (h.gap_le (hi := hi) (lo := lo) hh hh' hl hl' ho).2.2
      have hlarge := h.large
      have hint := abs_le.mp h.score.intercept
      have hjz : |(j : ℝ) - centralScore q o| ≤ b.P := by
        have h₁ := abs_le.mp (hjG.trans hg)
        unfold centre at h₁
        rw [abs_le]
        constructor <;> linarith [h₁.1, h₁.2, hint.1, hint.2]
      have h₁ := centralWeight_le_atom h hA o (hIΩ j hjI) hjz
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hP.le (hd ((chainOfOrders o).row j)))
      refine h₂.trans (le_of_eq ?_)
      dsimp only [κ]; ring
    · exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg hκ (hW j)) (hd _)
  calc
    _ ≤ expectation (univ : Finset (ChainOrders b)) (fun o =>
        ∑ j ∈ I, κ * b.W j * discrepancy b q D 1 ((chainOfOrders o).row j)) :=
      div_le_div_of_nonneg_right (sum_le_sum fun o _ => hpt o) (Nat.cast_nonneg _)
    _ = κ * ∑ j ∈ I, b.W j * expectation (b.rank j) (discrepancy b q D 1) := by
      unfold expectation
      rw [sum_comm, sum_div, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hlaw := chain_rank_law h.hm h.hK (h.feasible j (hIΩ j hj)) (discrepancy b q D 1)
      unfold expectation at hlaw
      rw [← hlaw, ← mul_sum]
      ring
    _ ≤ κ * (E * (q.budget b / b.P)) := mul_le_mul_of_nonneg_left
      ((sum_rank_expectation_le b I _ hd).trans h.paid) hκ
    _ = _ := by dsimp only [κ]; field_simp

end WindowShort
