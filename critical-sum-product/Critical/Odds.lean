module
public import Critical.Pooling
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real Finset
namespace Critical

variable {r : ℕ}

private theorem geom_complement {b q : Fin r → ℝ}
    (hb : ∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (sb : ∑ i, b i ≤ 1) (sq : ∑ i, q i ≤ 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin r) :
    ∑ j ∈ univ.erase i, (b j)^(1-s) * (q j)^s ≤ (1-b i)^(1-s) * (1-q i)^s := by
  have A := sub_pos.mpr (hb i).2
  have B := sub_pos.mpr (hq i).2
  have norm (x : Fin r → ℝ) (hx : 0 < 1-x i) (h : ∑ j, x j ≤ 1) :
      ∑ j ∈ univ.erase i, x j / (1-x i) ≤ 1 := by
    rw [← sum_div, div_le_iff₀ hx, one_mul]
    linarith [sum_erase_add _ x (mem_univ i)]
  have a := sub_nonneg.mpr hs.2
  apply (div_le_one (by positivity : 0 < (1-b i)^(1-s) * (1-q i)^s)).mp
  rw [sum_div]
  calc
    _ ≤ ∑ j ∈ univ.erase i, ((1-s)*(b j/(1-b i)) + s*(q j/(1-q i))) := by
      apply sum_le_sum
      intro j _
      rw [mul_div_mul_comm, ← Real.div_rpow (hb j).1.le A.le, ← Real.div_rpow (hq j).1.le B.le]
      exact geom_mean_le_arith_mean2_weighted a hs.1 (div_nonneg (hb j).1.le A.le)
        (div_nonneg (hq j).1.le B.le) (by ring)
    _ ≤ 1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (norm b A sb) a,
        mul_le_mul_of_nonneg_left (norm q B sq) hs.1]

/-- The log-odds constraint via normalized weighted geometric means.
Each geometric mean of complements dominates the sum over the other rows. -/
theorem logistic_sum_le_one {b q : Fin r → ℝ}
    (hb : ∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (sb : ∑ i, b i ≤ 1) (sq : ∑ i, q i ≤ 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, logistic ((1-s)*logOdds (b i) + s*logOdds (q i)) ≤ 1 := by
  let g := fun i => (b i)^(1-s) * (q i)^s
  have gp (i) : 0 < g i := mul_pos (rpow_pos_of_pos (hb i).1 _) (rpow_pos_of_pos (hq i).1 _)
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · simp
  have sp : 0 < ∑ i, g i := sum_pos (fun i _ => gp i) univ_nonempty
  calc
    _ ≤ ∑ i, g i / ∑ j, g j := by
      apply sum_le_sum
      intro i _
      let d := (1-b i)^(1-s) * (1-q i)^s
      have A := sub_pos.mpr (hb i).2
      have B := sub_pos.mpr (hq i).2
      have dp : 0 < d := by unfold d; positivity
      have le : ∑ j, g j ≤ d + g i := by
        rw [← sum_erase_add _ g (mem_univ i)]
        exact add_le_add_left (geom_complement hb hq sb sq hs i) _
      have e : exp ((1-s)*logOdds (b i) + s*logOdds (q i)) = g i / d := by
        unfold g d logOdds
        rw [mul_div_mul_comm, ← Real.div_rpow (hb i).1.le A.le,
          ← Real.div_rpow (hq i).1.le B.le, rpow_def_of_pos (div_pos (hb i).1 A),
          rpow_def_of_pos (div_pos (hq i).1 B), exp_add, mul_comm (1-s), mul_comm s]
      rw [logistic, e, div_le_div_iff₀ (by have := gp i; positivity) sp]
      have := mul_le_mul_of_nonneg_left le (gp i).le
      field_simp
      nlinarith
    _ = 1 := by rw [← sum_div, div_self sp.ne']

theorem pooled_sum_le {b q : Fin r → ℝ}
    (hb : ∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (sb : ∑ i, b i ≤ 1) (sq : ∑ i, q i ≤ 1) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, pooled (b i) (q i) h ≤ h := by
  let f := fun i (s : ℝ) => logistic ((1-s)*logOdds (b i)+s*logOdds (q i))
  have cont (i) : Continuous (f i) := by
    unfold f logistic
    apply Continuous.div <;> first | fun_prop | intro x; positivity
  unfold pooled
  rw [← intervalIntegral.integral_finsetSum (f := f) (fun i _ => (cont i).intervalIntegrable 0 h)]
  have cs : Continuous (fun s => ∑ i, f i s) := continuous_finsetSum _ (fun i _ => cont i)
  refine (intervalIntegral.integral_mono_on hh.1 (cs.intervalIntegrable 0 h)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 h)
    (fun s hs => logistic_sum_le_one hb hq sb sq ⟨hs.1, hs.2.trans hh.2⟩)).trans ?_
  simp

end Critical
