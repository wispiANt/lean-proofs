module

public import Lee.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Lee
open Finset Real Filter
open scoped Topology

variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {k d : ℕ}

omit [DecidableEq α] in
lemma mem_matchings {M : Finset (Finset α)} :
    M ∈ matchings H ↔ M ⊆ H ∧ (M : Set (Finset α)).Pairwise Disjoint := by
  classical
  simp [matchings]

omit [DecidableEq α] in
lemma Z_one : Z H 1 = (matchings H).card := by simp [Z]

omit [DecidableEq α] in
lemma Z_pos {z : ℝ} (hz : 0 < z) : 0 < Z H z := by
  apply sum_pos (fun i _ => pow_pos hz _)
  exact ⟨∅, mem_matchings.mpr (by simp)⟩

lemma uncovered (G : Regular V H k d) {M : Finset (Finset α)} (h : M ∈ matchings H) :
    ((V \ M.biUnion id).card : ℝ) = V.card - k * (M.card : ℝ) := by
  obtain ⟨hs, hp⟩ := mem_matchings.mp h
  have sub : M.biUnion id ⊆ V := biUnion_subset.mpr fun e he => G.edges e (hs he)
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
    card_biUnion (t := id) hp, sum_congr (f := fun u => (id u).card) rfl (g := fun _ => k)
      (fun e he => G.uniform e (hs he))]
  simp [mul_comm]

/-- The tangent bound for exp, summed over the finite matching space. -/
lemma tilt (G : Regular V H k d) (t : ℝ) :
    t * mean V H ≤ t * V.card + log (Z H (exp (-(k : ℝ) * t))) - log (Z H 1) := by
  let a := t * (V.card : ℝ) - t * mean V H
  have hc : 0 < ((matchings H).card : ℝ) := by rw [← Z_one]; exact Z_pos one_pos
  have h : ((matchings H).card : ℝ) ≤ exp a * Z H (exp (-(k : ℝ) * t)) := by
    unfold Z
    rw [mul_sum]
    calc
      _ = ∑ M ∈ matchings H, (t * ((V \ M.biUnion id).card : ℝ) - t * mean V H + 1) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
        unfold mean
        field_simp
        ring
      _ ≤ _ := sum_le_sum fun M hM => by
        rw [← exp_nat_mul, ← exp_add, uncovered G hM]
        convert add_one_le_exp (t * ((V.card : ℝ) - k * (M.card : ℝ)) - t * mean V H) using 2
        unfold a
        ring
  have hl := log_le_log hc h
  rw [log_mul (exp_pos _).ne' (Z_pos (exp_pos _)).ne', log_exp] at hl
  rw [Z_one]
  unfold a at hl
  linarith

lemma pressure_tilt (hk : 0 < k) (hd : 0 < d) (t : ℝ) :
    pressure k d (exp (-(k : ℝ) * t)) =
      pressure k d 1 - t + scale k d * (exp t - 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold pressure scale
  rw [one_mul, log_mul (exp_pos _).ne' hd'.ne', log_exp, Real.mul_rpow (exp_pos _).le hd'.le,
    ← Real.exp_mul, show -(k : ℝ) * t * (-1 / k) = t by field_simp]
  field_simp
  ring

lemma error_ratio_limit (hk : 3 ≤ k) :
    Tendsto (fun d : ℕ => error k d / scale k d) atTop (𝓝 0) := by
  by_cases he : k = 3
  · subst k
    have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero
    refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Function.comp_apply, error, scale, ite_true, Real.rpow_two]
    rw [mul_comm, mul_div_assoc, ← Real.rpow_sub hd']
    norm_num
    rw [Real.rpow_neg hd'.le, div_eq_mul_inv]
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : 0 < 1 / ((k : ℝ) - 1) - 1 / k :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))
    refine ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Function.comp_apply, error, scale, he, ite_false]
    rw [← Real.rpow_sub hd']
    congr 1
    ring

lemma scale_pos (k : ℕ) (hd : 0 < d) : 0 < scale k d :=
  Real.rpow_pos_of_pos (by exact_mod_cast hd) _

lemma error_pos (k : ℕ) (hd : 1 < d) : 0 < error k d := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hl := log_pos hd'
  unfold error
  split <;> positivity

lemma deviation (G : Regular V H k d) (hk : 0 < k) (hd : 0 < d) {C : ℝ}
    (h : ∀ z ∈ Set.Icc (1/2 : ℝ) 2, |log (Z H z) - V.card * pressure k d z| ≤
      C * V.card * error k d)
    {t : ℝ} (ht : |t| ≤ 1) (hz : exp (-(k : ℝ) * t) ∈ Set.Icc (1/2 : ℝ) 2) :
    t * (mean V H - V.card * scale k d) ≤
      V.card * scale k d * t ^ 2 + 2 * C * V.card * error k d := by
  have h₁ := (abs_le.mp (h 1 (by constructor <;> norm_num))).1
  have h₂ := (abs_le.mp (h _ hz)).2
  rw [pressure_tilt hk hd] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp (abs_exp_sub_one_sub_id_le ht)).2
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) (scale_pos k hd).le)
  linarith only [tilt G t, h₁, h₂, h₃]

theorem quantitative_of_count (hk : 3 ≤ k) (hc : CountBound k (1/2) 2) :
    VacancyBound k := by
  obtain ⟨C, hC, h⟩ := hc
  let u := fun d => √(error k d / scale k d)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (error_ratio_limit hk).sqrt
  have hz : ∀ᶠ t : ℝ in 𝓝 0, exp (-(k : ℝ) * t) ∈ Set.Icc (1/2 : ℝ) 2 := by
    have hf : Continuous (fun t : ℝ => exp (-(k : ℝ) * t)) := by fun_prop
    exact hf.continuousAt.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  have hn : Tendsto (fun d => -u d) atTop (𝓝 0) := by simpa using hu.neg
  filter_upwards [h, eventually_gt_atTop 1, hu.eventually hz, hn.eventually hz,
    hu.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with d hd hd1 hp hm hu1
  intro α inst V H G
  have hs := scale_pos k (show 0 < d by omega)
  have he := error_pos k hd1
  have hp' : 0 < u d := Real.sqrt_pos.mpr (div_pos he hs)
  have hsq : scale k d * u d ^ 2 = error k d := by
    rw [show u d ^ 2 = _ from Real.sq_sqrt (div_pos he hs).le, mul_div_cancel₀ _ hs.ne']
  have ht : |u d| ≤ 1 := by rw [abs_of_pos hp']; exact le_of_lt hu1
  have aux := deviation (t := u d) G (by omega) (by omega) (hd V H G)
  have h₁ := aux ht hp
  have h₂ := deviation G (by omega) (by omega) (hd V H G) (by rwa [abs_neg] : |-u d| ≤ 1) hm
  apply le_of_mul_le_mul_left _ hp'
  have ha := abs_mul (u d) (mean V H - V.card * scale k d)
  rw [abs_of_pos hp'] at ha
  rw [← ha]
  apply abs_le.mpr
  constructor <;> unfold u at * <;> linarith only [h₁, h₂, congrArg (fun x : ℝ => (2*C) * V.card * x) hsq]

theorem asymptotic_of_quantitative (hk : 3 ≤ k) (hq : VacancyBound k) : Question92 k := by
  obtain ⟨C, _, h⟩ := hq
  intro ε hε
  have ht : Tendsto (fun d => C * √(error k d / scale k d)) atTop (𝓝 0) := by
    simpa using ((error_ratio_limit hk).sqrt.const_mul C)
  filter_upwards [h, ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with d hd he hd0
  intro α inst V H G
  exact (hd V H G).trans (mul_le_mul_of_nonneg_right (le_of_lt he)
    (mul_nonneg (Nat.cast_nonneg _) (scale_pos k hd0).le))

end Lee
