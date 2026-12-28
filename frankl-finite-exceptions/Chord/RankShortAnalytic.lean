module

public import Chord.RankGapInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Elementary upper bounds for the adjacent-rank integrand at short spacings. -/

open Set

namespace Chord

theorem log_one_sub_le_quadratic {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    Real.log (1-z) ≤ -z-z^2/2 := by
  let F (t : ℝ) := -t-t^2/2-Real.log (1-t)
  have hD (t : ℝ) (ht : t < 1) :
      HasDerivAt F (-1-t+1/(1-t)) t := by
    have hh := (((hasDerivAt_id t).neg.sub
      (((hasDerivAt_id t).pow 2).div_const 2)).sub
      (((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr ht).ne'))
    convert hh using 1
    · rfl
    · norm_num [id_eq]
      ring
  have hm : MonotoneOn F (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun t ht => (hD t ht.2).continuousAt.continuousWithinAt
    · exact fun t ht => (hD t (interior_subset ht).2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hD t ht'.2).deriv]
      have he : -1-t+1/(1-t) = 1/(1-t)-(1+t) := by ring
      rw [he, sub_nonneg]
      apply (le_div_iff₀ (sub_pos.mpr ht'.2)).mpr
      nlinarith only [sq_nonneg t]
  have h := hm (show (0 : ℝ) ∈ Ico 0 1 by norm_num) hz hz.1
  simp [F] at h
  linarith only [h]

theorem exp_neg_le_quadratic {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1-z+z^2/2 := by
  let F (t : ℝ) := 1-t+t^2/2-Real.exp (-t)
  have hD (t : ℝ) : HasDerivAt F (-1+t+Real.exp (-t)) t := by
    have hh := ((((hasDerivAt_id t).const_sub 1).add
      (((hasDerivAt_id t).pow 2).div_const 2)).sub ((hasDerivAt_id t).neg.exp))
    convert hh using 1
    · rfl
    · norm_num [id_eq]
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hD t).deriv]
      linarith only [Real.add_one_le_exp (-t)]
  have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show z ∈ Ici 0 from hz) hz
  simp [F] at h
  linarith only [h]

theorem exp_le_quadratic_at_one_fifth {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/5)) :
    Real.exp z ≤ 1+z+(11/20)*z^2 := by
  have h := Real.exp_bound' hz.1 (hz.2.trans (by norm_num)) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  have h₁ := mul_le_mul_of_nonneg_right hz.2 (sq_nonneg z)
  nlinarith only [h, h₁, sq_nonneg z]

theorem rankIntegrand_le_short_exponential {n m : ℕ} (hn : 0 < n) (hm : 5 ≤ m)
    {q t : ℝ} (hq : q ∈ Icc (-1) 0) (ht : t ∈ Icc 0 1) :
    rankIntegrand n m q t ≤
      Real.exp (t/(m : ℝ)-((m : ℝ)-1)*t^2/(2*(m : ℝ)^2)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hnq : 0 < (n : ℝ)-q := sub_pos.mpr (hq.2.trans_lt hn')
  have hmq : 0 < (m : ℝ)+q := by linarith only [hm', hq.1]
  let a := t/((n : ℝ)-q)
  let b := t/((m : ℝ)+q)
  have ha : 0 ≤ a := div_nonneg ht.1 hnq.le
  have hb : b ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hmq.le,(div_lt_one hmq).mpr (by linarith only [ht.2,hm',hq.1])⟩
  have hb' : t/(m : ℝ) ≤ b := div_le_div_of_nonneg_left ht.1 hmq
    (by linarith only [hq.2])
  have hA : (n : ℝ)*Real.log (1+a) ≤ t := by
    have hl : Real.log (1+a) ≤ a := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1+a by positivity)
      linarith only [hh]
    refine (mul_le_mul_of_nonneg_left hl hn'.le).trans ?_
    dsimp [a]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hnq).mpr
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hq.2]
  have hB : ((m : ℝ)-1)*Real.log (1-b) ≤
      ((m : ℝ)-1)*(-t/(m : ℝ)-(t/(m : ℝ))^2/2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hm'])
    apply (log_one_sub_le_quadratic hb).trans
    have hb₀ : 0 ≤ t/(m : ℝ) := div_nonneg ht.1 (by linarith only [hm'])
    have hs := pow_le_pow_left₀ hb₀ hb' 2
    rw [neg_div]
    linarith only [hb',hs]
  unfold rankIntegrand
  change (1+a)^n*(1-b)^(m-1) ≤ _
  rw [← Real.exp_log (show 0 < 1+a by positivity), ← Real.exp_log (sub_pos.mpr hb.2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  apply Real.exp_le_exp.mpr
  have hm₀ : (m : ℝ) ≠ 0 := by linarith only [hm']
  calc
    _ ≤ t+((m : ℝ)-1)*(-t/(m : ℝ)-(t/(m : ℝ))^2/2) := add_le_add hA hB
    _ = _ := by field_simp [hm₀]; ring

end Chord
