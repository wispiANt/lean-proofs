module
public import AsymmetricCovering.Variance
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace AsymmetricCovering
open Finset Filter Topology

private noncomputable def volume (R : ℕ) (a t : ℝ) : ℝ :=
  ∑ j ∈ range (R+1), a^j / j.factorial * t^(R-j)

private theorem volume_zero (R : ℕ) (a : ℝ) :
    volume R a 0 = a^R / R.factorial := by
  unfold volume
  rw [sum_eq_single_of_mem R (mem_range.mpr (by omega))]
  · simp
  intro j hj hjr
  have : j < R+1 := mem_range.mp hj
  rw [zero_pow (by omega : R-j ≠ 0), mul_zero]

private theorem volume_majorant (n R w : ℕ) (hn : 0 < (n : ℝ)) (a : ℝ)
    (hw : (w : ℝ) + R ≤ a * n) :
    (∑ j ∈ range (R+1), ((w+R).choose j : ℝ)) ≤
      (n : ℝ)^R * volume R a (1/n) := by
  unfold volume
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ R := Nat.le_of_lt_succ (mem_range.mp hj)
  calc
    _ ≤ ((w+R : ℕ) : ℝ)^j / j.factorial := Nat.choose_le_pow_div j (w+R)
    _ ≤ (a*n)^j / j.factorial := by
      push_cast
      gcongr
    _ = _ := by
      conv_rhs => lhs; rw [← Nat.add_sub_of_le hj', pow_add]
      rw [mul_pow, div_pow, one_pow]
      field_simp

private theorem normalize (n R w : ℕ) (hn : 0 < (n : ℝ)) (e a : ℝ) (he : 0 < e)
    (hw : (n : ℝ) + e*n ≤ 2*w) (hw' : (w : ℝ) + R ≤ a*n) :
    1 ≤ ((n : ℝ)^R * D n R / 2^n) * volume R a (1/n) + (1/n)/e^2 := by
  have h := lower_with_tail n R w (e*n) (by positivity) hw
  have hv := volume_majorant n R w hn a hw'
  have h' := h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (show 0 ≤ (D n R : ℝ) by positivity)) (sq_nonneg (e*n))) _)
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^n * (e*n)^2 by positivity)
  rw [one_mul]
  apply h'.trans
  apply le_of_eq
  field_simp

/-- Every real constant below the proposed limit is eventually a strict
lower bound. This holds along all lengths. -/
theorem eventually_lower (R : ℕ) (c : ℝ) (hc : c < 2^R * R.factorial) :
    ∀ᶠ n : ℕ in atTop, c < (n : ℝ)^R * D n R / 2^n := by
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have h0 : c * ((1/2 : ℝ)^R / R.factorial) < 1 := by
    rw [div_pow, one_pow, ← div_mul_eq_div_div, ← mul_div_assoc, mul_one,
      div_lt_iff₀ (by positivity), one_mul]
    exact hc
  have hlim : Tendsto (fun e : ℝ => c * ((1/2 + 2*e)^R / R.factorial))
      (𝓝[>] 0) (𝓝 (c * ((1/2 : ℝ)^R / R.factorial))) := by
    have ht : Tendsto (fun e : ℝ => 1/2 + 2*e) (𝓝[>] 0) (𝓝 (1/2)) := by
      simpa using ((tendsto_const_nhds (x := (1/2 : ℝ))).add
        (tendsto_const_nhds (x := (2 : ℝ)) |>.mul
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0:ℝ))))))
    exact tendsto_const_nhds.mul ((ht.pow R).div_const _)
  obtain ⟨e,hsmall,he⟩ := ((hlim.eventually_lt_const h0).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))).exists
  change 0 < e at he
  let a := (1/2 : ℝ) + 2*e
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hv : Tendsto (fun n : ℕ => volume R a (1/n)) atTop (𝓝 (volume R a 0)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (ht.pow _)
  have hlt : ∀ᶠ n : ℕ in atTop, c * volume R a (1/n) + (1/n)/e^2 < 1 := by
    apply ((tendsto_const_nhds (x := c) |>.mul hv).add (ht.div_const (e^2))).eventually_lt_const
    rw [volume_zero, zero_div, add_zero]
    exact hsmall
  filter_upwards [hlt, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (((R:ℝ)+1)/e))]
    with n hlt' hn hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let w := ⌈(1/2 + e) * (n : ℝ)⌉₊
  have hw : (n : ℝ) + e*n ≤ 2*w := by
    have h : (1/2 + e) * (n : ℝ) ≤ w := Nat.le_ceil _
    linarith [mul_pos he hn0]
  have hw' : (w : ℝ) + R ≤ a*n := by
    have h : (w : ℝ) < (1/2 + e) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (div_lt_iff₀ he).mp hn'
    unfold a
    linarith
  have h := normalize n R w hn0 e a he hw hw'
  have hnn : 0 ≤ volume R a (1/n) := by
    unfold volume a
    exact sum_nonneg fun i _ => by positivity
  by_contra! hc'
  exact hlt'.not_ge (h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hc' hnn) _))

end AsymmetricCovering
