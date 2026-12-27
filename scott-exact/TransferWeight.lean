module

public import TransferSegment
public import TransferRank
public import PowerFloor

@[expose] public section

/-! A single rational endpoint estimate for a whole block of ranks.
Here N = r-1-j, k = j-1 and t bounds the odds (1-h)/h from above. -/
namespace TwoColours.Cells
open Reduced
namespace Quad

def lower (n k scale : ℕ) (t u : Fr) : Fr :=
  let x := t.mul u
  if x.le (Fr.nat n) then
    let a := (Fr.nat 1).sub (x.div (Fr.nat n))
    let b := (Fr.nat 1).add (u.div (Fr.nat n))
    (a.powFloor (n+k) scale).mul (b.powFloor (n-1) scale)
  else Fr.nat 0

noncomputable def move (N : ℕ) (h u : ℝ) := h - (1-h)/N*u

variable {n N : ℕ} {h : ℝ}

lemma weight_nn (m p : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ weight m p v := mul_nonneg (pow_nonneg hv _) (pow_nonneg (sub_nonneg.mpr hv') _)

lemma move_le (N : ℕ) (hh : h ≤ 1) {u : ℝ} (hu : 0 ≤ u) : move N h u ≤ h :=
  sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hh) (by positivity)) hu)

lemma lower_ok (hn : 1 ≤ n) (hne : n ≤ N) (k scale : ℕ)
    {t : Fr} (u : Fr) (hh : 0 < h) (hh' : h ≤ 1) (ht : (1-h)/h ≤ t.val)
    (hy : 0 ≤ move N h u.val) :
    weight (N+k) (N-1) h * (lower n k scale t u).val ≤
      weight (N+k) (N-1) (move N h u.val) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hne
  have hu := u.nn
  have hx := mul_nonneg t.nn hu
  have hq := sub_nonneg.mpr hh'
  simp only [lower,Fr.vle,Fr.vmul,Fr.vnat]
  split
  next hxn =>
    rw [Fr.vmul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (Fr.powFloor_le _ _ _) (Fr.powFloor_le _ _ _) (Fr.nn _)
        (pow_nonneg (Fr.nn _) _)) (weight_nn _ _ hh.le hh')).trans ?_
    simp only [Fr.vsub,Fr.vdiv,Fr.vnat,Fr.vmul,Fr.vadd,Nat.cast_one,
      max_eq_right (sub_nonneg.mpr ((div_le_one hn').mpr hxn))]
    refine (mul_le_mul_of_nonneg_left (transferWeight_mono hn hne k hx hxn hu)
      (weight_nn _ _ hh.le hh')).trans ?_
    unfold weight
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow]
    have ha := sub_nonneg.mpr ((div_le_one hN).mpr (hxn.trans hnN))
    have hb : h*(1-t.val*u.val/N) ≤ move N h u.val := by
      rw [div_le_iff₀ hh] at ht
      unfold move
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ht hu]
    have he : (1-h)*(1+u.val/N) = 1-move N h u.val := by unfold move; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _)
      (pow_nonneg (sub_nonneg.mpr ((move_le N hh' hu).trans hh')) _)
  next =>
    rw [Fr.vnat,Nat.cast_zero,mul_zero]
    exact weight_nn _ _ hy ((move_le N hh' hu).trans hh')

end Quad
end TwoColours.Cells
