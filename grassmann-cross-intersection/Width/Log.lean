module

public import Width.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Supporting lines and chords for the logarithm of the real Gaussian.
No differentiability lemmas are needed. -/
noncomputable section
open Finset Real FT
namespace Width
variable {q x y z : ℝ} {d : ℕ}

def slope (q : ℝ) (d : ℕ) (x : ℝ) :=
  ∑ i ∈ range d, q ^ (x-i) / (q ^ (x-i) - 1)

lemma slope_pos (hq : 1 < q) (hd : 0 < d) (hx : ↑d ≤ x) : 0 < slope q d x := by
  refine sum_pos ?_ (nonempty_range_iff.mpr hd.ne')
  intro i hi
  have hi' : (i:ℝ) < d := by exact_mod_cast mem_range.mp hi
  have h := one_lt_rpow hq (show 0 < x-i by linarith)
  exact div_pos (by linarith) (by linarith)

private lemma tangent_aux {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    log (a-1) - log (b-1) ≤ b/(b-1)*(log a - log b) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have ca := sub_pos.mpr ha
  have cb := sub_pos.mpr hb
  have h := log_le_sub_one_of_pos (div_pos (mul_pos ca pb) (mul_pos cb pa))
  rw [log_div (by positivity) (by positivity),log_mul ca.ne' pb.ne',
    log_mul cb.ne' pa.ne'] at h
  have g := log_le_sub_one_of_pos (div_pos pb pa)
  rw [log_div pb.ne' pa.ne'] at g
  have e : (a-1)*b/((b-1)*a) - 1 = (1-b/a)/(b-1) := by field_simp; ring
  rw [e,le_div_iff₀ cb] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ cb]
  linarith only [h,g]

lemma tangent (hq : 1 < q) (hx : ↑d ≤ x) (hy : ↑d ≤ y) :
    log (B q d x) - log (B q d y) ≤ slope q d y * ((x-y)*log q) := by
  have hp (w : ℝ) (h : ↑d ≤ w) (i : ℕ) (hi : i ∈ range d) : 1 < q ^ (w-i) := by
    have hi' : (i:ℝ) < d := by exact_mod_cast mem_range.mp hi
    exact one_lt_rpow hq (by linarith)
  have hb (w : ℝ) (h : ↑d ≤ w) :
      log (B q d w) = ∑ i ∈ range d, (log (q^(w-i)-1)-log (q-1)-log (qnum q (i+1))) := by
    unfold B bracket
    rw [log_prod]
    · refine sum_congr rfl fun i hi => ?_
      rw [log_div (div_pos (sub_pos.mpr (hp w h i hi)) (sub_pos.mpr hq)).ne'
        (qnum_pos hq (Nat.succ_pos i)).ne',
        log_div (sub_pos.mpr (hp w h i hi)).ne' (sub_pos.mpr hq).ne']
    · exact fun i hi => (div_pos (div_pos (sub_pos.mpr (hp w h i hi)) (sub_pos.mpr hq))
        (qnum_pos hq (Nat.succ_pos i))).ne'
  rw [hb x hx,hb y hy,← sum_sub_distrib,slope,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := tangent_aux (hp x hx i hi) (hp y hy i hi)
  rw [log_rpow (by linarith : 0 < q),log_rpow (by linarith : 0 < q),
    show (x-i)*log q - (y-i)*log q = (x-y)*log q by ring] at h
  linarith only [h]

lemma chord (hq : 1 < q) (hx : ↑d ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    (z-y)*log (B q d x) + (y-x)*log (B q d z) ≤ (z-x)*log (B q d y) := by
  have a := tangent hq hx (hx.trans hy)
  have b := tangent hq ((hx.trans hy).trans hz) (hx.trans hy)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hy)]

lemma chord_ratio (hq : 1 < q) (hx : ↑d ≤ x) (hy : x ≤ y) (hz : y ≤ z) (u : ℝ) :
    (z-y)*(log (B q d x)-u) + (y-x)*(log (B q d z)-u) ≤
    (z-x)*(log (B q d y)-u) := by linarith only [chord hq hx hy hz]

end Width
