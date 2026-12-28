module

public import FixedProof.Scores.SplitC

@[expose] public section

/-! The sizes of the rows give the conditional mean and variance of the next row. -/

namespace Last.Comp
open Last.Sc

set_option maxHeartbeats 1000000 in
/-- both sides `u`, a prefix of `k` and a next row of `p` labels, for `t` rows left -/
theorem share_gen {r t u k p : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) (htr : t ≤ r) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / (8 * r)) (hu : 1 ≤ e * u)
    (h1 : |((u : ℝ) - k) - t * u / r| ≤ e * u) (h2 : |(p : ℝ) - u / r| ≤ e * u) :
    Share u k p (1 / t) (((t : ℝ) - 1) / (t * r)) (16 * r * e) r := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have t2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have tr : (t : ℝ) ≤ r := by exact_mod_cast htr
  have u0 : (0 : ℝ) < u := by
    by_contra h; have : (u : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this] at hu; linarith
  have r0 : (0 : ℝ) < r := by linarith
  have t0 : (0 : ℝ) < t := by linarith
  set w := (u : ℝ) / r with hw
  have w0 : 0 < w := by positivity
  have uw : (u : ℝ) = r * w := by rw [hw]; field_simp
  have eu : e * u ≤ w / 8 := by
    calc e * u ≤ 1 / (8 * r) * u := by gcongr
      _ = w / 8 := by rw [hw]; field_simp
  rw [show (t : ℝ) * u / r = t * w by rw [hw]; ring] at h1
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  set v := (u : ℝ) - k with hv
  have w1 : 8 ≤ w := by linarith
  have v1 : 15 / 8 * w ≤ v := by nlinarith
  have v2 : v / 2 ≤ v - 1 := by linarith
  have v0 : 0 < v := by linarith
  have ku : k < u := by
    have : (k : ℝ) < u := by linarith
    exact_mod_cast this
  have cv : ((u - k : ℕ) : ℝ) = v := by rw [Nat.cast_sub ku.le]
  have pv : (p : ℝ) ≤ v := by linarith
  have p0 : (0 : ℝ) ≤ p := by positivity
  set f := (p : ℝ) / v with hf
  have pf : (p : ℝ) = f * v := by rw [hf]; field_simp
  have f0 : 0 ≤ f := by positivity
  have f1 : f ≤ 1 := by rw [hf, div_le_one v0]; exact pv
  have euw : e * u / v ≤ r * e := by
    rw [div_le_iff₀ v0]
    have : (u : ℝ) ≤ r * v := by rw [uw]; exact mul_le_mul_of_nonneg_left (by linarith) r0.le
    nlinarith
  have m1 : |f - 1 / t| ≤ 2 * r * e := by
    have e1 : f - 1 / t = ((p - w) - (v - t * w) / t) / v := by rw [hf]; field_simp; ring
    rw [e1, abs_div, abs_of_pos v0, div_le_iff₀ v0]
    have g1 : |(v - t * w) / t| ≤ e * u := by
      rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]
      nlinarith [mul_nonneg he0 u0.le]
    have g2 := (abs_sub (p - w) ((v - t * w) / t)).trans (add_le_add h2 g1)
    rw [div_le_iff₀ v0] at euw
    linarith
  refine ⟨ku, ?_, ?_, ?_, ?_⟩
  · have : (p : ℝ) ≤ ((u - k : ℕ) : ℝ) := by rw [cv]; exact pv
    exact_mod_cast this
  · rw [cv]; refine m1.trans ?_; have := mul_nonneg r0.le he0; linarith
  · rw [cv]
    have e1 : (p : ℝ) * (v - p) / (v * (v - 1)) * (v / u) = f * (1 - f) * (v / u) * (v / (v - 1)) := by
      have : v - 1 ≠ 0 := by linarith
      rw [pf]; field_simp
    rw [e1]
    have x0 : 0 ≤ f * (1 - f) := mul_nonneg f0 (by linarith)
    have x1 : f * (1 - f) ≤ 1 := _root_.mul_le_one₀ f1 (by linarith) (by linarith)
    have y0 : 0 ≤ v / u := by positivity
    have y1 : v / u ≤ 1 := by rw [div_le_one u0]; have : (0 : ℝ) ≤ k := by positivity
                              linarith
    have y2 : |v / u - t / r| ≤ e := by
      rw [show v / u - (t : ℝ) / r = (v - t * w) / u by rw [uw]; field_simp, abs_div, abs_of_pos u0, div_le_iff₀ u0]; exact h1
    have vn : v - 1 ≠ 0 := by linarith
    have z1 : v / (v - 1) - 1 = 1 / (v - 1) := by rw [div_sub_one vn]; congr 1; ring
    have z2 : 1 / (v - 1) ≤ 2 * r * e := by
      rw [div_le_iff₀ (by linarith)]
      have : (u : ℝ) ≤ 2 * r * (v - 1) := by rw [uw]; nlinarith
      nlinarith [mul_nonneg he0 (show (0 : ℝ) ≤ 2 * r * (v - 1) - u by linarith)]
    have z0 : 0 ≤ 1 / (v - 1) := by have : 0 < v - 1 := by linarith
                                    positivity
    have g1 : |f * (1 - f) - 1 / t * (1 - 1 / t)| ≤ 2 * r * e := by
      have t1 : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one t0]; linarith
      have t1' : 0 ≤ 1 / (t : ℝ) := by positivity
      rw [show f * (1 - f) - 1 / t * (1 - 1 / t) = (f - 1 / t) * (1 - f - 1 / t) by ring, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans m1
      rw [abs_le]; constructor <;> linarith
    have e2 : f * (1 - f) * (v / u) * (v / (v - 1)) - (t - 1) / (t * r) =
        f * (1 - f) * (v / u) * (1 / (v - 1)) + ((f * (1 - f) - 1 / t * (1 - 1 / t)) * (v / u) + 1 / t * (1 - 1 / t) * (v / u - t / r)) := by
      have q : (1 : ℝ) / t * (1 - 1 / t) * (t / r) = (t - 1) / (t * r) := by field_simp
      linear_combination f * (1 - f) * (v / u) * z1 + q
    have h3 : |1 / (t : ℝ) * (1 - 1 / t)| ≤ 1 := by
      have t1 : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one t0]; linarith
      have t1' : 0 ≤ 1 / (t : ℝ) := by positivity
      rw [abs_of_nonneg (mul_nonneg t1' (by linarith))]; exact mul_le_one₀ t1 (by linarith) (by linarith)
    rw [e2]
    refine (abs_add_le _ _).trans (((add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_))).trans (?_ : 2 * r * e + (2 * r * e + e) ≤ _)))
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left z0 (mul_le_one₀ x1 y0 y1)).trans z2
    · rw [abs_mul, abs_of_nonneg y0]; exact (mul_le_of_le_one_right (abs_nonneg _) y1).trans g1
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans y2
    · have : e ≤ r * e := le_mul_of_one_le_left he0 (by linarith)
      linarith
  · rw [cv, uw]; exact mul_le_mul_of_nonneg_left (by linarith) r0.le

end Last.Comp
