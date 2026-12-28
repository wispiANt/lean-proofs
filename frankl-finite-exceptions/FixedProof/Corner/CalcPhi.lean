module

public import FixedProof.Corner.CalcGb

@[expose] public section

/-! The logarithmic derivatives `f0 … f3` of the layer weight for proportions near `q`. -/
open Finset
namespace Corner

theorem one_arg {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ M w u p g : ℝ, 1 ≤ w → c * w ≤ M → c ≤ p → |u / M - p| ≤ g →
    g ≤ c / 2 → 1 / w ≤ g → 0 < u ∧ |Sk 2 u - 1 / M / p| ≤ K * (g * (1 / w)) ∧
    |2 * Sk 3 u - (1 / M / p) ^ 2| ≤ K * (g * (1 / w) ^ 2) ∧ |Sk 4 u| ≤ K * (1 / w) ^ 3 ∧ 1 / u ≤ K * (1 / w) := by
  set k := 2 / c ^ 2 with hk
  have k0 : 0 < k := by positivity
  refine ⟨1 + (4 / c ^ 3 + k ^ 2) + (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) + (k ^ 3 + k ^ 4) + k, by
    have : 0 < 4 / c ^ 3 + k ^ 2 + (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) + (k ^ 3 + k ^ 4) + k := by positivity
    linarith, fun M w u p g hw hM hp hu hg hg1 => ?_⟩
  have w0 : 0 < w := by linarith
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have p0 : 0 < p := by linarith
  have hu' := abs_le.1 hu
  have r1 : c / 2 ≤ u / M := by linarith
  have u1 : c ^ 2 / 2 * w ≤ u := by
    rw [le_div_iff₀ M0] at r1
    calc c ^ 2 / 2 * w = c / 2 * (c * w) := by ring
      _ ≤ c / 2 * M := by gcongr
      _ ≤ u := r1
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) u1
  set U := 1 / w with hU
  have U0 : 0 < U := by positivity
  have U1 : U ≤ 1 := by rw [hU, div_le_one w0]; exact hw
  have iu : 1 / u ≤ k * U := by
    calc 1 / u ≤ 1 / (c ^ 2 / 2 * w) := one_div_le_one_div_of_le (by positivity) u1
      _ = k * U := by rw [hk, hU]; field_simp
  have iu0 : 0 < 1 / u := by positivity
  have iM : 1 / M ≤ 1 / c * U := by
    calc 1 / M ≤ 1 / (c * w) := one_div_le_one_div_of_le (by positivity) hM
      _ = _ := by rw [hU]; field_simp
  have g0 : 0 < g := U0.trans_le hg1
  have d1 : |1 / u - 1 / M / p| ≤ 4 / c ^ 3 * (g * U) := by
    have e : 1 / u - 1 / M / p = 1 / M * (1 / (u / M) - 1 / p) := by field_simp
    have h := inv_near (c := c / 2) (by positivity) (by linarith : c / 2 ≤ p) r1
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / M)]
    calc _ ≤ 1 / c * U * (g / (c / 2) ^ 2) := by gcongr; exact h.trans (by gcongr)
      _ = _ := by field_simp; ring
  have sq1 : (1 / u) ^ 2 ≤ k ^ 2 * (g * U) := by
    calc (1 / u) ^ 2 ≤ (k * U) ^ 2 := by gcongr
      _ = k ^ 2 * (U * U) := by ring
      _ ≤ _ := by gcongr
  have q1 : 1 / M / p ≤ k * U := by
    calc 1 / M / p ≤ 1 / c * U / c := by gcongr
      _ = 1 / c ^ 2 * U := by field_simp
      _ ≤ _ := by rw [hk]; gcongr; norm_num
  have q0 : 0 < 1 / M / p := by positivity
  obtain ⟨a1, a2⟩ := S2_bounds u0
  obtain ⟨b1, b2⟩ := S3_bounds u0
  have c1 := S4_le u0
  have c0 := Sk_nonneg 4 u0
  have pw : ∀ n : ℕ, 1 / u ^ n = (1 / u) ^ n := fun n => (one_div_pow _ _).symm
  have h12 : ∀ n : ℕ, 1 / 2 / u ^ n = (1 / u) ^ n / 2 := fun n => by rw [one_div_pow]; field_simp
  rw [pw] at a2
  rw [h12] at b1 b2
  rw [pw] at b2
  rw [pw] at c1
  have s1 : (1 / u) ^ 3 ≤ k ^ 3 * (g * U ^ 2) := by
    calc (1 / u) ^ 3 ≤ (k * U) ^ 3 := by gcongr
      _ = k ^ 3 * (U * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have n1 : 0 ≤ g * U := by positivity
  have n2 : 0 ≤ g * U ^ 2 := by positivity
  have n3 : 0 ≤ U ^ 3 := by positivity
  have o1 : 0 < 4 / c ^ 3 := by positivity
  refine ⟨u0, ?_, ?_, ?_, ?_⟩
  · have e : Sk 2 u - 1 / M / p = (Sk 2 u - 1 / u) + (1 / u - 1 / M / p) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith)]
    calc _ ≤ (4 / c ^ 3 + k ^ 2) * (g * U) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 < (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) + (k ^ 3 + k ^ 4) + k by positivity]) n1
  · have e : 2 * Sk 3 u - (1 / M / p) ^ 2 = 2 * (Sk 3 u - (1 / u) ^ 2 / 2) + (1 / u - 1 / M / p) * (1 / u + 1 / M / p) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith), abs_mul, abs_of_pos (by positivity : 0 < 1 / u + 1 / M / p)]
    have t : |1 / u - 1 / M / p| * (1 / u + 1 / M / p) ≤ 4 / c ^ 3 * (g * U) * (2 * k * U) := by
      gcongr; linarith
    calc _ ≤ (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) * (g * U ^ 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 < (4 / c ^ 3 + k ^ 2) + (k ^ 3 + k ^ 4) + k by positivity]) n2
  · rw [abs_of_nonneg c0]
    calc _ ≤ (1 / u) ^ 2 * (1 / u + (1 / u) ^ 2) := c1
      _ = (1 / u) ^ 3 + (1 / u) ^ 4 := by ring
      _ ≤ (k * U) ^ 3 + (k * U) ^ 4 := by gcongr
      _ = k ^ 3 * U ^ 3 + k ^ 4 * (U ^ 3 * U) := by ring
      _ ≤ k ^ 3 * U ^ 3 + k ^ 4 * (U ^ 3 * 1) := by gcongr
      _ = (k ^ 3 + k ^ 4) * U ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 < (4 / c ^ 3 + k ^ 2) + (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) + k by positivity]) n3
  · refine iu.trans ?_
    gcongr; linarith [show 0 < (4 / c ^ 3 + k ^ 2) + (4 / c ^ 3 * (2 * k) + 2 * k ^ 3) + (k ^ 3 + k ^ 4) by positivity]

set_option maxHeartbeats 1000000 in
/-- The derivatives near the proportion `q`. -/
theorem f_near {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (M N : ℕ) (D y w q g : ℝ), 1 ≤ w → c * w ≤ M → c * w ≤ N → c ≤ q →
    c ≤ 1 - q → |y / M - q| ≤ g → |(D - y) / N - q| ≤ g → K * g ≤ 1 → 1 / w ≤ g → Pp M N D y ∧
    |f0 M N D y - ((D - y) / N - y / M) / (q * (1 - q))| ≤ K * (g ^ 2 + 1 / w) ∧
    |f1 M N D y + (1 / M + 1 / N) / (q * (1 - q))| ≤ K * (g * (1 / w)) ∧
    |f2 M N D y - (1 - 2 * q) * ((1 / (M:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / (q * (1 - q)) ^ 2| ≤ K * (g * (1 / w) ^ 2) ∧
    |f3 M N D y| ≤ K * (1 / w) ^ 3 := by
  obtain ⟨k, hk, H⟩ := one_arg hc
  have hk0 : 0 < k := by linarith
  have cc : 0 < 1 / c := by positivity
  obtain ⟨K, K1, K2, K3, K4, K5⟩ : ∃ K : ℝ, 1 ≤ K ∧ 10 / c ≤ K ∧ 10 / c * (2 / c ^ 2) ≤ K ∧ 40 * k * (1 + 1 / c) ≤ K ∧
      4 * k + 2 / c ^ 3 + 8 / c ^ 2 * (1 + 1 / c) ^ 2 ≤ K := by
    refine ⟨1 + 10 / c + 10 / c * (2 / c ^ 2) + 40 * k * (1 + 1 / c) + (4 * k + 2 / c ^ 3 + 8 / c ^ 2 * (1 + 1 / c) ^ 2), ?_⟩
    have a1 : 0 < 10 / c := by positivity
    have a2 : 0 < 10 / c * (2 / c ^ 2) := by positivity
    have a3 : 0 < 40 * k * (1 + 1 / c) := by positivity
    have a4 : 0 < 4 * k + 2 / c ^ 3 + 8 / c ^ 2 * (1 + 1 / c) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have K6 : 4 * k * (1 + 1 / c) ≤ K := by linarith [show 0 < k * (1 + 1 / c) by positivity]
  have K7 : 24 * k ≤ K := by linarith [show 0 < k * (1 / c) by positivity]
  have kk1 : k ≤ K := by linarith
  have K8 : 4 * k + 2 / c ^ 3 ≤ K := by linarith [show 0 < 8 / c ^ 2 * (1 + 1 / c) ^ 2 by positivity]
  have K9 : 8 / c ^ 2 * (1 + 1 / c) ^ 2 ≤ K := by linarith [show 0 < 4 * k + 2 / c ^ 3 by positivity]
  clear K4 K5
  refine ⟨K, K1, fun M N D y w q g hw hM hN hq hq1 ha hb hg hg1 => ?_⟩
  have K0 : 0 < K := by linarith
  have w0 : 0 < w := by linarith
  have M0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have N0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have q0 : 0 < q := by linarith
  have q1 : 0 < 1 - q := by linarith
  have U0 : 0 < 1 / w := by positivity
  have g0 : 0 < g := U0.trans_le hg1
  have iX : ∀ X : ℝ, c * w ≤ X → 1 / X ≤ 1 / c * (1 / w) := fun X hX => by
    calc 1 / X ≤ 1 / (c * w) := one_div_le_one_div_of_le (by positivity) hX
      _ = _ := by field_simp
  have iM := iX M hM; have iN := iX N hN
  have iM0 : 0 < 1 / (M:ℝ) := by positivity
  have iN0 : 0 < 1 / (N:ℝ) := by positivity
  set g' := (1 + 1 / c) * g with hg'
  have gg : 1 / c * (1 / w) ≤ 1 / c * g := by gcongr
  have p5 : 10 / c * g ≤ 1 := le_trans (mul_le_mul_of_nonneg_right K2 g0.le) hg
  have p6 : 10 / c * (2 / c ^ 2) * g ≤ 1 := le_trans (mul_le_mul_of_nonneg_right K3 g0.le) hg
  have c1 : c ≤ 1 / 2 := by linarith
  have g2 : (1 + 10 / c) * g ≤ c / 2 := by
    have h1 : (1 + 10 / c) * g ≤ 20 / c * g * (1 / 1) := by
      rw [one_div_one, mul_one]; gcongr
      have : 1 ≤ 10 / c := by rw [le_div_iff₀ hc]; linarith
      have e : 20 / c = 10 / c + 10 / c := by ring
      linarith
    have h2 : 10 / c * (2 / c ^ 2) * g = 20 / c * g * (1 / c ^ 2) := by field_simp; ring
    have h3 : 20 / c * g ≤ c ^ 2 := by
      rw [h2] at p6; rw [mul_one_div, div_le_one (by positivity)] at p6; exact p6
    rw [one_div_one, mul_one] at h1
    nlinarith
  have gc : g' ≤ c / 2 := by
    refine le_trans ?_ g2; rw [hg']; gcongr; norm_num
  have g1' : 1 / w ≤ g' := by
    rw [hg']; have : 0 < 1 / c * g := by positivity
    linarith
  -- the four arguments
  have a1 : |(y + 1) / M - q| ≤ g' := by
    have e : (y + 1) / M - q = (y / M - q) + 1 / M := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_of_pos iM0, hg']; linarith
  have a2 : |((M:ℝ) - y + 1) / M - (1 - q)| ≤ g' := by
    have e : ((M:ℝ) - y + 1) / M - (1 - q) = -(y / M - q) + 1 / M := by field_simp; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_of_pos iM0, hg']; linarith
  have a3 : |(D - y + 1) / N - q| ≤ g' := by
    have e : (D - y + 1) / N - q = ((D - y) / N - q) + 1 / N := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_of_pos iN0, hg']; linarith
  have a4 : |((N:ℝ) - D + y + 1) / N - (1 - q)| ≤ g' := by
    have e : ((N:ℝ) - D + y + 1) / N - (1 - q) = -((D - y) / N - q) + 1 / N := by field_simp; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_of_pos iN0, hg']; linarith
  obtain ⟨u1, x1, y1, z1, v1⟩ := H M w _ q g' hw hM hq a1 gc g1'
  obtain ⟨u2, x2, y2, z2, v2⟩ := H M w _ (1 - q) g' hw hM hq1 a2 gc g1'
  obtain ⟨u3, x3, y3, z3, v3⟩ := H N w _ q g' hw hN hq a3 gc g1'
  obtain ⟨u4, x4, y4, z4, v4⟩ := H N w _ (1 - q) g' hw hN hq1 a4 gc g1'
  have ab : ∀ {s d b e : ℝ}, |s| ≤ e → |d| ≤ b → |s + d| ≤ e + b := fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  have ab' : ∀ {s d b e : ℝ}, |s| ≤ e → |d| ≤ b → |s - d| ≤ e + b := fun h1 h2 => (abs_sub _ _).trans (add_le_add h1 h2)
  refine ⟨⟨u1, u2, u3, u4⟩, ?_, ?_, ?_, ?_⟩
  · -- the value
    have hu1 := psi_log u1; have hu2 := psi_log u2; have hu3 := psi_log u3; have hu4 := psi_log u4
    have M2 : (0:ℝ) < M + 2 := by positivity
    have N2 : (0:ℝ) < N + 2 := by positivity
    have sh : ∀ (X y : ℝ), 0 < X → 0 < y + 1 → 0 < X - y + 1 → |(y + 1) / (X + 2) - y / X| ≤ 1 / X := fun X y hX h1 h2 => by
      have e : (y + 1) / (X + 2) - y / X = (X - 2 * y) / (X + 2) * (1 / X) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [abs_div, abs_of_pos (by positivity : 0 < X + 2), div_le_one (by positivity), abs_le]; constructor <;> linarith
    have b1 := sh M y M0 u1 u2
    have b2 := sh N (D - y) N0 u3 (by linarith)
    have d1 : |(y + 1) / (M + 2) - q| ≤ g' := by
      have e : (y + 1) / (M + 2) - q = ((y + 1) / (M + 2) - y / M) + (y / M - q) := by ring
      rw [e, hg']; refine (ab b1 ha).trans ?_; linarith
    have d2 : |(D - y + 1) / (N + 2) - q| ≤ g' := by
      have e : (D - y + 1) / (N + 2) - q = ((D - y + 1) / (N + 2) - (D - y) / N) + ((D - y) / N - q) := by ring
      rw [e, hg']; refine (ab b2 hb).trans ?_; linarith
    have l1 := logit_near hc hq hq1 (d1.trans gc)
    have l2 := logit_near hc hq hq1 (d2.trans gc)
    have r1 : (y + 1) / (M + 2) / (1 - (y + 1) / (M + 2)) = (y + 1) / (M - y + 1) := by
      have : 1 - (y + 1) / (M + 2) = (M - y + 1) / (M + 2) := by field_simp; ring
      rw [this]; field_simp
    have r2 : (D - y + 1) / (N + 2) / (1 - (D - y + 1) / (N + 2)) = (D - y + 1) / (N - D + y + 1) := by
      have : 1 - (D - y + 1) / (N + 2) = (N - D + y + 1) / (N + 2) := by field_simp; ring
      rw [this]; field_simp
    rw [r1, Real.log_div u1.ne' u2.ne'] at l1
    rw [r2, Real.log_div u3.ne' u4.ne'] at l2
    have sq : ∀ s : ℝ, |s| ≤ g' → 4 / c ^ 2 * s ^ 2 ≤ 4 / c ^ 2 * g' ^ 2 := fun s hs => by
      have := pow_le_pow_left₀ (abs_nonneg s) hs 2
      rw [sq_abs] at this; gcongr
    have l1 := l1.trans (sq _ d1); have l2 := l2.trans (sq _ d2)
    set a' := (y + 1) / ((M:ℝ) + 2); set b' := (D - y + 1) / ((N:ℝ) + 2)
    clear_value a' b'
    have v1 := hu1.trans v1; have v2 := hu2.trans v2; have v3 := hu3.trans v3; have v4 := hu4.trans v4
    have vp : c ^ 2 ≤ q * (1 - q) := (by ring : c ^ 2 = c * c).trans_le (mul_le_mul hq hq1 hc.le q0.le)
    have w1 : |((b' - (D - y) / N) - (a' - y / M)) / (q * (1 - q))| ≤ 2 / c ^ 3 * (1 / w) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < q * (1 - q))]
      calc _ ≤ (1 / c * (1 / w) + 1 / c * (1 / w)) / c ^ 2 := by gcongr; exact ab' (b2.trans iN) (b1.trans iM)
        _ = _ := by field_simp; ring
    have e : f0 M N D y - ((D - y) / N - y / M) / (q * (1 - q))
        = ((psi (M - y + 1) - Real.log (M - y + 1)) - (psi (y + 1) - Real.log (y + 1))
          + ((psi (D - y + 1) - Real.log (D - y + 1)) - (psi (N - D + y + 1) - Real.log (N - D + y + 1))))
          + ((b' - (D - y) / N) - (a' - y / M)) / (q * (1 - q))
          + ((Real.log (D - y + 1) - Real.log (N - D + y + 1) - Real.log (q / (1 - q)) - (b' - q) / (q * (1 - q)))
            - (Real.log (y + 1) - Real.log (M - y + 1) - Real.log (q / (1 - q)) - (a' - q) / (q * (1 - q)))) := by
      rw [f0]; ring
    rw [e]
    refine (ab (ab (ab (ab' v2 v1) (ab' v3 v4)) w1) (ab' l2 l1)).trans ?_
    have x1 : 0 < 8 / c ^ 2 * (1 + 1 / c) ^ 2 := by positivity
    have x2 : 0 < 4 * k + 2 / c ^ 3 := by positivity
    have x3 : (8 / c ^ 2 * (1 + 1 / c) ^ 2) * g ^ 2 ≤ K * g ^ 2 := mul_le_mul_of_nonneg_right K9 (by positivity)
    have x4 : (4 * k + 2 / c ^ 3) * (1 / w) ≤ K * (1 / w) := mul_le_mul_of_nonneg_right K8 (by positivity)
    calc _ = (4 * k + 2 / c ^ 3) * (1 / w) + (8 / c ^ 2 * (1 + 1 / c) ^ 2) * g ^ 2 := by rw [hg']; ring
      _ ≤ _ := by rw [mul_add]; linarith only [x3, x4]
  · have e : f1 M N D y + (1 / M + 1 / N) / (q * (1 - q)) = -((Sk 2 (y + 1) - 1 / M / q) + (Sk 2 (M - y + 1) - 1 / M / (1 - q))
        + (Sk 2 (D - y + 1) - 1 / N / q) + (Sk 2 (N - D + y + 1) - 1 / N / (1 - q))) := by rw [f1]; field_simp; ring
    rw [e, abs_neg]
    refine (ab (ab (ab x1 x2) x3) x4).trans ?_
    calc _ = 4 * k * (1 + 1 / c) * (g * (1 / w)) := by rw [hg']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right K6 (by positivity)
  · have e : f2 M N D y - (1 - 2 * q) * ((1 / (M:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / (q * (1 - q)) ^ 2
        = (2 * Sk 3 (y + 1) - (1 / M / q) ^ 2) - (2 * Sk 3 (M - y + 1) - (1 / M / (1 - q)) ^ 2)
        - (2 * Sk 3 (D - y + 1) - (1 / N / q) ^ 2) + (2 * Sk 3 (N - D + y + 1) - (1 / N / (1 - q)) ^ 2) := by
      rw [f2]; field_simp; ring
    rw [e]
    refine (ab (ab' (ab' y1 y2) y3) y4).trans ?_
    calc _ = 4 * k * (1 + 1 / c) * (g * (1 / w) ^ 2) := by rw [hg']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right K6 (by positivity)
  · have e : f3 M N D y = -(6 * Sk 4 (y + 1) + 6 * Sk 4 (M - y + 1) + 6 * Sk 4 (D - y + 1) + 6 * Sk 4 (N - D + y + 1)) := by
      rw [f3]; ring
    have m6 : ∀ s : ℝ, |s| ≤ k * (1 / w) ^ 3 → |6 * s| ≤ 6 * (k * (1 / w) ^ 3) := fun s hs => by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]; gcongr
    rw [e, abs_neg]
    refine (ab (ab (ab (m6 _ z1) (m6 _ z2)) (m6 _ z3)) (m6 _ z4)).trans ?_
    calc _ = 24 * k * (1 / w) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right K7 (by positivity)

end Corner
