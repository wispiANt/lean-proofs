module

public import OddHulls.C.Block

/-! The moved star against the uniform words, for `k ≥ 31` and `20 ≤ n ≤ k`, and the triangle against the moved star. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check (cos_ang_pos)

/-- `starForm` from above, with the constant term at the largest `s`. -/
theorem star_le {s S K x w c m : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) (hS' : S ≤ 1746 / 10000) (hK : 15625 / 10000 ≤ K)
    (hK' : K ≤ 15708 / 10000) (hx : 0 < x) (hw : w * (1 - 2 * s ^ 2) = 1) (hc : 0 ≤ c) (hc' : c ≤ 1) (hm : 0 ≤ m) :
    starForm s K x w c m ≤ m ^ 2 / (2 * K) + m * (1 + 132 / 100 * S + 45 / 10 * S ^ 2 + 2 * x) +
      (15708 / 10000 * (1 + 2 * S + 45 / 10 * S ^ 2 + 428 / 100 * S ^ 3) + 42 / 100 * S ^ 2 + (1 + 114 / 100 * S ^ 2) +
        228 / 100 * x * S + 32 / 100 * (1 + 1 / x) + 31416 / 10000 * x ^ 2) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / K := ⟨_, rfl⟩
  have u2 : u ≤ 64 / 100 := by rw [hu, div_le_iff₀ hK0]; linarith
  have u0 : 0 ≤ u := by rw [hu]; positivity
  obtain ⟨p, hp⟩ : ∃ p, p = s ^ 2 := ⟨_, rfl⟩
  have hs' : s ≤ 1746 / 10000 := hS.trans hS'
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have p1 : p ≤ S ^ 2 := by rw [hp]; exact pow_le_pow_left₀ hs hS 2
  have p2 : p ≤ 305 / 10000 := by rw [hp]; nlinarith
  have p4 : s * p ≤ S ^ 3 := by rw [hp, ← pow_succ']; exact pow_le_pow_left₀ hs hS 3
  rw [← hp] at hw
  have w1 : 1 ≤ w := by nlinarith
  have w2 : w ≤ 1 + 214 / 100 * p := by nlinarith
  set H := 1 - s / 2 - p / 2 with hH
  set E := 1 + s / 2 - 3 / 2 * p with hE
  have H0 : 0 ≤ H := by linarith
  have H1 : H ≤ 1 := by linarith
  have b2 := mul_le_mul_of_nonneg_left (disc_le hs hs' p0 p2 hc hc' w1 w2) hK0.le
  have v1 : 0 ≤ w + s - E := by linarith
  have p3 : p ≤ 1746 / 10000 * s := by rw [hp, pow_two]; exact mul_le_mul_of_nonneg_right hs' hs
  have v2 : w + s - E ≤ 114 / 100 * s := by linarith
  have b3 : (w + s - E) ^ 2 * u / 2 ≤ 42 / 100 * S ^ 2 := by
    have h1 : (w + s - E) ^ 2 ≤ (114 / 100 * S) ^ 2 := pow_le_pow_left₀ v1 (by linarith) 2
    have h2 := mul_le_mul h1 u2 u0 (sq_nonneg _)
    linarith [sq_nonneg S]
  have b4 : (w + s) * (2 * H - E) ≤ 1 + 114 / 100 * S ^ 2 := by
    rw [show 2 * H - E = 1 - 3 / 2 * s + p / 2 by rw [hH, hE]; ring]
    exact mid_le hs hS hs' p0 p1 p2 hp w2
  have b5 : 2 * H * x * (w + s - E) ≤ 228 / 100 * x * S := by
    have h1 : H * (w + s - E) ≤ 1 * (114 / 100 * S) := mul_le_mul H1 (by linarith) v1 zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 hx.le]
  have b6 := square_le H0 H1 u0 u2 hK0.le hK' hx
  have b8 : K * (1 + 45 / 10 * p + 2 * s + 428 / 100 * (s * p)) ≤ 15708 / 10000 * (1 + 2 * S + 45 / 10 * S ^ 2 + 428 / 100 * S ^ 3) :=
    mul_le_mul hK' (by linarith) (by positivity) (by norm_num)
  have a1 : (1 - p) ^ 2 * (m ^ 2 / (2 * K)) ≤ m ^ 2 / (2 * K) := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) (by linarith))
  have a2 : (1 - p) * (w + s + (w + s - E) * u + 2 * H * x) ≤ 1 + 132 / 100 * S + 45 / 10 * S ^ 2 + 2 * x := by
    have t1 : (w + s - E) * u ≤ (s / 2 + 364 / 100 * p) * (64 / 100) := mul_le_mul (by linarith) u2 u0 (by linarith)
    have t2 : H * x ≤ 1 * x := mul_le_mul_of_nonneg_right H1 hx.le
    have t3 : 0 ≤ w + s + (w + s - E) * u + 2 * H * x := by positivity
    refine (mul_le_of_le_one_left t3 (by linarith)).trans ?_
    linarith
  have a3 := mul_le_mul_of_nonneg_left a2 hm
  have key : starForm s K x w c m = (1 - p) ^ 2 * (m ^ 2 / (2 * K)) + m * ((1 - p) * (w + s + (w + s - E) * u + 2 * H * x)) +
      (K * (4 * ((1 - p) * (w ^ 2 / 4 + p / 4) + c * (w / 2) * s)) + (w + s - E) ^ 2 * u / 2 + (w + s) * (2 * H - E) +
        2 * H * x * (w + s - E) + H ^ 2 * (u / 2 + 1 / x * u / 2 + 2 * K * x ^ 2)) := by
    rw [starForm, hu, hH, hE, hp]
    field_simp
    ring
  rw [key]
  linarith

theorem uniform_ge {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 1 ≤ m) :
    m + 3 * π / 8 + (m + 1) ^ 2 / π - t ^ 2 * (m + 1) ^ 2 / (2 * π) - 65 / 1000 * t ^ 3 * m ^ 2 ≤ lowerUniform t m := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set n : ℝ := m + 1 with hn
  have hn0 : 2 ≤ n := by linarith
  have hπ := pi_pos
  set y := π / (2 * n) with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ π / 4 := by rw [hy]; exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  have hsin : 0 < sin y := sin_pos_of_pos_of_lt_pi y0 (by linarith)
  have hcos : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hR : 2 * n / π - π / (4 * n) ≤ cos y / sin y := by
    have h1 : 2 * n / π - π / (4 * n) = (1 - y ^ 2 / 2) / y := by rw [hy]; field_simp; ring
    rw [h1]
    calc (1 - y ^ 2 / 2) / y ≤ cos y / y := div_le_div_of_nonneg_right (one_sub_sq_div_two_le_cos) y0.le
      _ ≤ cos y / sin y := div_le_div_of_nonneg_left hcos hsin (sin_lt y0).le
  have hR0 : 0 ≤ cos y / sin y := div_nonneg hcos hsin.le
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have t3 : t ^ 2 ≤ 1 := pow_le_one₀ ht ht'
  have h2 : (1 - t ^ 2 / 2) * (n ^ 2 / π - π / 8) ≤ (1 - t ^ 2 / 2) * (n / 2) * (cos y / sin y) := by
    have := mul_le_mul_of_nonneg_left hR (by nlinarith : 0 ≤ (1 - t ^ 2 / 2) * (n / 2))
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have h3 : 65 / 1000 * t ^ 3 * m * (m - 1) ≤ 65 / 1000 * t ^ 3 * (m : ℝ) ^ 2 := by
    have : 0 ≤ 65 / 1000 * t ^ 3 * m := by positivity
    nlinarith
  have h4 : 0 ≤ t ^ 2 * (cos y / sin y) := mul_nonneg t2 hR0
  have h5 : (1 - t ^ 2 / 2) * (n ^ 2 / π - π / 8) = n ^ 2 / π - π / 8 - t ^ 2 * n ^ 2 / (2 * π) + t ^ 2 * π / 16 := by field_simp; ring
  have h6 : 0 ≤ t ^ 2 * π / 16 := by positivity
  unfold lowerUniform
  dsimp only
  rw [← hn, ← hy]
  linarith

/-- `1/(2ks)` is close to `1/π`, and `c` is close to 1. -/
theorem small_angle {k : ℕ} (hk : 31 ≤ k) : ang k ≤ 101342 / 1000000 ∧ si k ^ 2 ≤ ang k ^ 2 / 4 ∧
    1 / (2 * (k * si k)) ≤ 1 / π + ang k ^ 2 * (134 / 10000) ∧ 1 - 51 / 100 * si k ^ 2 ≤ co k := by
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (31 : ℝ) ≤ k := by exact_mod_cast hk
  have c4 := (consts (by omega : 9 ≤ k)).2.2.2 hk
  obtain ⟨P1, P2⟩ := EvenHulls.Triangle.Approx.pi_bounds
  have t0 := ang_pos hk5
  have kt : k * ang k = π := mul_ang hk5
  have h3 : ang k / 2 - (ang k / 2) ^ 3 / 6 ≤ si k := (sin_gt_sub_cube (by linarith)).le
  have hs1 : si k ≤ ang k / 2 := (sin_lt (by linarith)).le
  set t := ang k
  have t1 : t ≤ 101342 / 1000000 := by nlinarith
  have t2 : t ^ 2 ≤ 11 / 1000 := by nlinarith
  refine ⟨t1, ?_, ?_, ?_⟩
  · linarith [pow_le_pow_left₀ hs.le hs1 2]
  · have h4 : π * (1 - t ^ 2 / 24) ≤ 2 * (k * si k) := by
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * k)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      rw [← kt]; ring
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ (1 / π + t ^ 2 * (134 / 10000)) * (π * (1 - t ^ 2 / 24)) := by
      have : (1 / π + t ^ 2 * (134 / 10000)) * (π * (1 - t ^ 2 / 24)) = (1 + π * t ^ 2 * (134 / 10000)) * (1 - t ^ 2 / 24) := by field_simp
      rw [this]
      have h6 : 42 / 1000 * t ^ 2 ≤ π * t ^ 2 * (134 / 10000) := by
        have := mul_le_mul_of_nonneg_right P1 (sq_nonneg t); linarith [sq_nonneg t]
      have h7 : (1 + 42 / 1000 * t ^ 2) * (1 - t ^ 2 / 24) ≤ (1 + π * t ^ 2 * (134 / 10000)) * (1 - t ^ 2 / 24) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine le_trans ?_ h7
      nlinarith only [t2, sq_nonneg t]
    exact h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  · have h3 := si_co (k := k)
    have h4 : si k ^ 2 ≤ 26 / 10000 := by nlinarith
    refine abs_le_of_sq_le_sq' ?_ hc.le |>.2
    nlinarith only [h3, h4, sq_nonneg (si k)]

theorem uniform_num {m n x θ X : ℝ} (hm : 19 ≤ m) (hn : n = m + 1) (x1 : 1 / 13 ≤ x) (x2 : x ≤ 1068 / 10000) (hθ : θ ≤ 3184 / 10000 * n)
    (hX : X = 1 / x) :
    134 / 10000 * θ + m * (1 + 132 / 100 * (507 / 10000) + 45 / 10 * (507 / 10000) ^ 2 + 2 * x) +
      (15708 / 10000 * (1 + 2 * (507 / 10000) + 45 / 10 * (507 / 10000) ^ 2 + 428 / 100 * (507 / 10000) ^ 3) + 42 / 100 * (507 / 10000) ^ 2 +
        (1 + 114 / 100 * (507 / 10000) ^ 2) + 228 / 100 * x * (507 / 10000) + 32 / 100 * (1 + X) + 31416 / 10000 * x ^ 2) <
    m + 3 * (31415 / 10000) / 8 + (2 * m + 1) * (3183 / 10000) - 1592 / 10000 * θ - 3 / 1000 * n -
      (407 / 10000 * θ + 14 / 10000 * (m + 12 / 10)) := by
  have x0 : 0 < x := by linarith
  have hx3 : X ≤ (1838 / 10000 - x) * 122 := by
    rw [hX, div_le_iff₀ x0]
    nlinarith only [mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2)]
  have hx4 : x ^ 2 ≤ 1068 / 10000 * x := by rw [pow_two]; exact mul_le_mul_of_nonneg_right x2 x0.le
  have h9 : 0 ≤ (m - 19) * (1068 / 10000 - x) := mul_nonneg (by linarith) (by linarith)
  norm_num
  linarith

/-- The moved star loses against the uniform words. -/
theorem star_lt_uniform {k m l : ℕ} (hk : 31 ≤ k) (hm : 19 ≤ m) (hmk : m + 1 ≤ k) (hl : 1 ≤ l) (h1 : k ≤ 13 * l)
    (h2 : 13 * l ≤ k + 12) : movedStar k m l < lowerUniform (ang k) m := by
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (31 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (19 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨c1, c2, -, c4⟩ := consts (by omega : 9 ≤ k)
  have c4 := c4 hk
  obtain ⟨P1, P2⟩ := EvenHulls.Triangle.Approx.pi_bounds
  have x1 : 1 / 13 ≤ (l : ℝ) / k := by
    rw [le_div_iff₀ (by linarith)]; have : (k : ℝ) ≤ 13 * l := by exact_mod_cast h1
    linarith
  have x2 : (l : ℝ) / k ≤ 1068 / 10000 := by
    rw [div_le_iff₀ (by linarith)]; have : (13 : ℝ) * l ≤ k + 12 := by exact_mod_cast h2
    linarith
  have hw : 2 * rad k * (1 - 2 * si k ^ 2) = 1 := by
    have hC : cos (ang k) = 1 - 2 * si k ^ 2 := by
      rw [show ang k = 2 * (ang k / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
    rw [← hC]; have := (cos_ang_pos hk5).ne'; unfold rad; field_simp
  have up := star_le (m := m) hs.le c4 (by norm_num) c1 c2 (by linarith : 0 < (l : ℝ) / k) hw hc.le (cos_le_one _) (by linarith)
  rw [← star_eq (by omega) hl] at up
  obtain ⟨t1, p1, hK, hc1⟩ := small_angle hk
  have t0 := ang_pos hk5
  have kt : k * ang k = π := mul_ang hk5
  have low := uniform_ge (t := ang k) (m := m) t0.le (by linarith) (by omega)
  generalize ang k = t at *
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = m + 1 := ⟨_, rfl⟩
  rw [← hn] at low
  have hn0 : 0 ≤ n := by linarith
  have hnk : n ≤ k := by rw [hn]; exact_mod_cast hmk
  have tn : t * n ≤ 31416 / 10000 := by nlinarith only [mul_le_mul_of_nonneg_left hnk t0.le, kt, P2]
  have tn0 : 0 ≤ t * n := by positivity
  have hmn : (m : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = t ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 3184 / 10000 * n := by
    have h4 := mul_le_mul tn (mul_le_mul_of_nonneg_right t1 hn0) tn0 (by norm_num)
    rw [hθ]; linarith
  have cube : 65 / 1000 * t ^ 3 * (m : ℝ) ^ 2 ≤ 3 / 1000 * n := by
    have h4 : t ^ 3 * (m : ℝ) ^ 2 ≤ t * θ := by
      calc t ^ 3 * (m : ℝ) ^ 2 ≤ t ^ 3 * n ^ 2 := mul_le_mul_of_nonneg_left hmn (by positivity)
        _ = _ := by rw [hθ]; ring
    have h5 : t * θ ≤ 101342 / 1000000 * (3184 / 10000 * n) := mul_le_mul t1 θ1 θ0 (by norm_num)
    linarith
  have i1 : 3183 / 10000 ≤ 1 / π := by rw [le_div_iff₀ pi_pos]; linarith
  have i2 : 1 / π ≤ 3184 / 10000 := by rw [div_le_iff₀ pi_pos]; linarith
  have quad : (m : ℝ) ^ 2 / (2 * (k * si k)) ≤ (m : ℝ) ^ 2 * (1 / π) + 134 / 10000 * θ := by
    have h4 := mul_le_mul_of_nonneg_left hK (sq_nonneg (m : ℝ))
    have h5 := mul_le_mul_of_nonneg_left hmn (sq_nonneg t)
    rw [mul_one_div] at h4
    rw [hθ]; linarith
  -- the factor `c`
  obtain ⟨L, hL⟩ : ∃ L, L = m + 3 * π / 8 + n ^ 2 / π - t ^ 2 * n ^ 2 / (2 * π) - 65 / 1000 * t ^ 3 * (m : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (m : ℝ) + 12 / 10 + n ^ 2 * (3184 / 10000) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have LB : L ≤ B := by
    have h3 : n ^ 2 / π ≤ n ^ 2 * (3184 / 10000) := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left i2 (sq_nonneg n)
    have h4 : 0 ≤ t ^ 2 * n ^ 2 / (2 * π) := by positivity
    have h5 : 0 ≤ 65 / 1000 * t ^ 3 * (m : ℝ) ^ 2 := by positivity
    rw [hL, hB]; linarith
  have cL : L - 51 / 100 * si k ^ 2 * B ≤ co k * L := by
    have h3 : 0 ≤ (co k - (1 - 51 / 100 * si k ^ 2)) * B := mul_nonneg (by linarith) B0
    have h4 : 0 ≤ (1 - co k) * (B - L) := mul_nonneg (by linarith [show co k ≤ 1 from cos_le_one _]) (by linarith)
    linarith
  have loss : 51 / 100 * si k ^ 2 * B ≤ 407 / 10000 * θ + 14 / 10000 * (m + 12 / 10) := by
    have h4 : si k ^ 2 ≤ 26 / 10000 := by nlinarith only [c4, hs]
    have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ m + 12 / 10)
    have h6 := mul_le_mul_of_nonneg_right p1 (sq_nonneg n)
    rw [hB, hθ]; linarith [mul_nonneg (sq_nonneg t) (sq_nonneg n)]
  have quad' : n ^ 2 / π = (m : ℝ) ^ 2 * (1 / π) + (2 * m + 1) * (1 / π) := by rw [hn]; field_simp; ring
  have q1 : (2 * (m : ℝ) + 1) * (3183 / 10000) ≤ (2 * m + 1) * (1 / π) := mul_le_mul_of_nonneg_left i1 (by linarith)
  have q2 : t ^ 2 * n ^ 2 / (2 * π) ≤ 1592 / 10000 * θ := by
    rw [show t ^ 2 * n ^ 2 / (2 * π) = θ * (1 / π) / 2 by rw [hθ]; field_simp]
    linarith [mul_le_mul_of_nonneg_left i2 θ0]
  have num := uniform_num hm0 hn x1 x2 θ1 rfl
  have fin : co k * movedStar k m l < co k * L := by
    refine lt_of_le_of_lt up (lt_of_lt_of_le ?_ cL)
    have h7 : L - 51 / 100 * si k ^ 2 * B ≥ (m : ℝ) ^ 2 * (1 / π) + (m + 3 * (31415 / 10000) / 8 + (2 * m + 1) * (3183 / 10000) -
        1592 / 10000 * θ - 3 / 1000 * n - (407 / 10000 * θ + 14 / 10000 * (m + 12 / 10))) := by
      rw [hL, quad']; linarith
    linarith
  exact (lt_of_mul_lt_mul_left fin hc.le).trans_le (hL ▸ low)

end OddHulls.C
