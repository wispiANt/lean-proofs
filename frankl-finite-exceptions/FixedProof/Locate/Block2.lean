module

public import FixedProof.Locate.Block

@[expose] public section

/-! **Lemma 50**, first part: the density of a block near the width `w`. -/

open Finset LastTools
open scoped BigOperators

namespace Locate

lemma sig_bounds {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    0 < LastClose.sig x ∧ 1 / (r * LastClose.sig x) ≤ 1 ∧ 1 / LastClose.sig x ≤ 2 * r ∧
      LastClose.sig x ^ 2 = (x.d : ℝ) / x.n * (1 - x.d / x.n) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 := LastClose.sig_pos hr x hw
  have h2 := LastClose.sig_ge hr x hw
  have h3 : 1 / (r : ℝ) ≤ √(1 / (2 * (r : ℝ))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have := h3.trans h2
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  · rw [div_le_iff₀ h1]
    have := h3.trans h2
    rw [div_le_iff₀ (by positivity)] at this; nlinarith
  · unfold LastClose.sig Last.Data.p
    refine Real.sq_sqrt ?_
    have : (x.d : ℝ) / x.n ≤ 1 := (div_le_one (data_reals x).1).2 (by have := x.htd; exact_mod_cast (by omega : x.d ≤ x.n))
    exact mul_nonneg (by positivity) (by linarith)

/-- `σ ≤ √vf` and `(1 - 1/n) √vf ≤ σ` -/
lemma sig_vf {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hn2 : 2 ≤ x.n) (hd : 0 < x.d) (hdn : x.d < x.n) :
    LastClose.sig x ≤ √(vf x.n x.d) ∧ (1 - 1 / (x.n : ℝ)) * √(vf x.n x.d) ≤ LastClose.sig x := by
  obtain ⟨s0, -, -, s2⟩ := sig_bounds hr x hw
  have v0 := vf_pos hd hdn
  have n2 : (2 : ℝ) ≤ x.n := by exact_mod_cast hn2
  have e : LastClose.sig x ^ 2 = (1 - 1 / (x.n : ℝ)) * vf x.n x.d := by
    rw [s2]; unfold vf
    have : (x.n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have i0 : 0 < 1 / (x.n : ℝ) := by positivity
  have i1 : 1 / (x.n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n2
  refine ⟨Real.le_sqrt_of_sq_le (by rw [e]; nlinarith), ?_⟩
  refine abs_le_of_sq_le_sq' ?_ s0.le |>.2
  rw [mul_pow, Real.sq_sqrt v0.le, e, sq, mul_assoc]
  exact mul_le_of_le_one_left (by nlinarith) (by linarith)

private lemma main_term {n c q G l θ φ R t : ℝ} (hn : 0 < n) (q0 : 0 ≤ q) (s1 : q ≤ 1) (f0 : 0 < φ) (f1 : φ ≤ 1) (θ0 : 0 < θ) (G0 : 0 ≤ G)
    (l0 : 0 ≤ l) (c0 : 0 ≤ c) (c1 : c ≤ q) (c2 : (1 - 1 / n) * q ≤ c) (tn : t ≤ n) (h2 : G ≤ l + (4 + 3 * R ^ 2) * θ) (h2' : l ≤ G)
    (G1 : G ≤ (2 + 3 * R ^ 2) * t * θ) : |φ * (q * l - c * G)| ≤ (6 + 6 * R ^ 2) * θ := by
  rw [abs_mul, abs_of_pos f0]
  have b1 : c * G ≤ q * l + (4 + 3 * R ^ 2) * θ := by
    have h1 : c * G ≤ q * G := by gcongr
    have h3 : q * ((4 + 3 * R ^ 2) * θ) ≤ 1 * ((4 + 3 * R ^ 2) * θ) := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h2 q0
    linarith
  have b2 : G / n ≤ (2 + 3 * R ^ 2) * θ := by
    rw [div_le_iff₀ hn]
    calc G ≤ (2 + 3 * R ^ 2) * t * θ := G1
      _ ≤ (2 + 3 * R ^ 2) * n * θ := by gcongr
      _ = _ := by ring
  have b3 : q * l - (2 + 3 * R ^ 2) * θ ≤ c * G := by
    have h1 : (1 - 1 / n) * q * G ≤ c * G := by gcongr
    have h2 : q * l ≤ q * G := by gcongr
    have h3 : q * (G / n) ≤ 1 * (G / n) := by gcongr
    have h4 : (1 - 1 / n) * q * G = q * G - q * (G / n) := by ring
    linarith
  have b4 : |q * l - c * G| ≤ (6 + 6 * R ^ 2) * θ := by
    have : 0 ≤ R ^ 2 * θ := by positivity
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ 1 * |q * l - c * G| := by gcongr
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 50**, first part, in the form `1/2 - φ(0) λ / (r σ)`, `φ(0) = 1 / √(2 π)`. -/
theorem block_density {r : ℕ} (hr : 3 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ (x : Last.Data r) (K : ℕ),
    8 * (x.t : ℝ) ≤ x.w → 4 * (r : ℝ) ≤ x.w → (x.t : ℝ) ^ 3 ≤ x.w → |(x.m K : ℝ) - x.w| ≤ r →
    |((Last.block x.n x.d (x.m K) K).card : ℝ) / x.n.choose x.d -
        (1 / 2 - phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x))| ≤ C / √x.w := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨60 * r + (2 + 3 * r ^ 2) ^ 3 + (6 + 6 * r ^ 2), by positivity, fun x K hw hwr ht3 hm => ?_⟩
  obtain ⟨hn, ht, hu, hw0, e⟩ := data_reals x
  obtain ⟨m0, mn, -, -, m1, m2⟩ := LastClose.data_m_bounds hr x hw hwr hm
  obtain ⟨s0, s1, s1', s2⟩ := sig_bounds hr x hw
  have hwn := LastClose.data_w_le_half_n x
  have hn2 : 2 ≤ x.n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ x.n)
  have hdn : x.d < x.n := by have := x.ht; have := x.htd; omega
  have hd : 0 < x.d := by
    have := x.hd; rcases Nat.eq_zero_or_pos x.d with h | h
    · rw [h] at this; omega
    · exact h
  obtain ⟨v1, v2⟩ := sig_vf hr x hw hn2 hd hdn
  have v0 := Real.sqrt_pos.2 (vf_pos hd hdn)
  have w1 : 1 ≤ x.w := by linarith
  have hs := Real.sqrt_pos.2 hw0
  have s1w : 1 ≤ √x.w := Real.one_le_sqrt.2 w1
  set m := x.m K with hmd
  have m4 : (x.n : ℝ) / 4 ≤ x.n - m := by linarith
  obtain ⟨g1, g2⟩ := width_value x hm m1 m4 (by linarith) w1
  obtain ⟨l1, l2⟩ := lamT_sub x (T := x.t - 1) (by linarith) (by linarith)
  have l3 := lamT_le x
  set L := √((m : ℝ) * (1 - m / x.n)) with hL
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have L1 : √x.w / 3 ≤ L := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (1 : ℝ) / 4 ≤ 1 - m / x.n := by rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hn]; linarith
    rw [div_pow, Real.sq_sqrt hw0.le]; nlinarith
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) L1
  set G := ((x.t : ℝ) + x.u * m / x.n) / L with hG
  have G0 : 0 ≤ G := by positivity
  set θ := 1 / √x.w with hθ
  have θ0 : 0 < θ := by positivity
  have d1 : ∀ a : ℝ, a / √x.w = a * θ := fun a => by rw [hθ]; ring
  rw [d1] at l3 g2 l2 ⊢
  have t3 : (x.t : ℝ) ^ 3 * θ ^ 2 ≤ 1 := by
    rw [hθ, div_pow, Real.sq_sqrt hw0.le, one_pow, mul_one_div, div_le_one hw0]; exact ht3
  have G1 : G ≤ (2 + 3 * r ^ 2) * x.t * θ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (r : ℝ)) (by linarith : (0 : ℝ) ≤ x.t - 1)) θ0.le]
  -- the threshold
  set c := 1 / (r * √(vf x.n x.d)) with hc
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 / (r * LastClose.sig x) := by rw [hc]; gcongr
  have c2 : (1 - 1 / (x.n : ℝ)) * (1 / (r * LastClose.sig x)) ≤ c := by
    rw [hc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hy : ((K : ℝ) - x.d * m / x.n) / (L * √(vf x.n x.d)) = -(c * G) := by
    have e1 : (x.d : ℝ) = (x.n + x.u) / r := by rw [eq_div_iff (by positivity)]; linarith [LastClose.data_u_real x]
    have e2 : (m : ℝ) = x.t + r * K := by rw [hmd]; unfold Last.Data.m; push_cast; ring
    rw [hc, hG, e1]
    have e3 : (K : ℝ) = (m - x.t) / r := by rw [eq_div_iff (by positivity), e2]; ring
    rw [e3]; field_simp; ring
  have a1 := prefix_cdf hd hdn m0 mn (K : ℝ)
  rw [← hL, hy] at a1
  have a2 := Phi_taylor (-(c * G))
  have e4 : E x.d (fun X : Finset (Fin x.n) => if ((X ∩ Last.inside x.n m).card : ℝ) ≤ K then 1 else 0) =
      ((Last.block x.n x.d m K).card : ℝ) / x.n.choose x.d := by
    rw [E_ind]; unfold Last.block Last.ball; simp only [Nat.cast_le]
  rw [e4] at a1
  have a3 : 10 / L / √((x.d : ℝ) / x.n * (1 - x.d / x.n)) ≤ 60 * r * θ := by
    rw [← s2, Real.sqrt_sq s0.le]
    have b1 : 10 / L ≤ 30 * θ := by
      rw [div_le_iff₀ L0]
      calc (10 : ℝ) = 30 * θ * (√x.w / 3) := by rw [hθ]; field_simp; norm_num
        _ ≤ _ := by gcongr
    calc _ = 10 / L * (1 / LastClose.sig x) := by ring
      _ ≤ 30 * θ * (2 * r) := by gcongr
      _ = _ := by ring
  have c3 : c ≤ 1 := c1.trans s1
  have a4 : |(-(c * G))| ^ 3 ≤ (2 + 3 * r ^ 2) ^ 3 * θ := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (c * G) ^ 3 ≤ (1 * ((2 + 3 * r ^ 2) * x.t * θ)) ^ 3 := by gcongr
      _ = (2 + 3 * r ^ 2) ^ 3 * θ * ((x.t : ℝ) ^ 3 * θ ^ 2) := by ring
      _ ≤ (2 + 3 * r ^ 2) ^ 3 * θ * 1 := by gcongr
      _ = _ := mul_one _
  have a5 : |phi 0 * -(c * G) + phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x)| ≤ (6 + 6 * r ^ 2) * θ := by
    set q := 1 / (r * LastClose.sig x) with hq
    have q0 : 0 < q := by positivity
    have e5 : phi 0 * -(c * G) + phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x) = phi 0 * (q * lamT x.n (x.t - 1) x.u - c * G) := by
      rw [hq]; ring
    rw [e5]; exact main_term hn q0.le s1 (phi_pos 0) (by linarith [phi_zero_lt]) θ0 G0 lamT_nonneg c0.le c1 c2 (by linarith) (by linarith) (by linarith) G1
  have k1 := abs_le.1 (a1.trans a3)
  have k2 := abs_le.1 (a2.trans a4)
  have k3 := abs_le.1 a5
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end Locate
