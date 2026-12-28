module

public import FixedProof.Corner.MainPar

@[expose] public section

/-! Lemma 1: bounds for the parameters, and the link to `LargeT.Par`. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

theorem ev_et (r : ℕ) {δ : ℝ} (hδ : 0 < δ) : Ev r fun P =>
    0 < P.sg ∧ P.sg ≤ P.ep ∧ P.ep ≤ P.et ∧ P.et ≤ δ ∧ P.ep ^ 2 = P.sg ∧ P.et ^ 2 = P.ep := by
  refine ⟨min 1 (δ ^ 4), by positivity, fun P hP => ?_⟩
  have h0 := P.sg0
  have h1 := hP.trans (min_le_left _ _)
  have h2 := hP.trans (min_le_right _ _)
  have e1 : P.ep ^ 2 = P.sg := Real.sq_sqrt h0.le
  have p1 : 0 < P.ep := Real.sqrt_pos.mpr h0
  have e2 : P.et ^ 2 = P.ep := Real.sq_sqrt p1.le
  have p2 : 0 < P.et := Real.sqrt_pos.mpr p1
  have l1 : P.ep ≤ 1 := by by_contra h; push Not at h; nlinarith
  have l2 : P.et ≤ 1 := by by_contra h; push Not at h; nlinarith
  refine ⟨h0, by nlinarith, by nlinarith, ?_, e1, e2⟩
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hδ.le ?_
  calc P.et ^ 4 = (P.et ^ 2) ^ 2 := by ring
    _ = P.sg := by rw [e2, e1]
    _ ≤ _ := h2

theorem ev_sg (r : ℕ) {δ : ℝ} (hδ : 0 < δ) : Ev r fun P => P.sg ≤ δ := ⟨δ, hδ, fun _ h => h⟩

theorem ev_t (r : ℕ) (K : ℝ) : Ev r fun P => K ≤ P.t := by
  refine ⟨1 / (|K| + 1), by positivity, fun P hP => ?_⟩
  have h1 := P.t_sg
  have h0 := P.sg0
  have hk : 0 < |K| + 1 := by positivity
  rw [le_div_iff₀ hk] at hP
  have h2 : P.sg ≤ 1 := by nlinarith [abs_nonneg K]
  have ht := P.t0
  have h3 : P.sg ^ 3 * P.t ≤ P.sg * P.t := by
    have : P.sg ^ 3 ≤ P.sg := by nlinarith [mul_le_one₀ h2 h0.le h2]
    gcongr
  have h4 : 1 ≤ P.sg * P.t := h1.trans h3
  have h5 : |K| + 1 ≤ P.t := by
    calc |K| + 1 ≤ (|K| + 1) * (P.sg * P.t) := le_mul_of_one_le_right hk.le h4
      _ = (P.sg * (|K| + 1)) * P.t := by ring
      _ ≤ 1 * P.t := by gcongr
      _ = _ := one_mul _
  linarith [le_abs_self K]

namespace Dat
variable (P : Dat r)
include P

theorem ra1 : 0 < 1 - r * P.a := by
  have h := P.a0; have hr := P.r3
  have : P.a * ∑ i ∈ range r, P.ρ ^ i = 1 := by
    rw [P.ha, pa]
    refine inv_mul_cancel₀ (sum_pos (fun i _ => ?_) ⟨0, mem_range.mpr (by omega)⟩).ne'
    have := P.rho1; positivity
  have h2 : (r:ℝ) < ∑ i ∈ range r, P.ρ ^ i := by
    calc (r:ℝ) = ∑ i ∈ range r, (1:ℝ) := by simp
      _ < _ := sum_lt_sum (fun i _ => one_le_pow₀ P.rho1.le) ⟨1, mem_range.mpr (by omega), by simpa using P.rho1⟩
  nlinarith

theorem w0 : 0 < P.w := by
  have h1 := P.wt; have h2 := P.ra1; have h3 := P.t0
  by_contra h; push Not at h
  have := mul_nonpos_of_nonpos_of_nonneg h h2.le
  linarith

theorem tw : (P.t:ℝ) ≤ P.w := by
  have h1 := P.wt; have h2 := P.a0; have h3 := P.w0; have := P.r0
  have : 0 ≤ P.w * (r * P.a) := by positivity
  linarith

theorem b_bounds : 1 / r < P.b ∧ P.b < 1 := by
  have hr := P.r3
  have hρ := P.rho1
  have hρ0 : 0 < P.ρ := by linarith
  have e : P.b = pa r P.ρ⁻¹ := by rw [P.hb, P.ha, pb_eq (by omega) hρ0]
  have h1 : 0 < P.ρ⁻¹ := by positivity
  have h2 : P.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h3 : ∑ i ∈ range r, P.ρ⁻¹ ^ i < r := by
    calc _ < ∑ i ∈ range r, (1:ℝ) := sum_lt_sum (fun i _ => pow_le_one₀ h1.le h2.le)
          ⟨1, mem_range.mpr (by omega), by simpa using h2⟩
      _ = r := by simp
  have h4 : 1 < ∑ i ∈ range r, P.ρ⁻¹ ^ i := by
    have : ∑ i ∈ range 2, P.ρ⁻¹ ^ i ≤ ∑ i ∈ range r, P.ρ⁻¹ ^ i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => by positivity
    rw [sum_range_succ, sum_range_one] at this
    simp only [pow_zero, pow_one] at this; linarith
  rw [e, pa]
  exact ⟨by rw [one_div]; exact inv_strictAnti₀ (by linarith) h3, inv_lt_one_of_one_lt₀ h4⟩

theorem wn : P.w < P.n := by
  have h1 := P.right_eq; have h2 := P.b_bounds.1; have := P.t0; have := P.u0; have := P.r0
  by_contra hcon; push Not at hcon
  have h3 := mul_nonpos_of_nonpos_of_nonneg (by linarith : P.n - P.w ≤ 0) (by linarith : 0 ≤ P.b - 1 / r)
  have : 0 < (r * P.d - P.n + P.t) / (r:ℝ) := div_pos (by linarith) (by linarith)
  linarith

/-- the exact lemmas of `LargeT` apply -/
theorem toPar : ∃ c, LargeT.Par r c P.n P.t P.d P.ρ P.a P.b P.w := by
  have hρ := P.rho1
  have hρ0 : 0 < P.ρ := by linarith
  have h1 := P.a0
  have h2 := P.ra1
  obtain ⟨h3, h4⟩ := P.b_bounds
  have hr := P.r0
  have h5 : 0 < r * P.b - 1 := by
    rw [div_lt_iff₀ hr] at h3; linarith
  have n0 := P.n0
  have h6 : 0 < (P.n - P.w) / P.n := div_pos (by linarith [P.wn]) n0
  have h7 : 0 < (r * P.d + P.t - P.n) / (P.n:ℝ) := div_pos (by linarith [P.u0, P.t0]) n0
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (min (min (P.ρ - 1) (1 / P.ρ)) (min P.a (1 - r * P.a))) (min (r * P.b - 1) (1 - P.b)))
    (min ((P.n - P.w) / P.n) ((r * P.d + P.t - P.n) / (P.n:ℝ))) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc]
    refine lt_min (lt_min (lt_min (lt_min (by linarith) (by positivity)) (lt_min h1 h2)) (lt_min h5 (by linarith))) (lt_min h6 h7)
  have k0 : c ≤ min (min (min (P.ρ - 1) (1 / P.ρ)) (min P.a (1 - r * P.a))) (min (r * P.b - 1) (1 - P.b)) ∧
      c ≤ min ((P.n - P.w) / P.n) ((r * P.d + P.t - P.n) / (P.n:ℝ)) := by
    rw [hc]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have k := le_min_iff.mp k0.1
  have k4 := le_min_iff.mp k0.2
  rw [le_div_iff₀ n0, le_div_iff₀ n0] at k4
  have k1 := le_min_iff.mp (le_min_iff.mp k.1).1
  have k2 := le_min_iff.mp (le_min_iff.mp k.1).2
  have k3 := le_min_iff.mp k.2
  refine ⟨c, P.r3, c0, by have := P.t3; omega, by linarith, ?_, P.ha, P.hb, k2.1, by linarith, by linarith, by linarith,
    P.wt, P.wd, ?_, k4.1, k4.2⟩
  · have := k1.2
    rw [le_div_iff₀ hρ0] at this
    rw [le_div_iff₀ c0]; linarith
  · have := P.w0
    calc c * P.w ≤ (1 - r * P.a) * P.w := by gcongr; linarith
      _ = P.t := by rw [mul_comm]; exact P.wt

end Dat

theorem L_bound {r S C K y h e : ℝ} (hr0 : 0 < r) (S1 : 1 / 3 ≤ S) (hC0 : 0 < C) (y0 : 0 < y) (y1 : y ≤ 1) (hh : 0 < h)
    (ysq : y ^ 2 ≤ 16 * h ^ 2) (eA : |e - S * y| ≤ C * (16 * h ^ 2)) (heh : |e - h| ≤ 64 * C * h ^ 2)
    (hK : 16 * r + 240 * r * C ≤ K) : |r * Real.log (1 + y) - 2 * h / (2 * S / r)| ≤ K * h ^ 2 := by
  have e2 : r * Real.log (1 + y) - 2 * h / (2 * S / r) = r * (Real.log (1 + y) - y) + r / S * (S * y - h) := by
    field_simp; ring
  have e3 : |Real.log (1 + y) - y| ≤ 16 * h ^ 2 := by
    refine le_trans ?_ ysq
    have u1 := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
    have u2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y by linarith)
    have u3 : 1 - (1 + y)⁻¹ = y - y ^ 2 / (1 + y) := by field_simp; ring
    have u4 : y ^ 2 / (1 + y) ≤ y ^ 2 := div_le_self (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have e4 : |S * y - h| ≤ 80 * C * h ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp eA
    obtain ⟨b1, b2⟩ := abs_le.mp heh
    rw [abs_le]; constructor <;> linarith
  have S0 : 0 < S := by linarith
  have e5 : r / S ≤ 3 * r := by rw [div_le_iff₀ S0]; nlinarith
  have e6 : |r * (Real.log (1 + y) - y)| ≤ r * (16 * h ^ 2) := by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul_of_nonneg_left e3 hr0.le
  have e7 : |r / S * (S * y - h)| ≤ 3 * r * (80 * C * h ^ 2) := by
    rw [abs_mul, abs_of_pos (div_pos hr0 S0)]
    exact mul_le_mul e5 e4 (abs_nonneg _) (by linarith)
  have e8 := mul_le_mul_of_nonneg_right hK (sq_nonneg h)
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem w_bd1 {r C K h e w T t : ℝ} (hr0 : 0 < r) (hC0 : 0 < C) (hh : 0 < h) (w0 : 0 < w) (_T0 : 0 < T) (hT : T = t / r)
    (lw : w * e = T) (heh : |e - h| ≤ 64 * C * h ^ 2) (CK : 64 * C ≤ K) : |w - t / (r * h)| ≤ K * h * w := by
  have e1 : t / (r * h) = w * e / h := by rw [lw, hT]; field_simp
  have e2 : w - w * e / h = w * ((h - e) / h) := by field_simp
  rw [e1, e2, abs_mul, abs_of_pos w0, abs_div, abs_of_pos hh, abs_sub_comm]
  have h1 : |e - h| / h ≤ 64 * C * h := by rw [div_le_iff₀ hh]; linarith
  have h2 : 64 * C * h ≤ K * h := mul_le_mul_of_nonneg_right CK hh.le
  have := mul_le_mul_of_nonneg_left (h1.trans h2) w0.le
  linarith

theorem w_bd2 {C h w n : ℝ} (hC0 : 0 < C) (hh : 0 < h) (w0 : 0 < w) (Ch : 64 * C * h ≤ 1 / 100)
    (wC : w * (1 - 64 * C * h) ≤ n / 2) : w ≤ (1 / 2 + 128 * C * h) * n := by
  have h0 := mul_pos hC0 hh
  have h1 : 1 ≤ (1 - 64 * C * h) * (1 + 256 * C * h) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 w0.le
  have h3 := mul_le_mul_of_nonneg_right wC (show 0 ≤ 1 + 256 * C * h by linarith)
  linarith

theorem w_bd3 {r K s t w h : ℝ} (hr0 : 0 < r) (hs : 0 ≤ s) (wh : t / (2 * r) ≤ w * h) (ts : 1 ≤ s ^ 3 * t)
    (h2 : 2 * r ≤ K) (w0 : 0 < w) (hh : 0 < h) : 1 ≤ K * s ^ 3 * (w * h) := by
  have h1 := mul_le_mul_of_nonneg_left wh (pow_nonneg hs 3)
  have h3 : s ^ 3 * (t / (2 * r)) * (2 * r) = s ^ 3 * t := by field_simp
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * r by linarith)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ s ^ 3 * (w * h) by positivity)
  linarith

theorem w_bd4 {r K s t w h l : ℝ} (hr0 : 0 < r) (hs : 0 ≤ s) (wh : t / (2 * r) ≤ w * h) (hl : l ≤ 2 * (s ^ 2 * (t * h)))
    (h2 : 4 * r ≤ K) (w0 : 0 < w) (hh : 0 < h) : l ≤ K * s ^ 2 * (w * h ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wh hh.le) (show 0 ≤ s ^ 2 * (4 * r) by positivity)
  have h3 : s ^ 2 * (4 * r) * (t / (2 * r) * h) = 2 * (s ^ 2 * (t * h)) := by field_simp; ring
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ s ^ 2 * (w * h ^ 2) by positivity)
  linarith

theorem w_bd5 {K s w y : ℝ} (w0 : 0 < w) (hK : 0 < K) (hy : 0 ≤ y) (hl : Real.log w ≤ 2 * (s ^ 2 * y))
    (h1 : 120 * s ^ 2 * K ≤ 1) : Real.exp (-(y / K)) ≤ (w ^ 60)⁻¹ := by
  rw [← Real.exp_log (show 0 < w ^ 60 by positivity), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow, neg_le_neg_iff,
    le_div_iff₀ hK]
  have h2 := mul_le_mul_of_nonneg_right h1 hy
  have h3 := mul_le_mul_of_nonneg_right hl hK.le
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
theorem dat_bounds (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P =>
    0 < P.h ∧ P.h ≤ P.sg ∧ |1 / r - P.a - P.h| ≤ C * P.h ^ 2 ∧ |P.b - 1 / r - P.h| ≤ C * P.h ^ 2 ∧
    |P.L - 2 * P.h / P.v| ≤ C * P.h ^ 2 ∧ |P.w - P.t / (r * P.h)| ≤ C * P.h * P.w ∧
    P.w ≤ (1 / 2 + C * P.h) * P.n ∧ (1 - C * P.h) * P.w ≤ P.n - P.w ∧
    P.t ≤ P.w ∧ P.w ≤ (P.t : ℝ) ^ 2 ∧ 1 ≤ P.sg ^ 3 * P.t ∧ 1 ≤ C * P.sg ^ 3 * (P.w * P.h) ∧
    Real.log P.w ≤ C * P.sg ^ 2 * (P.w * P.h ^ 2) ∧ Real.exp (-(P.t * P.h / C)) ≤ P.chi := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, Ev.of fun P => absurd P.r3 hr⟩
  obtain ⟨C, s, hC, hs, -, hsol⟩ := solve hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (r - 1) / (2 * r) := ⟨_, rfl⟩
  have S1 : 1 / 3 ≤ S := by rw [hS, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have S2 : S ≤ 1 / 2 := by rw [hS, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [← hS] at hsol
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 300 * r * C := ⟨_, rfl⟩
  have hrC : r ≤ r * C := le_mul_of_one_le_right hr0.le hC
  have hCr : 3 * C ≤ r * C := mul_le_mul_of_nonneg_right hr' (by linarith)
  have K1 : 900 ≤ K := by rw [hK]; linarith only [hCr, hC]
  refine ⟨K, by linarith, min s (1 / (1000 * K)), by positivity, fun P hP => ?_⟩
  have hh := P.h0
  have hhs := P.sg_h
  have hsg := P.sg0
  have hs1 := hP.trans (min_le_left _ _)
  have hs2 : P.sg * (1000 * K) ≤ 1 := by
    have := hP.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hs3 : P.h * (1000 * K) ≤ 1 := le_trans (by gcongr) hs2
  obtain ⟨y4, eA, eB⟩ := (hsol P.n P.d P.t P.t3 P.d1 P.dn P.hu (hhs.trans hs1)).2 P rfl rfl rfl
  clear hsol
  obtain ⟨y, hy⟩ : ∃ y, y = P.ρ - 1 := ⟨_, rfl⟩
  have y0 : 0 < y := by linarith [P.rho1]
  rw [← hy] at y4 eA eB
  beta_reduce
  have hn := P.h_eq
  have two := P.two_t
  have th1 : Real.log P.t ≤ P.sg ^ 2 * (P.t * P.h) := P.log_le
  generalize P.h = h at *
  have ysq : y ^ 2 ≤ 16 * h ^ 2 := by
    have := pow_le_pow_left₀ y0.le y4 2; rw [mul_pow] at this; linarith only [this]
  have eA := eA.trans (mul_le_mul_of_nonneg_left ysq (by linarith))
  have eB := eB.trans (mul_le_mul_of_nonneg_left ysq (by linarith))
  obtain ⟨e, he⟩ : ∃ e, e = 1 / r - P.a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = P.b - 1 / r := ⟨_, rfl⟩
  have lw := P.left_eq
  have rw' := P.right_eq
  rw [← he] at eA lw ⊢
  rw [← hf] at eB rw' ⊢
  have w0 := P.w0
  have n0 := P.n0
  have t0 := P.t0
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = P.t / r := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have ht2 : T ≤ h * P.n / 2 := by rw [hT, div_le_div_iff₀ hr0 (by norm_num)]; linarith only [two]
  have huT : (r * P.d - P.n + P.t) / r = h * P.n - T := by rw [hT]; field_simp; linarith
  rw [huT] at rw'
  rw [← hT] at lw
  have f0 : 0 < f := by rw [hf]; linarith [P.b_bounds.1]
  have wn := P.wn
  have hef : |f - e| ≤ 32 * C * h ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp eA; obtain ⟨a3, a4⟩ := abs_le.mp eB
    rw [abs_le]; constructor <;> linarith
  have hfh : |f - h| ≤ 32 * C * h ^ 2 := by
    have e1 : f - h = (P.w / P.n) * (f - e) := by field_simp; linarith
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    have : P.w / P.n ≤ 1 := by rw [div_le_one n0]; exact wn.le
    calc _ ≤ 1 * |f - e| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hef
  have heh : |e - h| ≤ 64 * C * h ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp hef; obtain ⟨a3, a4⟩ := abs_le.mp hfh
    rw [abs_le]; constructor <;> linarith
  have hC0 : 0 < C := by linarith
  have h2p : 0 < h ^ 2 := by positivity
  have hy1 : y ≤ 1 := by
    have : h * (1000 * 1) ≤ h * (1000 * K) := by gcongr; linarith
    linarith
  have Ch : 64 * C * h ≤ 1 / 100 := by
    have : 300 * 3 * C * h ≤ K * h := by rw [hK]; gcongr
    linarith
  obtain ⟨b1, b2⟩ := abs_le.mp heh
  have eh1 : h - e ≤ 64 * C * h * h := by linarith
  have eh0 : 64 * C * h * h ≤ 1 / 100 * h := mul_le_mul_of_nonneg_right Ch hh.le
  have eh2 : 99 / 100 * h ≤ e := by linarith
  have eh3 : e ≤ 101 / 100 * h := by linarith
  have CK : 64 * C ≤ K := by rw [hK]; linarith only [hCr, hC]
  have CK2 : 128 * C ≤ K := by rw [hK]; linarith only [hCr, hC]
  have wC : P.w * (1 - 64 * C * h) ≤ P.n / 2 := by
    have : P.w * (h * (1 - 64 * C * h)) ≤ P.w * e := by gcongr; linarith
    have : h * (P.w * (1 - 64 * C * h)) ≤ h * (P.n / 2) := by linarith
    exact le_of_mul_le_mul_left this hh
  have wh : P.t / (2 * r) ≤ P.w * h := by
    have : P.w * e ≤ P.w * (101 / 100 * h) := by gcongr
    have : P.t / (2 * r) = T / 2 := by rw [hT]; ring
    linarith
  have tsg := P.t_sg
  have sg1 : P.sg ≤ 1 := by
    have := mul_le_mul_of_nonneg_left K1 hsg.le; linarith only [this, hs2, hsg]
  have wt2 : P.w ≤ (P.t:ℝ) ^ 2 := by
    have h1 := P.log_t
    have h2 : P.sg ^ 2 * (P.t * h) ≤ 1 * (P.t * h) := by gcongr; exact pow_le_one₀ hsg.le sg1
    have h3 : P.w * (99 / 100 * h) ≤ T := by rw [← lw]; gcongr
    have h4 : T * r = P.t := by rw [hT]; field_simp
    have h5 : T * 3 ≤ P.t := by rw [← h4]; gcongr
    have h6 : P.w * h ≤ (P.t:ℝ) ^ 2 * h := by
      have h7 : 1 ≤ P.t * h := by linarith only [h1, h2, th1]
      have h8 := mul_le_mul_of_nonneg_left h7 t0.le
      linarith only [h3, h5, h8]
    exact le_of_mul_le_mul_right h6 hh
  have lw2 : Real.log P.w ≤ 2 * Real.log P.t := by
    rw [← Real.log_rpow t0]
    refine Real.log_le_log w0 (by rw [Real.rpow_two]; exact wt2)
  refine ⟨hh, hhs, heh.trans (by gcongr), hfh.trans (by gcongr; linarith), ?_, ?_, ?_, ?_, P.tw, wt2, tsg, ?_, ?_, ?_⟩
  · have hL : P.L = r * Real.log (1 + y) := by unfold Dat.L; rw [hy, show 1 + (P.ρ - 1) = P.ρ by ring]
    have hv : P.v = 2 * S / r := by unfold Dat.v; rw [hS]; field_simp
    have hK' : 16 * r + 240 * r * C ≤ K := by rw [hK]; linarith only [hrC, hr0]
    rw [hL, hv]
    exact L_bound hr0 (by linarith only [S1]) hC0 y0 hy1 hh ysq eA heh hK'
  · exact w_bd1 hr0 hC0 hh w0 T0 hT lw heh CK
  · refine (w_bd2 (n := P.n) hC0 hh w0 Ch wC).trans ?_
    have := mul_le_mul_of_nonneg_right CK2 hh.le
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) n0.le
  · have h1 : 128 * C * h * P.w ≤ K * h * P.w := by gcongr
    linarith only [h1, wC]
  · exact w_bd3 hr0 hsg.le wh tsg (by rw [hK]; linarith only [hrC, hr0]) w0 hh
  · exact w_bd4 hr0 hsg.le wh (by linarith only [lw2, th1]) (by rw [hK]; linarith only [hrC, hr0]) w0 hh
  · have h1 : 120 * P.sg ^ 2 * K ≤ 1 := by
      have : P.sg ^ 2 * K ≤ P.sg * K := by
        have : P.sg ^ 2 ≤ P.sg := by rw [sq]; exact mul_le_of_le_one_left hsg.le sg1
        gcongr
      linarith only [this, hs2]
    exact w_bd5 w0 (by linarith only [K1]) (mul_pos t0 hh).le (by linarith only [lw2, th1]) h1

end Corner
