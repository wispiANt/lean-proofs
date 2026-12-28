module

public import FixedProof.Close.PartB
public import FixedProof.Close.Interface

@[expose] public section

/-!
# Theorem 16 (C2) for a given coupling

`theorem16_of_coupling`: choice of the constants. `T = t^ξ`, `x = ϑ t` in the coupling, and every error is a power of
`t` times `exp(-c T)`.
-/

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace LastClose

variable {r : ℕ}

lemma exp_rpow_ge_poly {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → A * t ≤ rexp (c * t ^ ξ) := by
  have hlim : Tendsto (fun t : ℝ => A * t / rexp (c * t ^ ξ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (1 / ξ) / rexp (c * u)) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / ξ) c hc).congr fun u => ?_
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    have h4 := (h1.comp (tendsto_rpow_atTop hξ)).const_mul A
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp]
    rw [← Real.rpow_mul (by linarith), show ξ * (1 / ξ) = 1 by field_simp, Real.rpow_one]
    ring
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨T₀, fun t ht => ?_⟩
  have h := hT₀ t ht
  rw [div_lt_one (Real.exp_pos _)] at h
  exact h.le

lemma decay {B k T : ℝ} (h : B ≤ rexp (k * T)) : B * rexp (-(2 * k * T)) ≤ rexp (-(k * T)) := by
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(2 * k * T))).le
  rwa [← Real.exp_add, show k * T + -(2 * k * T) = -(k * T) by ring] at this

/-- `(t + log 2w)/√w` is small when `log 2w ≥ T` -/
lemma log_div_sqrt_le {t w T : ℝ} (ht : 1 ≤ t) (hw : 0 < w) (hT : 0 ≤ T) (h : T ≤ Real.log (2 * w)) :
    (t + Real.log (2 * w)) / √w ≤ 10 * t * rexp (-(T / 4)) := by
  set L := Real.log (2 * w) with hL
  have hL2 : rexp L = 2 * w := Real.exp_log (by positivity)
  have h1 : rexp (L / 2) / 2 ≤ √w := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (L / 2) = L by push_cast; ring, hL2]; linarith
  have h2 : L ≤ 4 * rexp (L / 4) := by linarith [Real.add_one_le_exp (L / 4)]
  have h3 : rexp (L / 4) * rexp (L / 4) = rexp (L / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : 1 ≤ rexp (L / 4) := Real.one_le_exp (by linarith)
  have h5 : rexp (T / 4) ≤ rexp (L / 4) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.2 hw) (Real.exp_pos _)]
  set E := rexp (L / 4)
  have h6 : t + L ≤ 5 * t * E := by nlinarith
  calc (t + L) * rexp (T / 4) ≤ (5 * t * E) * E := mul_le_mul h6 h5 (Real.exp_pos _).le (by positivity)
    _ = 10 * t * (rexp (L / 2) / 2) := by rw [← h3]; ring
    _ ≤ 10 * t * √w := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- the threshold of the block, with the coupling error -/
lemma block_threshold (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {K : ℕ}
    (hm : |(x.m K : ℝ) - x.w| ≤ r) {C ϑ : ℝ} (hC : 0 < C) (hϑ : 0 < ϑ) :
    lam x (x.m K) * x.z + errF x.n C (ϑ * x.t) (x.m K) / (sig x * ‖prefVec x.n (x.m K)‖) ≤
      (4 + 3 * r * C * (ϑ + 2)) * ((x.t + Real.log (2 * x.w)) / √x.w) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hsg := sig_pos hr x hw
  have hw0 := data_w_pos x
  have hz := data_z_pos hr x hw
  have hsw := Real.sqrt_pos.2 hw0
  obtain ⟨hm0, hmn, -, -, hm1, hm2⟩ := data_m_bounds hr x hw hwr hm
  have hL : 0 ≤ Real.log (2 * x.w) := Real.log_nonneg (by linarith)
  have hn0 : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hmn' : (x.m K : ℝ) < x.n := by exact_mod_cast hmn
  have ht0 : (0 : ℝ) ≤ x.t := Nat.cast_nonneg _
  have hsr := one_div_sig_le hr x hw
  have hV : √x.w / 3 ≤ ‖prefVec x.n (x.m K)‖ := by
    refine (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) |>.trans' (le_abs_self _)
    rw [norm_sq_prefVec hmn.le, div_pow, Real.sq_sqrt hw0.le]
    have h1 : 1 / 4 ≤ 1 - (x.m K : ℝ) / x.n := by
      rw [le_sub_comm, div_le_iff₀ hn0]
      linarith [data_w_le_half_n x]
    have h2 := mul_le_mul hm1 h1 (by norm_num) (by positivity)
    linarith
  have h1 : lam x (x.m K) * x.z ≤ 4 * (x.t / √x.w) := by
    have h2 : lam x (x.m K) ≤ 2 := by
      have := lam_m_sub_one_le hr x hw hwr hm
      have h3 : 4 * (r : ℝ) ^ 2 / x.w ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have h3 : x.z ≤ 2 * (x.t / √x.w) := by
      refine (data_z_le hr x hw).trans ?_
      have h4 : 1 ≤ r * sig x := by
        have h5 := sig_ge hr x hw
        have h6 : 1 / (r : ℝ) ≤ √(1 / (2 * (r : ℝ))) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow, one_pow]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have := mul_le_mul_of_nonneg_left (h6.trans h5) (by linarith : (0 : ℝ) ≤ r)
        rwa [mul_one_div_cancel (by linarith)] at this
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hsw (le_mul_of_one_le_left hsw.le h4)
    calc _ ≤ 2 * (2 * (x.t / √x.w)) := mul_le_mul h2 h3 hz.le (by norm_num)
      _ = _ := by ring
  have h2 : errF x.n C (ϑ * x.t) (x.m K) ≤ C * (ϑ + 2) * (x.t + Real.log (2 * x.w)) := by
    have h3 : Real.log (2 + min (x.m K : ℝ) ((x.n : ℝ) - x.m K)) ≤ 2 * Real.log (2 * x.w) := by
      have h4 : 0 ≤ min (x.m K : ℝ) ((x.n : ℝ) - x.m K) := le_min (Nat.cast_nonneg _) (by linarith)
      have h5 := min_le_left (x.m K : ℝ) ((x.n : ℝ) - x.m K)
      have h6 := (abs_le.1 hm).2
      calc _ ≤ Real.log ((2 * x.w) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    unfold errF
    have h4 : ϑ * x.t + Real.log (2 + min (x.m K : ℝ) ((x.n : ℝ) - x.m K)) ≤
        (ϑ + 2) * (x.t + Real.log (2 * x.w)) := by nlinarith [mul_nonneg hϑ.le hL]
    have := mul_le_mul_of_nonneg_left h4 hC.le
    linarith
  have h3 : errF x.n C (ϑ * x.t) (x.m K) / (sig x * ‖prefVec x.n (x.m K)‖) ≤
      3 * r * C * (ϑ + 2) * ((x.t + Real.log (2 * x.w)) / √x.w) := by
    have hX : 0 ≤ C * (ϑ + 2) * (x.t + Real.log (2 * x.w)) := by positivity
    calc _ ≤ C * (ϑ + 2) * (x.t + Real.log (2 * x.w)) / (sig x * (√x.w / 3)) :=
          div_le_div₀ hX h2 (by positivity) (mul_le_mul_of_nonneg_left hV hsg.le)
      _ = 1 / sig x * (3 * (C * (ϑ + 2)) * ((x.t + Real.log (2 * x.w)) / √x.w)) := by field_simp
      _ ≤ r * (3 * (C * (ϑ + 2)) * ((x.t + Real.log (2 * x.w)) / √x.w)) :=
          mul_le_mul_of_nonneg_right hsr (by positivity)
      _ = _ := by ring
  have h4 : (x.t : ℝ) / √x.w ≤ (x.t + Real.log (2 * x.w)) / √x.w := div_le_div_of_nonneg_right (by linarith) hsw.le
  linarith

/-- the coupling of Proposition 13 for the numbers `x` -/
lemma coup_of {p₀ C : ℝ} (hc : Coupling p₀ C) (hr : 3 ≤ r) (hp₀ : p₀ ≤ 1 / (r : ℝ)) (x : Last.Data r)
    (hw : 8 * (x.t : ℝ) ≤ x.w) {s : ℝ} (hs : 1 ≤ s) :
    ∃ μ : Measure (Finset (Fin x.n) × Eucl x.n), IsCoup x μ (errF x.n C s) (C * rexp (-s)) := by
  obtain ⟨-, -, -, h⟩ := hc
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : p₀ ≤ (x.d : ℝ) / x.n := hp₀.trans (data_p_ge x)
  have h2 : (x.d : ℝ) / x.n ≤ 1 - p₀ := by
    have h4 := data_p_le_three_eighths hr x hw
    have h5 : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3
    unfold Last.Data.p at h4; linarith
  obtain ⟨μ, a1, a2, a3, a4⟩ := h x.n x.d (data_n_pos x) (by have := x.htd; omega) h1 h2
  exact ⟨μ, a1, a2, a3, a4 s hs⟩

/-- **Theorem 16 (C2)**, with the coupling of Proposition 13 as hypothesis. -/
theorem theorem16_of_coupling (hr : 3 ≤ r) {p₀ C ξ : ℝ} (hcoup : Coupling p₀ C) (hp₀ : p₀ ≤ 1 / (r : ℝ))
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ x : Last.Data r, T₀ ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      (∀ (t : ℕ) (F : Finset (Finset (Fin x.n))), (x.t : ℝ) / 2 ≤ t →
        Last.Sized x.d F → Last.Feasible r t F → Last.Shifted F →
        (F.card : ℝ) / x.n.choose x.d ≤ 1 / 2 + rexp (-(c * (x.t : ℝ) ^ ξ))) ∧
      ∀ (K : ℕ) (F : Finset (Finset (Fin x.n))), |(x.m K : ℝ) - x.w| ≤ r →
        Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
        (Last.block x.n x.d (x.m K) K).card ≤ F.card →
        ∃ a : Fin x.n → ℝ, Monotone a ∧ ∑ i, a i = 0 ∧ ∑ i, a i ^ 2 = 1 ∧
          (∀ i, |a i| ≤ rexp (-(c * (x.t : ℝ) ^ ξ))) ∧
          ((symmDiff F (thr x.d a)).card : ℝ) / x.n.choose x.d ≤ rexp (-(c * (x.t : ℝ) ^ ξ)) := by
  have hC := hcoup.2.2.1
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨Cs, α, ε₀, hCs, hα, hε₀, hstab⟩ := HalfBound.stable.{0} hr
  set ϑ : ℝ := 1 / (32 * r * C) with hϑd
  have hϑ : 0 < ϑ := by positivity
  have hϑC : 32 * (r * C * ϑ) = 1 := by rw [hϑd]; field_simp
  set c₁ : ℝ := min (ϑ / 4) (1 / 8) with hc₁d
  have hc₁ : 0 < c₁ := by positivity
  have hc₁a : c₁ ≤ ϑ / 4 := min_le_left _ _
  have hc₁b : c₁ ≤ 1 / 8 := min_le_right _ _
  set c₂ : ℝ := min (c₁ * α / 4) c₁ with hc₂d
  have hc₂ : 0 < c₂ := by positivity
  have hc₂a : 4 * c₂ ≤ c₁ * α := by linarith [min_le_left (c₁ * α / 4) c₁]
  have hc₂b : c₂ ≤ c₁ := min_le_right _ _
  set A : ℝ := 4 + 3 * r * C * (ϑ + 2) with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := 5 + r * C * (2 * ϑ + 24 + 6 * c₂) with hB
  obtain ⟨T1, hT1⟩ := exp_rpow_ge_poly hξ0 16 one_pos
  obtain ⟨T2, hT2⟩ := exp_rpow_ge_poly hξ0 (10 * A + 2 * C + 6 * r * C) hc₁
  obtain ⟨T3, hT3⟩ := exp_rpow_ge_poly hξ0 (1 / ε₀) hc₁
  obtain ⟨T4, hT4⟩ := exp_rpow_ge_poly hξ0 Cs (by positivity : 0 < 2 * c₂)
  obtain ⟨T5, hT5⟩ := exp_rpow_ge_poly hξ0 10 (by positivity : 0 < c₂ / 2)
  obtain ⟨T6, hT6⟩ := exp_rpow_ge_poly hξ0 B (by positivity : 0 < c₂ / 4)
  refine ⟨c₂ / 4, max (max (max T1 T2) (max T3 T4)) (max (max T5 T6) (32 * r * C + 4 * r)), by positivity,
    lt_of_lt_of_le (by positivity) (le_max_of_le_right (le_max_right _ _)), ?_⟩
  intro x hx hlog
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨x1, x2⟩, x3, x4⟩, ⟨x5, x6⟩, x7⟩ := hx
  replace hT1 := hT1 _ x1
  replace hT2 := hT2 _ x2
  replace hT3 := hT3 _ x3
  replace hT4 := hT4 _ x4
  replace hT5 := hT5 _ x5
  replace hT6 := hT6 _ x6
  have hrC : 0 < r * C := by positivity
  have ht1 : (1 : ℝ) ≤ x.t := by exact_mod_cast x.ht
  have hTt : (x.t : ℝ) ^ ξ ≤ x.t := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht1 hξ1
  have hT0 : 1 ≤ (x.t : ℝ) ^ ξ := Real.one_le_rpow ht1 hξ0.le
  generalize (x.t : ℝ) ^ ξ = T at *
  have hw0 := data_w_pos x
  have hw : 8 * (x.t : ℝ) ≤ x.w := by
    have h1 : rexp T ≤ 2 * x.w := by rw [← Real.exp_log (by positivity : 0 < 2 * x.w)]; exact Real.exp_le_exp.2 hlog
    rw [one_mul] at hT1; linarith
  have hrt : 4 * (r : ℝ) ≤ x.t := by linarith
  have hwr : 4 * (r : ℝ) ≤ x.w := by linarith
  set s := ϑ * (x.t : ℝ) with hs
  have hs1 : 1 ≤ s := by
    have := mul_le_mul_of_nonneg_left (by linarith : 32 * r * C ≤ x.t) hϑ.le
    linarith
  have hslack : r * (C * (2 * s + 1)) ≤ x.t / 8 := by
    have : 32 * (r * C * s) = x.t := by rw [hs]; linear_combination (x.t : ℝ) * hϑC
    linarith
  obtain ⟨μ, hc⟩ := coup_of hcoup hr hp₀ x hw hs1
  set ε := rexp (-(c₁ * T)) with hε
  have hsT : 4 * (c₁ * T) ≤ s := by
    have h1 : c₁ * T ≤ ϑ / 4 * x.t := mul_le_mul hc₁a hTt (by linarith) (by positivity)
    linarith
  have hcT : 0 < c₁ * T := by positivity
  set E := rexp (-(2 * c₁ * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hη : C * rexp (-s) ≤ C * E := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC.le
  have hh : ‖tilt x C s‖ ≤ 3 * r * C * E := (norm_tilt_le hr x hw hC (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
  have hEε : (10 * A + 2 * C + 6 * r * C) * x.t * E ≤ ε := decay hT2
  have hEt : (2 * C + 6 * r * C) * E ≤ (2 * C + 6 * r * C) * x.t * E := by
    have : (2 * C + 6 * r * C) * 1 ≤ (2 * C + 6 * r * C) * x.t := mul_le_mul_of_nonneg_left ht1 (by positivity)
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_right this hE0.le
  have hAE : 0 ≤ 10 * A * x.t * E := by positivity
  have hη0 : 0 ≤ C * rexp (-s) := by positivity
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsmall : 2 * (C * rexp (-s)) + 2 * ‖tilt x C s‖ ≤ ε := by linarith
  have hh1 : ‖tilt x C s‖ ≤ 1 := by linarith [norm_nonneg (tilt x C s)]
  have hc₂T : c₂ * T ≤ c₁ * T := mul_le_mul_of_nonneg_right hc₂b (by linarith)
  have hc₂T0 : 0 < c₂ * T := by positivity
  refine ⟨fun t F ht h1 h2 h3 => ?_, fun K F hm h1 h2 h3 hF => ?_⟩
  · have h4 := (part_a hr x hw hC (by linarith) hslack hrt hh1 hc ht h1 h2 h3).2
    have h5 : ε ≤ rexp (-(c₂ / 4 * T)) := Real.exp_le_exp.2 (by linarith)
    unfold dens at h4
    linarith
  · set l := A * ((x.t + Real.log (2 * x.w)) / √x.w) with hl
    have hL0 : 0 ≤ Real.log (2 * x.w) := by linarith
    have hl1 : l ≤ 10 * A * x.t * E := by
      have h4 := log_div_sqrt_le ht1 hw0 (by linarith) hlog
      have h5 : rexp (-(T / 4)) ≤ E := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right hc₁b (by linarith : 0 ≤ T); linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 10 * (x.t : ℝ))
      have h7 := mul_le_mul_of_nonneg_left (h4.trans h6) hA0.le
      linarith
    set q := rexp (-(c₂ * T)) with hq
    set τ := rexp (-(c₂ / 2 * T)) with hτ
    have hqτ : 10 * q ≤ τ := by
      have h4 := decay (B := 10) (k := c₂ / 2) (T := T) (by linarith)
      rwa [show 2 * (c₂ / 2) * T = c₂ * T by ring] at h4
    have hqε : Cs * ε ^ α ≤ q ^ 2 := by
      have h4 : ε ^ α ≤ rexp (-(2 * (2 * c₂) * T)) := by
        rw [hε, ← Real.exp_mul]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hc₂a (by linarith : 0 ≤ T)
        linarith
      have h5 := decay (B := Cs) (k := 2 * c₂) (T := T) (by
        have := mul_le_mul_of_nonneg_left ht1 hCs.le
        linarith)
      have h6 : q ^ 2 = rexp (-(2 * c₂ * T)) := by rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h6]
      exact (mul_le_mul_of_nonneg_left h4 hCs.le).trans h5
    have hεε : ε ≤ ε₀ := by
      have h4 : 1 / ε₀ ≤ rexp (c₁ * T) := by
        have := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 1 / ε₀)
        linarith
      rw [hε, Real.exp_neg]
      exact inv_le_of_inv_le₀ hε₀ (by rwa [one_div] at h4)
    have hlog1 : Real.log (1 / τ) = c₂ / 2 * T := by
      rw [hτ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hτ0 : 0 < τ := Real.exp_pos _
    have hτ1 : τ < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := part_b hr x hw hwr hC (by linarith) hslack hrt hh1 hc hη0
      (fun S hS => hstab (Eucl x.n) S hS) hm (l := l) (by positivity)
      (block_threshold hr x hw hwr hm hC hϑ) (Real.exp_pos _) hεε (by linarith) (Real.exp_pos _).le hqε hqτ
      hτ0 hτ1 h1 h2 h3 hF
    refine ⟨a, a1, a2, a3, fun i => (a4 i).trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
    have h4 : B * x.t * τ ≤ rexp (-(c₂ / 4 * T)) := by
      have := decay hT6
      rwa [show 2 * (c₂ / 4) * T = c₂ / 2 * T by ring] at this
    refine le_trans ?_ h4
    unfold dens at a5
    refine a5.trans ?_
    rw [hlog1]
    have h5 : ε ≤ τ := Real.exp_le_exp.2 (by linarith)
    have h6 : 2 * s + 24 + 12 * (c₂ / 2 * T) ≤ (2 * ϑ + 24 + 6 * c₂) * x.t := by
      have := mul_le_mul_of_nonneg_left hTt hc₂.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ r * C * τ)
    have h8 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 5 * τ)
    rw [hB]
    linarith
end LastClose
