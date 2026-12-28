module

public import FixedProof.Close.GaussAux
public import FixedProof.Close.Lemma14
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Scalar estimates for Theorem 15
-/

open Real Set

namespace LastClose

open HalfBound (Phi Phi_pos)

lemma log_two_add_div_anti {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log (2 + y) / y ≤ Real.log (2 + x) / x := by
  let f : ℝ → ℝ := fun u => Real.log (2 + u) / u
  have hf : ∀ u : ℝ, 1 ≤ u →
      HasDerivAt f ((u / (2 + u) - Real.log (2 + u)) / u ^ 2) u := by
    intro u hu
    have h2 : 0 < 2 + u := by linarith
    have hu0 : u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u => Real.log (2 + u)) ((2 + u)⁻¹) u := by
      have := (Real.hasDerivAt_log h2.ne').comp u ((hasDerivAt_id u).const_add 2)
      exact this.congr_deriv (by ring)
    exact (h1.div (hasDerivAt_id u) hu0).congr_deriv (by simp only [id]; field_simp)
  have hanti : AntitoneOn f (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · intro u hu; exact (hf u hu).continuousAt.continuousWithinAt
    · intro u hu; exact (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 ≤ u := interior_subset hu
      rw [(hf u hu1).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hlog3 : 1 ≤ Real.log (2 + u) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9; linarith
      have hfrac : u / (2 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  exact hanti hx (hx.trans hxy) hxy

lemma young_fourth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ 4 / 4 + 3 * b ^ (4 / 3 : ℝ) / 4 := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (1 / 4 : ℝ)) (w₂ := (3 / 4 : ℝ))
    (p₁ := a ^ 4) (p₂ := b ^ (4 / 3 : ℝ))
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have h1 : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]; norm_num
  have h2 : (b ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = b := by
    rw [← Real.rpow_mul hb]; norm_num
  rw [h1, h2] at h; linarith

lemma rpow_four_thirds_le {x : ℝ} (hx : 0 ≤ x) : x ^ (4 / 3 : ℝ) ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · have : x ^ (4 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx h (by norm_num)
    linarith [sq_nonneg x]
  · have : x ^ (4 / 3 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_two] at this; linarith

/-- Step (1) of Theorem 15: `e j ≤ C β (t + u j / n)` for `1 ≤ j < n`. -/
lemma error_bound_all_cuts {r : ℕ} (x : Last.Data r) {C₀ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₂ : 0 < C₂)
    (hw16 : 16 ≤ x.w) {j : ℕ} (hjn : j < x.n) :
    C₀ * (C₂ * Real.log (2 * x.w) + Real.log (2 + min (j : ℝ) ((x.n : ℝ) - j))) ≤
      2 * C₀ * (C₂ + 2) * (Real.log (2 * x.w) / x.t) * ((x.t : ℝ) + x.u * j / x.n) := by
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hw0 := data_w_pos x
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjn' : (j : ℝ) < x.n := by exact_mod_cast hjn
  have hq : 0 ≤ (x.u : ℝ) * j / x.n := by positivity
  set L := Real.log (2 * x.w) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hpos : 0 < 2 + min (j : ℝ) ((x.n : ℝ) - j) := by
    have := le_min hj0 (by linarith : (0 : ℝ) ≤ (x.n : ℝ) - j)
    linarith
  -- it is enough to bound the logarithms
  suffices h : C₂ * L + Real.log (2 + min (j : ℝ) ((x.n : ℝ) - j)) ≤
      2 * (C₂ + 2) * (L / x.t * ((x.t : ℝ) + x.u * j / x.n)) by
    have := mul_le_mul_of_nonneg_left h hC₀.le
    linarith
  have e1 : L / x.t * ((x.t : ℝ) + x.u * j / x.n) = L + L / x.t * (x.u * j / x.n) := by field_simp
  rw [e1]
  rcases le_or_gt (j : ℝ) (4 * x.w) with hc | hc
  · have h1 : Real.log (2 + min (j : ℝ) ((x.n : ℝ) - j)) ≤ 2 * L := by
      calc _ ≤ Real.log ((2 * x.w) ^ 2) :=
            Real.log_le_log hpos (by nlinarith [min_le_left (j : ℝ) ((x.n : ℝ) - j)])
        _ = 2 * L := by rw [Real.log_pow, ← hL]; norm_num
    have h2 : 0 ≤ (C₂ + 2) * (L / x.t * (x.u * j / x.n)) := by positivity
    have h3 : 0 ≤ C₂ * L := by positivity
    linarith
  · have hw_eq : x.w * (2 * (x.t : ℝ) + x.u) = x.n * x.t := by
      unfold Last.Data.w; field_simp
    have hu2 : 2 * (x.t : ℝ) ≤ x.u := by
      have : 4 * x.w * x.t ≤ x.n * x.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hw0
      linarith
    have h1 : (x.t : ℝ) * (j / x.w) ≤ 2 * (x.u * j / x.n) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hw0 hn]
      have : (x.t : ℝ) * x.n ≤ 2 * x.u * x.w := by
        have := mul_le_mul_of_nonneg_left hu2 hw0.le
        linarith
      have := mul_le_mul_of_nonneg_left this hj0
      linarith
    have h2 : 1 ≤ (j : ℝ) / x.w := (one_le_div hw0).2 (by linarith)
    have h3 : Real.log (2 + min (j : ℝ) ((x.n : ℝ) - j)) ≤ (j : ℝ) / x.w * L := by
      have h4 := log_two_add_div_anti (by linarith : (1 : ℝ) ≤ x.w) (by linarith : x.w ≤ j)
      rw [div_le_iff₀ (by linarith)] at h4
      calc _ ≤ Real.log (2 + j) := Real.log_le_log hpos (by linarith [min_le_left (j : ℝ) ((x.n : ℝ) - j)])
        _ ≤ (j : ℝ) / x.w * Real.log (2 + x.w) := by
          linarith [show (j : ℝ) / x.w * Real.log (2 + x.w) = Real.log (2 + x.w) / x.w * j by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity)
    have h5 : (j : ℝ) / x.w * L ≤ 2 * (L / x.t * (x.u * j / x.n)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L / x.t)
      have e2 : L / x.t * ((x.t : ℝ) * (j / x.w)) = (j : ℝ) / x.w * L := by field_simp
      rw [e2] at this; linarith
    have h6 : 0 ≤ C₂ * L := by positivity
    have h7 : 0 ≤ L / x.t * (x.u * j / x.n) := by positivity
    have h8 : 0 ≤ C₂ * (L / x.t * (x.u * j / x.n)) := by positivity
    linarith

/-- the absorption `C δ s^{1/4} ≤ s/2 + C' δ^{4/3}` of step (3), with `δ = β^{3/4}` -/
lemma absorb {A L β W s : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) (hA : A * β ≤ 1 / 2)
    (hW : W ≤ β ^ (1 / 4 : ℝ)) (hs : 0 ≤ s) :
    1 - (A + 1 + L ^ 2 + L) * β ≤ (1 - A * β) * (1 + s) - L * (s ^ (1 / 4 : ℝ) + W) * β ^ (3 / 4 : ℝ) := by
  set δ := β ^ (3 / 4 : ℝ) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hβ _
  have h1 := young_fourth (a := (2 * s) ^ (1 / 4 : ℝ)) (b := (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (L * δ))
    (by positivity) (by positivity)
  have h2 : (2 * s) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (L * δ)) = L * δ * s ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hs]
    have : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    linear_combination (L * δ * s ^ (1 / 4 : ℝ)) * this
  have h3 : ((2 * s) ^ (1 / 4 : ℝ)) ^ 4 = 2 * s := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (L * δ)) ^ (4 / 3 : ℝ) ≤ (1 + L ^ 2) * β := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hL hδ0.le]
    have e1 : δ ^ (4 / 3 : ℝ) = β := by rw [hδ, ← Real.rpow_mul hβ.le]; norm_num
    have e2 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 / 3 : ℝ) ≤ 1 := by
      rw [← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    rw [e1]
    calc _ ≤ 1 * (L ^ (4 / 3 : ℝ) * β) := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ 1 * ((1 + L ^ 2) * β) := by
        have := rpow_four_thirds_le hL
        gcongr
      _ = _ := one_mul _
  have h5 : W * δ ≤ β := by
    calc W * δ ≤ β ^ (1 / 4 : ℝ) * δ := mul_le_mul_of_nonneg_right hW hδ0.le
      _ = β := by rw [hδ, ← Real.rpow_add hβ]; norm_num
  rw [h2, h3] at h1
  have h6 := mul_le_mul_of_nonneg_left h5 hL
  have h7 : A * β * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hA hs
  have h8 : 0 ≤ (1 + L ^ 2) * β := by positivity
  linarith

/-- the failure probability of the coupling is negligible: `C e^{-x} ≤ w^{-3} Φ(-z)` -/
lemma eta_le {C₀ C₁ w t z : ℝ} (hC₁ : 0 < C₁) (hw : 16 ≤ w) (hCw : C₀ ≤ w)
    (ht : 0 < t) (htw : 8 * t ≤ w) (hz : 0 ≤ z) (hzt : z ^ 2 ≤ C₁ * Real.log t) :
    C₀ * rexp (-((C₁ + 5) * Real.log (2 * w))) ≤ 1 / w ^ 3 * Phi (-z) := by
  have hw0 : 0 < w := by linarith
  have h1 : rexp (-((C₁ + 5) * Real.log (2 * w))) ≤ rexp (-(C₁ * Real.log w)) * (1 / w ^ 5) := by
    have e1 : (1 : ℝ) / w ^ 5 = rexp (-(5 * Real.log w)) := by
      rw [Real.exp_neg, show (5 : ℝ) * Real.log w = ((5 : ℕ) : ℝ) * Real.log w by norm_num, Real.exp_nat_mul,
        Real.exp_log hw0, one_div]
    rw [e1, ← Real.exp_add, Real.exp_le_exp]
    have : Real.log w ≤ Real.log (2 * w) := Real.log_le_log hw0 (by linarith)
    nlinarith
  have h2 : rexp (-(C₁ * Real.log w)) ≤ 9 * Phi (-z) := by
    have h3 := Phi_neg_ge_exp_neg_sq hz
    have h4 : rexp (-(C₁ * Real.log w)) ≤ rexp (-z ^ 2) := by
      rw [Real.exp_le_exp]
      have : Real.log t ≤ Real.log w := Real.log_le_log ht (by linarith)
      nlinarith
    linarith
  have hP := Phi_pos (-z)
  calc C₀ * rexp (-((C₁ + 5) * Real.log (2 * w))) ≤ w * (9 * Phi (-z) * (1 / w ^ 5)) := by
        refine mul_le_mul hCw (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (Real.exp_pos _).le hw0.le
    _ = (9 / w) * (1 / w ^ 3 * Phi (-z)) := by field_simp
    _ ≤ 1 * (1 / w ^ 3 * Phi (-z)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one hw0]; linarith
    _ = _ := one_mul _

end LastClose
