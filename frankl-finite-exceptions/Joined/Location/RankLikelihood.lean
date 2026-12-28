module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Window.Location

/-- The two logarithms in the successive rank-likelihood quotient have this
form. The minimum-base bound is uniform in the additive offset. -/
theorem log_rank_factor_difference {a b c m : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (hb : m ≤ b) (hc : m ≤ c) :
    |Real.log (1 + a / b) - Real.log (1 + a / c)| ≤ a * |b - c| / m^2 := by
  have hb' : 0 < b := hm.trans_le hb
  have hc' : 0 < c := hm.trans_le hc
  have hxb : 0 < 1 + a / b := add_pos_of_pos_of_nonneg one_pos (div_nonneg ha hb'.le)
  have hxc : 0 < 1 + a / c := add_pos_of_pos_of_nonneg one_pos (div_nonneg ha hc'.le)
  have haux {b c : ℝ} (h₁ : 0 < b) (h₂ : 0 < c) (hb : m ≤ b) (hc : m ≤ c)
      (hbc : b ≤ c) :
      Real.log (1 + a / b) - Real.log (1 + a / c) ≤ a * (c - b) / m^2 := by
    have hx : 0 < 1 + a / b := add_pos_of_pos_of_nonneg one_pos (div_nonneg ha h₁.le)
    have hy : 0 < 1 + a / c := add_pos_of_pos_of_nonneg one_pos (div_nonneg ha h₂.le)
    have hden : m^2 ≤ b * (c + a) := by
      simpa [pow_two] using mul_le_mul hb (hc.trans (le_add_of_nonneg_right ha)) hm.le h₁.le
    have hform : (1 + a / b) / (1 + a / c) - 1 = a * (c - b) / (b * (c + a)) := by
      have hca : 0 < c + a := add_pos_of_pos_of_nonneg h₂ ha
      field_simp
      ring
    rw [← Real.log_div hx.ne' hy.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
      (hform.trans_le (div_le_div_of_nonneg_left (mul_nonneg ha (sub_nonneg.mpr hbc))
        (sq_pos_of_pos hm) hden))
  rcases le_total b c with hbc | hcb
  · have hlog : Real.log (1 + a / c) ≤ Real.log (1 + a / b) :=
      Real.log_le_log hxc (add_le_add_right (div_le_div_of_nonneg_left ha hb' hbc) _)
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), abs_sub_comm b c, abs_of_nonneg (sub_nonneg.mpr hbc)]
    exact haux hb' hc' hb hc hbc
  · have hlog : Real.log (1 + a / b) ≤ Real.log (1 + a / c) :=
      Real.log_le_log hxb (add_le_add_right (div_le_div_of_nonneg_left ha hc' hcb) _)
    rw [abs_sub_comm (Real.log _) (Real.log _), abs_of_nonneg (sub_nonneg.mpr hlog),
      abs_of_nonneg (sub_nonneg.mpr hcb)]
    exact haux hc' hb' hc hb hcb

/-- Integrate a Lipschitz bound on the discrete log increments on both sides
of the central rank. -/
theorem rank_log_affine {R : ℤ → ℝ} {N : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hR : ∀ j : ℤ, |j| ≤ N → 0 < R j)
    (hStep : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N →
      |Real.log (R (j + 1) / R j) - Real.log (R 1 / R 0)| ≤ L * |(j : ℝ)|)
    (j : ℤ) (hj : |j| ≤ N) :
    |Real.log (R j / R 0) - (j : ℝ) * Real.log (R 1 / R 0)| ≤ L * (j : ℝ)^2 := by
  let A := Real.log (R 1 / R 0)
  let E (i : ℤ) := Real.log (R i / R 0) - (i : ℝ) * A
  have h0 : 0 < R 0 := hR 0 (by simp)
  have hE0 : E 0 = 0 := by simp [E, h0.ne']
  have hDiff (i : ℤ) (hi : -(N : ℤ) ≤ i) (hi' : i < N) :
      |E (i + 1) - E i| ≤ L * |(i : ℝ)| := by
    have hi₀ : 0 < R i := hR i (abs_le.mpr ⟨hi, hi'.le⟩)
    have hi₁ : 0 < R (i + 1) := hR (i + 1) (abs_le.mpr (by omega))
    have hIdent : E (i + 1) - E i = Real.log (R (i + 1) / R i) - A := by
      dsimp [E]
      rw [Real.log_div hi₁.ne' h0.ne', Real.log_div hi₀.ne' h0.ne',
        Real.log_div hi₁.ne' hi₀.ne', Int.cast_add, Int.cast_one]
      ring
    rw [hIdent]
    exact hStep i hi hi'
  have hRight (k : ℕ) (hk : k ≤ N) : |E (k : ℤ)| ≤ L * (k : ℝ)^2 := by
    induction k with
    | zero => simp [hE0]
    | succ k ih =>
      have hdi := hDiff (k : ℤ) (by omega) (by omega)
      rw [Int.cast_natCast, abs_of_nonneg (show 0 ≤ (k : ℝ) from Nat.cast_nonneg _)] at hdi
      have htriangle : |E ((k : ℤ) + 1)| ≤ |E ((k : ℤ) + 1) - E (k : ℤ)| + |E (k : ℤ)| := by
        simpa only [sub_add_cancel] using abs_add_le (E ((k : ℤ) + 1) - E (k : ℤ)) (E (k : ℤ))
      rw [Nat.cast_succ, Nat.cast_succ]
      exact htriangle.trans ((add_le_add hdi (ih (by omega))).trans (by
        nlinarith [mul_nonneg hL (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hLeft (k : ℕ) (hk : k ≤ N) : |E (-(k : ℤ))| ≤ L * (k : ℝ)^2 := by
    induction k with
    | zero => simp [hE0]
    | succ k ih =>
      have hdi := hDiff (-(k : ℤ) - 1) (by omega) (by omega)
      have hid : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
      have hneg : -(k : ℝ) - 1 ≤ 0 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [hid, abs_sub_comm (E (-(k : ℤ))) (E (-(k : ℤ) - 1)),
        Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, abs_of_nonpos hneg] at hdi
      have htriangle : |E (-(k : ℤ) - 1)| ≤ |E (-(k : ℤ) - 1) - E (-(k : ℤ))| + |E (-(k : ℤ))| := by
        simpa only [sub_add_cancel] using abs_add_le (E (-(k : ℤ) - 1) - E (-(k : ℤ))) (E (-(k : ℤ)))
      rw [Nat.cast_succ, Nat.cast_succ]
      rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega]
      exact htriangle.trans ((add_le_add hdi (ih (by omega))).trans (by
        nlinarith [mul_nonneg hL (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  change |E j| ≤ _
  by_cases h : 0 ≤ j
  · lift j to ℕ using h
    simpa using hRight j (by simpa using hj)
  · have hjneg : 0 ≤ -j := by omega
    let k := (-j).toNat
    have hkj : -(k : ℤ) = j := by simp [k, Int.toNat_of_nonneg hjneg]
    have hBounds := abs_le.mp hj
    have hk : k ≤ N := by omega
    have hc : -(k : ℝ) = (j : ℝ) := by exact_mod_cast hkj
    rw [← hc, neg_sq, ← hkj]
    exact hLeft k hk

/-- Convert the affine approximation of the logarithm to a likelihood
approximation while keeping the first-order term signed. -/
theorem rank_likelihood_of_log_affine {R A j L B : ℝ}
    (hR : 0 < R) (hLog : |Real.log R - j * A| ≤ L * j^2)
    (hAbs : |Real.log R| ≤ B * |j|) (hSmall : B * |j| ≤ 1) :
    |R - 1 - j * A| ≤ (B^2 + L) * j^2 := by
  have hTaylor := Real.norm_exp_sub_one_sub_id_le (by simpa [Real.norm_eq_abs] using hAbs.trans hSmall)
  rw [Real.norm_eq_abs, Real.exp_log hR, Real.norm_eq_abs, sq_abs] at hTaylor
  have hSq : Real.log R ^ 2 ≤ (B * |j|)^2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (Real.log R))
      ((abs_nonneg (Real.log R)).trans hAbs)).2 hAbs
  calc
    _ = |(R - 1 - Real.log R) + (Real.log R - j * A)| := by congr 1; ring
    _ ≤ |R - 1 - Real.log R| + |Real.log R - j * A| := abs_add_le _ _
    _ ≤ (B * |j|)^2 + L * j^2 := add_le_add (hTaylor.trans hSq) hLog
    _ = _ := by rw [mul_pow, sq_abs, add_mul]

/-- Uniform affine expansion for a positive rank likelihood with the two
successive factors of (20.2). The inside and outside bases have independent
lower bounds. -/
theorem rank_likelihood_affine_of_factors {R : ℤ → ℝ} {N : ℕ}
    {a c b d m₁ m₂ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hN : 0 < N)
    (hR : ∀ j : ℤ, |j| ≤ N → 0 < R j)
    (hBases : ∀ j : ℤ, |j| ≤ N → m₁ ≤ b - (j : ℝ) ∧ m₂ ≤ d + (j : ℝ))
    (hStep : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N →
      R (j + 1) / R j = (1 + a / (b - (j : ℝ))) * (1 + c / (d + (j : ℝ))))
    (j : ℤ) (hj : |j| ≤ N) (hj₁ : |(j : ℝ)| ≤ m₁) (hj₂ : |(j : ℝ)| ≤ m₂)
    (hSmall : (a / m₁ + c / m₂ + (a / m₁ + c / m₂)) * |(j : ℝ)| ≤ 1) :
    let A := Real.log (R 1 / R 0)
    let B := a / m₁ + c / m₂
    let L := a / m₁^2 + c / m₂^2
    |A| ≤ B ∧
    |R j / R 0 - 1 - (j : ℝ) * A| ≤ ((B + B)^2 + L) * (j : ℝ)^2 := by
  dsimp only
  let A := Real.log (R 1 / R 0)
  let B := a / m₁ + c / m₂
  let L := a / m₁^2 + c / m₂^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLog (i : ℤ) (hi : -(N : ℤ) ≤ i) (hi' : i < N) :
      Real.log (R (i + 1) / R i) =
        Real.log (1 + a / (b - (i : ℝ))) + Real.log (1 + c / (d + (i : ℝ))) := by
    obtain ⟨hl, hr⟩ := hBases i (abs_le.mpr ⟨hi, hi'.le⟩)
    have h₁ := add_pos_of_pos_of_nonneg one_pos (div_nonneg ha (hm₁.trans_le hl).le)
    have h₂ := add_pos_of_pos_of_nonneg one_pos (div_nonneg hc (hm₂.trans_le hr).le)
    rw [hStep i hi hi', Real.log_mul h₁.ne' h₂.ne']
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hAtZero : A = Real.log (1 + a / b) + Real.log (1 + c / d) := by
    simpa [A] using hLog 0 (by omega) hN'
  obtain ⟨hmb, hmd⟩ := hBases 0 (by simp)
  simp only [Int.cast_zero, sub_zero, add_zero] at hmb hmd
  have log_bound {x y m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hmy : m ≤ y) :
      0 ≤ Real.log (1 + x / y) ∧ Real.log (1 + x / y) ≤ x / m := by
    have hy := hm.trans_le hmy
    have hdiv := div_nonneg hx hy.le
    exact ⟨Real.log_nonneg (le_add_of_nonneg_right hdiv),
      (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hdiv)).trans
        (by rw [add_sub_cancel_left]; exact div_le_div_of_nonneg_left hx hm hmy)⟩
  obtain ⟨ha₀, hab⟩ := log_bound ha hm₁ hmb
  obtain ⟨hc₀, hcd⟩ := log_bound hc hm₂ hmd
  have hA : |A| ≤ B := by
    rw [hAtZero, abs_of_nonneg (add_nonneg ha₀ hc₀)]
    exact add_le_add hab hcd
  refine ⟨hA, ?_⟩
  have hExp : |Real.log (R j / R 0) - (j : ℝ) * A| ≤ L * (j : ℝ)^2 := by
    apply rank_log_affine hL hR _ j hj
    intro i hi hi'
    obtain ⟨hb', hd'⟩ := hBases i (abs_le.mpr ⟨hi, hi'.le⟩)
    change |Real.log (R (i + 1) / R i) - A| ≤ L * |(i : ℝ)|
    rw [hLog i hi hi', hAtZero, add_sub_add_comm]
    have h₁ := log_rank_factor_difference ha hm₁ hb' hmb
    have h₂ := log_rank_factor_difference hc hm₂ hd' hmd
    rw [sub_sub_cancel_left, abs_neg] at h₁
    have h₁' : _ ≤ a / m₁^2 * |(i : ℝ)| := h₁.trans_eq (by ring)
    rw [add_sub_cancel_left] at h₂
    have h₂' : _ ≤ c / m₂^2 * |(i : ℝ)| := h₂.trans_eq (by ring)
    exact (abs_add_le _ _).trans (by simpa only [L, add_mul] using add_le_add h₁' h₂')
  have hSlope {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hjm : |(j : ℝ)| ≤ m) :
      x / m^2 * |(j : ℝ)| ≤ x / m := by
    calc
      _ ≤ x / m^2 * m := mul_le_mul_of_nonneg_left hjm (by positivity)
      _ = _ := by field_simp
  have hLB : L * |(j : ℝ)| ≤ B := by
    simpa only [L, B, add_mul] using add_le_add (hSlope ha hm₁ hj₁) (hSlope hc hm₂ hj₂)
  have hAbs : |Real.log (R j / R 0)| ≤ (B + B) * |(j : ℝ)| := by
    calc
      _ = |(Real.log (R j / R 0) - (j : ℝ) * A) + (j : ℝ) * A| := by rw [sub_add_cancel]
      _ ≤ |Real.log (R j / R 0) - (j : ℝ) * A| + |(j : ℝ) * A| := abs_add_le _ _
      _ ≤ L * (j : ℝ)^2 + |(j : ℝ)| * B := by
        rw [abs_mul]
        exact add_le_add hExp (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
      _ = (L * |(j : ℝ)|) * |(j : ℝ)| + B * |(j : ℝ)| := by
        rw [← sq_abs (j : ℝ)]
        ring
      _ ≤ _ := by
        calc
          _ ≤ B * |(j : ℝ)| + B * |(j : ℝ)| :=
            add_le_add (mul_le_mul_of_nonneg_right hLB (abs_nonneg _)) le_rfl
          _ = _ := by ring
  exact rank_likelihood_of_log_affine (div_pos (hR j hj) (hR 0 (by simp))) hExp hAbs hSmall

end Window.Location
