module

public import FixedProof.Locate.Words

@[expose] public section

/-!
# One good design

The packet comparison is applied to tests modified at `- δ` and `b δ`. `G i` is the set of words of row `i` whose `d`-set lies in the
family, `score v ω + Δ i` is the value `c(X_i)` of the row, `H i` its sign.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- `x^{3/2}` -/
noncomputable def pw (x : ℝ) : ℝ := x * √x

lemma pw_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ pw x := mul_nonneg h (Real.sqrt_nonneg _)
lemma pw_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : pw x ≤ pw y := mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (h0.trans h)
lemma pw_mul {K x : ℝ} (hK : 0 ≤ K) : pw (K * x) = pw K * pw x := by unfold pw; rw [Real.sqrt_mul hK]; ring
lemma pw_sq {x : ℝ} (h : 0 ≤ x) : pw x ^ 2 = x ^ 3 := by unfold pw; rw [mul_pow, Real.sq_sqrt h]; ring
lemma sq_le_pw {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ pw x := by
  have : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold pw; nlinarith

section uniform
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]

lemma ex_eq_imean (F : (ι → Fin r) → ℝ) : 𝔼 ω, F ω = imean (Ω := fun _ => Fin r) (fun (_ : ι) (_ : Fin r) => (1 : ℝ) / r) F := by
  unfold imean
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_const, card_univ]; push_cast; rw [one_div, inv_pow]; ring

lemma isProb_unif : IsProb (Ω := fun _ => Fin r) (fun (_ : ι) (_ : Fin r) => (1 : ℝ) / r) := by
  have : (r : ℝ) ≠ 0 := NeZero.ne _
  exact ⟨fun _ _ => by positivity, fun _ => by simp [this]⟩

lemma cmean_unif (f : Fin r → ℝ) : cmean (fun _ : Fin r => (1 : ℝ) / r) f = (∑ j, f j) / r := by
  unfold cmean; rw [← mul_sum]; ring

/-- normalized scores -/
lemma score_half {v : ι → Fin r → ℝ} (h0 : ∀ p, ∑ j, v p j = 0) (h1 : ∑ p, (∑ j, v p j ^ 2) / r = 1) {τ : ℝ} (hτ : ∀ p j, |v p j| ≤ τ) :
    𝔼 ω, sgn v ω ≤ 1 / 2 + 8 * τ := by
  have := indep_kolmogorov (Ω := fun _ => Fin r) (isProb_unif (ι := ι) (r := r)) (Y := fun p j => -v p j) (fun p => by rw [cmean_unif]; simp [h0])
    (by simp only [cmean_unif, neg_sq]; exact h1) (τ := τ) (fun p j => by rw [abs_neg]; exact hτ p j) 0
  rw [← ex_eq_imean, Phi_zero] at this
  have e : (fun ω : ι → Fin r => if ∑ i, -v i (ω i) ≤ 0 then (1 : ℝ) else 0) = sgn v := by
    ext ω; unfold sgn score; simp [sum_neg_distrib]
  rw [e] at this; linarith [(abs_le.1 this).2]

lemma score_ball {v : ι → Fin r → ℝ} (h0 : ∀ p, ∑ j, v p j = 0) (h1 : ∑ p, (∑ j, v p j ^ 2) / r = 1) {τ : ℝ} (hτ : ∀ p j, |v p j| ≤ τ)
    {a : ℝ} (ha : 0 ≤ a) : 𝔼 ω, (if |score v ω| ≤ a then (1 : ℝ) else 0) ≤ a + 2.5 * τ := by
  have := indep_small_ball (Ω := fun _ => Fin r) (isProb_unif (ι := ι) (r := r)) (Y := v) (fun p => by rw [cmean_unif]; simp [h0])
    (by simp only [cmean_unif]; exact h1) (τ := τ) hτ (a := -a) (b := a) (by linarith)
  rw [← ex_eq_imean] at this
  simp only [abs_le]
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
  rfl

end uniform

/-- sign -/
noncomputable def hv (c : ℝ) : ℝ := if 0 ≤ c then 1 else 0
/-- `F = 1` and `c ≤ - κ` -/
noncomputable def evA (κ g c : ℝ) : ℝ := if g = 1 ∧ c ≤ -κ then 1 else 0
/-- `F = 0` and `c ≥ κ` -/
noncomputable def evB (κ g c : ℝ) : ℝ := if g = 0 ∧ κ ≤ c then 1 else 0

lemma evA_mem (κ g c : ℝ) : 0 ≤ evA κ g c ∧ evA κ g c ≤ 1 := by unfold evA; split <;> norm_num
lemma evB_mem (κ g c : ℝ) : 0 ≤ evB κ g c ∧ evB κ g c ≤ 1 := by unfold evB; split <;> norm_num
lemma evAB (κ g c : ℝ) : evA κ g c + evB κ g c ≤ 1 := by
  unfold evA evB; split <;> split <;> norm_num
  rename_i h1 h2; rw [h1.1] at h2; norm_num at h2

/-- the pointwise inequality. `V` is the score, `β V'` with `β ≤ 1`, `f` the modified test, `s` the sign of the score. -/
lemma pointwise {κ₁ κ₂ δ δ' β V' Δ g f s c0 c' : ℝ} (hg : g = 0 ∨ g = 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hκ1 : 0 < κ₁)
    (hf : f = if -δ ≤ V' ∧ (g = 1 ∨ δ' < V') then 1 else 0) (hs : s = hv V') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hc0 : 0 < c0) (hc1 : c0 ≤ 1 / 2) (hc2 : 4 * c0 ≤ c') (hc3 : 4 * c0 ≤ c' * κ₁) (hΔ1 : |Δ| ≤ κ₁ / 2)
    (hA : V' < -δ → β * V' + Δ ≤ -κ₂) :
    g + c0 * (evB κ₁ g (β * V' + Δ) + |g - hv (β * V' + Δ)| * min |β * V' + Δ| 1) ≤
      f + c' * (|f - s| * |V'|) + (1 + 2 * c0) * evA κ₂ g (β * V' + Δ) + 4 * c0 * (|Δ| * if |β * V'| ≤ 3 * |Δ| then 1 else 0) := by
  set c := β * V' + Δ with hc
  have a0 := abs_nonneg Δ
  have m0 : 0 ≤ min |c| 1 := le_min (abs_nonneg _) zero_le_one
  have m1 : min |c| 1 ≤ 1 := min_le_right _ _
  have m2 : min |c| 1 ≤ |c| := min_le_left _ _
  have c1' : 0 < c' := by linarith
  have L0 : 0 ≤ |Δ| * (if |β * V'| ≤ 3 * |Δ| then (1 : ℝ) else 0) := by split <;> simp
  have T0 : 0 ≤ c' * (|f - s| * |V'|) := by positivity
  have A0 := evA_mem κ₂ g c
  have tri : |c| ≤ |β * V'| + |Δ| := abs_add_le _ _
  have hbV : |β * V'| ≤ |V'| := by rw [abs_mul, abs_of_pos hβ]; exact mul_le_of_le_one_left (abs_nonneg _) hβ1
  -- the main estimate when signs of `c` are wrong
  have key : |f - s| = 1 → c0 * min |c| 1 ≤ c' / 2 * (|f - s| * |V'|) + 4 * c0 * (|Δ| * if |β * V'| ≤ 3 * |Δ| then 1 else 0) := by
    intro h1
    rw [h1, one_mul]
    have hm := mul_le_mul_of_nonneg_left m2 hc0.le
    split
    · rename_i h
      have h5 : c0 * |c| ≤ c0 * (4 * |Δ|) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      have : 0 ≤ c' / 2 * |V'| := by positivity
      linarith
    · rename_i h; push Not at h
      have h5 : c0 * |c| ≤ c0 * (4 / 3 * |V'|) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      have h6 : 4 * c0 * |V'| ≤ c' * |V'| := mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)
      have : 0 ≤ c0 * |V'| := by positivity
      linarith
  have small : |c| ≤ |Δ| → c0 * min |c| 1 ≤ 4 * c0 * |Δ| := fun h => by
    have := mul_le_mul_of_nonneg_left (m2.trans h) hc0.le
    have : 0 ≤ c0 * |Δ| := by positivity
    linarith
  rcases hg with rfl | rfl
  · -- `g = 0`
    have eA : evA κ₂ 0 c = 0 := by unfold evA; simp
    rw [eA]
    simp only [zero_ne_one, false_or] at hf
    by_cases h1 : δ' < V'
    · have : f = 1 := by rw [hf, ite_eq_left ⟨by linarith, h1⟩]
      have B := evB_mem κ₁ 0 c
      have H : |0 - hv c| ≤ 1 := by unfold hv; split <;> norm_num
      have : |0 - hv c| * min |c| 1 ≤ 1 * 1 := mul_le_mul H m1 m0 zero_le_one
      subst ‹f = 1›; nlinarith
    · have f0 : f = 0 := by rw [hf, ite_eq_right (fun h => h1 h.2)]
      by_cases hc' : 0 ≤ c
      · have H : |0 - hv c| = 1 := by unfold hv; rw [ite_eq_left hc']; norm_num
        rw [H, one_mul]
        by_cases hV : 0 ≤ V'
        · have s1 : s = 1 := by rw [hs, hv, ite_eq_left hV]
          have fs : |f - s| = 1 := by rw [f0, s1]; norm_num
          have k := key fs
          have B : c0 * evB κ₁ 0 c ≤ c' / 2 * (|f - s| * |V'|) := by
            unfold evB; split
            · rename_i h
              rw [fs, one_mul, abs_of_nonneg hV]
              have : κ₁ / 2 ≤ V' := by
                have h7 := (le_abs_self _).trans hbV
                rw [abs_of_nonneg hV] at h7; linarith [le_abs_self Δ, h.2]
              have := mul_le_mul_of_nonneg_left this c1'.le
              linarith
            · rw [mul_zero]; rw [fs]; positivity
          rw [f0] at k B T0 ⊢; linarith
        · push Not at hV
          have bV : β * V' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hV.le
          have h3 : |c| ≤ |Δ| := by rw [abs_of_nonneg hc']; linarith [le_abs_self Δ]
          have h4 : |β * V'| ≤ 3 * |Δ| := by rw [abs_of_nonpos bV]; linarith [le_abs_self Δ]
          have B : evB κ₁ 0 c = 0 := by
            unfold evB; rw [ite_eq_right]; rintro ⟨-, h⟩; rw [abs_of_nonneg hc'] at h3; linarith
          rw [B, ite_eq_left h4]; rw [f0] at T0 ⊢; linarith [small h3]
      · have H : hv c = 0 := by unfold hv; rw [ite_eq_right hc']
        have B : evB κ₁ 0 c = 0 := by unfold evB; rw [ite_eq_right]; rintro ⟨-, h⟩; linarith
        rw [H, B, f0]; simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero]
        rw [f0] at T0; nlinarith
  · -- `g = 1`
    have AN : 0 ≤ (1 + 2 * c0) * evA κ₂ 1 c := mul_nonneg (by linarith) A0.1
    have eB : evB κ₁ 1 c = 0 := by unfold evB; simp
    rw [eB]
    by_cases h1 : V' < -δ
    · have : evA κ₂ 1 c = 1 := by unfold evA; rw [ite_eq_left ⟨rfl, hA h1⟩]
      have f0 : f = 0 := by rw [hf, ite_eq_right]; rintro ⟨h, -⟩; linarith
      have H : |1 - hv c| ≤ 1 := by unfold hv; split <;> norm_num
      have : |1 - hv c| * min |c| 1 ≤ 1 * 1 := mul_le_mul H m1 m0 zero_le_one
      rw [‹evA κ₂ 1 c = 1›]; rw [f0] at T0 ⊢; nlinarith
    · push Not at h1
      have f1 : f = 1 := by rw [hf, ite_eq_left ⟨h1, Or.inl rfl⟩]
      by_cases hc' : 0 ≤ c
      · have H : hv c = 1 := by unfold hv; rw [ite_eq_left hc']
        rw [H, f1]; rw [f1] at T0; simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero]; nlinarith
      · push Not at hc'
        have H : |1 - hv c| = 1 := by unfold hv; rw [ite_eq_right (by linarith)]; norm_num
        rw [H, one_mul]
        by_cases hV : 0 ≤ V'
        · have bV : 0 ≤ β * V' := mul_nonneg hβ.le hV
          have h3 : |c| ≤ |Δ| := by rw [abs_of_neg hc']; linarith [neg_le_abs Δ]
          have h4 : |β * V'| ≤ 3 * |Δ| := by rw [abs_of_nonneg bV]; linarith [neg_le_abs Δ]
          rw [ite_eq_left h4]; rw [f1] at T0 ⊢; linarith [small h3]
        · have s0 : s = 0 := by rw [hs, hv, ite_eq_right hV]
          have fs : |f - s| = 1 := by rw [f1, s0]; norm_num
          have k := key fs
          rw [f1] at k T0 ⊢; linarith

end Locate
