module

public import Joined.LastTools.Moments
public import Joined.TrialSplitDrift

@[expose] public section

open Finset
open scoped BigOperators NNReal

namespace Window.Pairs

private theorem expect_sub_parts {α β : Type*}
    (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty)
    (f : α → ℝ) (g : β → ℝ) :
    (𝔼 x ∈ X, 𝔼 y ∈ Y, (g y - f x)) = (𝔼 y ∈ Y, g y) - (𝔼 x ∈ X, f x) := by
  simp only [expect_sub_distrib, expect_const hY, expect_const hX]

private theorem real_expect_mul {α : Type*} (s : Finset α) (k : ℝ) (f : α → ℝ) :
    (𝔼 x ∈ s, k * f x) = k * (𝔼 x ∈ s, f x) := by
  simp only [expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]

/-- The current two blocks determine the contrast and the conditional
mean of its reverse increment. The departing and entering labels are
uniform in their respective current blocks. -/
theorem trial_exchange_contrast_drift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty)
    (c : α → ℝ) (d : β → ℝ) (P L total : ℝ) (hP : 0 < P)
    (hc : ∀ x ∈ X, |c x| ≤ L) (hd : ∀ y ∈ Y, |d y| ≤ L)
    (F F' : ℝ → ℝ) (B : ℝ≥0)
    (hderiv : ∀ x, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul) F (F' x) x)
    (hB : LipschitzWith B F') :
    let t (U : Finset α) (V : Finset β) :=
      (2 * ((∑ a ∈ U, c a) - (∑ b ∈ V, d b)) - total) / P
    |𝔼 a ∈ X, 𝔼 b ∈ Y, (F (t (X.erase a) (Y.erase b)) - F (t X Y))| ≤
      |F' (t X Y)| * ((2 / P) * |(𝔼 b ∈ Y, d b) - (𝔼 a ∈ X, c a)|) +
        (B : ℝ) * (4 * L / P) ^ 2 := by
  intro t
  let k (ab : α × β) := (2 / P) * (d ab.2 - c ab.1)
  have hpos : 0 ≤ 2 / P := by positivity
  have hstep (ab : α × β) (hab : ab ∈ X ×ˢ Y) : |k ab| ≤ (4 * L) / P := by
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    change |(2 / P) * (d ab.2 - c ab.1)| ≤ _
    rw [show (4 * L) / P = (2 / P) * (L + L) by ring, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hd _ hb) (hc _ ha))) hpos
  have hmean :
      |𝔼 ab ∈ X ×ˢ Y, k ab| = (2 / P) * |(𝔼 b ∈ Y, d b) - (𝔼 a ∈ X, c a)| := by
    rw [expect_product, show (𝔼 a ∈ X, 𝔼 b ∈ Y, k (a,b)) =
        (2 / P) * (𝔼 a ∈ X, 𝔼 b ∈ Y, (d b - c a)) by
      simp only [k, real_expect_mul]]
    rw [expect_sub_parts X Y hX hY c d, abs_mul, abs_of_nonneg hpos]
  have hscore (a : α) (ha : a ∈ X) (b : β) (hb : b ∈ Y) :
      t (X.erase a) (Y.erase b) = t X Y + k (a,b) := by
    dsimp only [t, k]
    rw [show (∑ x ∈ X.erase a, c x) = (∑ x ∈ X, c x) - c a by
      linarith only [sum_erase_add X c ha],
      show (∑ y ∈ Y.erase b, d y) = (∑ y ∈ Y, d y) - d b by
      linarith only [sum_erase_add Y d hb]]
    ring
  have hd' := trial_conditional_step_drift (X ×ˢ Y) F F' k (t X Y) (4 * L) P
    ((2 / P) * |(𝔼 b ∈ Y, d b) - (𝔼 a ∈ X, c a)|) B hderiv hB
    (hX.product hY) hstep hmean.le
  rw [expect_product] at hd'
  have he :
      (𝔼 a ∈ X, 𝔼 b ∈ Y, (F (t (X.erase a) (Y.erase b)) - F (t X Y))) =
        𝔼 a ∈ X, 𝔼 b ∈ Y, (F (t X Y + k (a,b)) - F (t X Y)) :=
    expect_congr rfl fun a ha => expect_congr rfl fun b hb => by rw [hscore a ha b hb]
  rwa [he]


open LastTools

/-- The fourth moment of a uniform block mean on the scale used by the
reverse exchange. The centered square-sum bound is stated via the
usual finite-population proxy. -/
theorem trial_block_mean_fourth {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k ≤ M.card) (c : α → ℝ)
    (hc0 : ∑ x ∈ M, c x = 0) (K S L C B : ℝ)
    (hK : 0 < K) (hS : 1 ≤ S) (hL : 0 ≤ L) (hC : 0 ≤ C) (hB : 0 < B)
    (hc : ∀ x ∈ M, |c x| ≤ L) (hkK : K ≤ B * (k : ℝ))
    (hV : (k : ℝ) / M.card * (∑ x ∈ M, c x ^ 2) ≤ C * S ^ 2) :
    smean M k (fun X => (𝔼 x ∈ X, c x) ^ 4) ≤
      (40322 * Real.exp 4 * (C ^ 2 + C * L ^ 2)) * (B * S / K) ^ 4 := by
  let V := (k : ℝ) / M.card * (∑ x ∈ M, c x ^ 2)
  have hv0 : 0 ≤ V := by dsimp [V]; positivity
  have hv' : V ≤ C * S ^ 2 := hV
  have hk0 : 0 < (k : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hkK.trans (mul_nonpos_of_nonneg_of_nonpos hB.le h))) hK
  have hs0 : 0 ≤ S := zero_le_one.trans hS
  have hv4 : (Real.sqrt V) ^ 4 = V ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hv0]
  have hraw :
      smean M k (fun X => (∑ x ∈ X, c x) ^ 4) ≤ momC 4 * (V ^ 2 + V * L ^ 2) := by
    have h := smean_abs_rpow hk hc0 hL hc (s := 4) (by norm_num)
    change smean M k (fun X => |∑ x ∈ X, c x| ^ (4 : ℝ)) ≤
      momC 4 * ((Real.sqrt V) ^ (4 : ℝ) + V * L ^ ((4 : ℝ) - 2)) at h
    have hr4 (z : ℝ) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := Real.rpow_natCast z 4
    have hr2 (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_natCast z 2
    have hp (v : ℝ) : |v| ^ 4 = v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
    rw [show (4 : ℝ) - 2 = (2 : ℝ) by norm_num] at h
    simpa only [hr4, hr2, hp, hv4] using h
  have hS4 : S ^ 2 ≤ S ^ 4 := by
    have h2 : 1 ≤ S ^ 2 := by nlinarith only [hS, sq_nonneg (S-1)]
    nlinarith only [mul_nonneg (sq_nonneg S) (sub_nonneg.mpr h2)]
  have hbias : (k : ℝ)⁻¹ ≤ B / K := by
    rw [← one_div]
    exact (div_le_div_iff₀ hk0 hK).2 (by simpa [mul_comm] using hkK)
  have hCmom := (momC_pos 4).le
  calc
    _ = (k : ℝ)⁻¹ ^ 4 * smean M k (fun X => (∑ x ∈ X, c x) ^ 4) := by
      rw [← smean_mul_left]
      apply smean_congr
      intro X _ hcard
      rw [expect_eq_sum_div_card, hcard]
      ring
    _ ≤ (k : ℝ)⁻¹ ^ 4 * (momC 4 * (V ^ 2 + V * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hraw (by positivity)
    _ ≤ (B / K) ^ 4 * (momC 4 * ((C ^ 2 + C * L ^ 2) * S ^ 4)) := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) hbias 4) ?_ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (momC_pos 4).le
      calc
        _ ≤ (C * S ^ 2) ^ 2 + (C * S ^ 2) * L ^ 2 :=
          add_le_add (pow_le_pow_left₀ hv0 hv' 2) (mul_le_mul_of_nonneg_right hv' (sq_nonneg L))
        _ ≤ C ^ 2 * S ^ 4 + (C * L ^ 2) * S ^ 4 := by
          rw [show (C * S ^ 2) ^ 2 = C ^ 2 * S ^ 4 by ring,
            show (C * S ^ 2) * L ^ 2 = (C * L ^ 2) * S ^ 2 by ring]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hS4 (by positivity))
        _ = _ := by ring
    _ = _ := by
      rw [show momC 4 = 40322 * Real.exp 4 by norm_num [momC]]
      ring

private theorem add_fourth_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h := show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by nlinarith [sq_nonneg (a - b)]
  have hh := pow_le_pow_left₀ (sq_nonneg (a + b)) h 2
  nlinarith only [hh, sq_nonneg (a ^ 2 - b ^ 2)]

/-- A bounded quadratic remainder and the fourth moments of the two
block means control the conditional reverse drift. This uses the
joint marginal expectations and needs no independence of the means. -/
theorem trial_reverse_drift_fourth {Ω : Type*}
    (S : Finset Ω) (hS : S.Nonempty) (d x y : Ω → ℝ)
    (A B ex ey : ℝ)
    (hstep : ∀ w ∈ S, |d w| ≤ A + B * |x w - y w|)
    (hx : (𝔼 w ∈ S, x w ^ 4) ≤ ex) (hy : (𝔼 w ∈ S, y w ^ 4) ≤ ey) :
    (𝔼 w ∈ S, d w ^ 4) ≤ 8 * A ^ 4 + 64 * B ^ 4 * (ex + ey) := by
  have hp (a : ℝ) : |a| ^ 4 = a ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  have hpoint (w : Ω) (hw : w ∈ S) :
      d w ^ 4 ≤ 8 * A ^ 4 + (64 * B ^ 4) * (x w ^ 4 + y w ^ 4) := by
    calc
      d w ^ 4 = |d w| ^ 4 := (hp _).symm
      _ ≤ (A + B * |x w - y w|) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hstep w hw) 4
      _ ≤ 8 * (A ^ 4 + (B * |x w - y w|) ^ 4) := add_fourth_le _ _
      _ ≤ 8 * (A ^ 4 + B ^ 4 * (8 * (x w ^ 4 + y w ^ 4))) := by
        rw [mul_pow, hp]
        have h : (x w - y w) ^ 4 ≤ 8 * (x w ^ 4 + y w ^ 4) := by
          have hh := add_fourth_le (x w) (-y w)
          rw [show (-y w) ^ 4 = y w ^ 4 by ring] at hh
          simpa only [sub_eq_add_neg] using hh
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 𝔼 w ∈ S, (8 * A ^ 4 + (64 * B ^ 4) * (x w ^ 4 + y w ^ 4)) :=
      expect_le_expect hpoint
    _ = 8 * A ^ 4 + (64 * B ^ 4) * ((𝔼 w ∈ S, x w ^ 4) + (𝔼 w ∈ S, y w ^ 4)) := by
      rw [expect_add_distrib, expect_const hS, ← mul_expect, expect_add_distrib]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity))

end Window.Pairs
