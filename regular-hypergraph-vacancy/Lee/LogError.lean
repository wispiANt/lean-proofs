module

public import Lee.Exposure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Real Finset

noncomputable def phi (B x : ℝ) := x * log (1 + B / x)
noncomputable def psi (B x : ℝ) := B * x / (B + x)

lemma phi_diff {B x : ℝ} (hb : 0 < B) (hx : 0 ≤ x) :
    log (1 + B / (x+1)) - B / (B+x+1) ≤ phi B (x+1) - phi B x := by
  unfold phi
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
    positivity
  have h₁ := log_le_sub_one_of_pos (show 0 < (1+B/x) / (1+B/(x+1)) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (1+B/x) / (1+B/(x+1)) - 1 = B / (B+x+1) / x by field_simp; ring] at h₁
  linarith only [(le_div_iff₀ h).mp h₁]

lemma psi_diff {B x : ℝ} (hb : 0 < B) (hx : 0 ≤ x) :
    (B / (B+x+1))^2 ≤ psi B (x+1) - psi B x := by
  unfold psi
  rw [show B * (x+1) / (B+(x+1)) - B*x/(B+x) =
    B^2 / ((B+x+1)*(B+x)) by field_simp; ring, div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma log_smooth {B x : ℝ} {q : ℕ} (hb : 0 < B) (hx : 0 ≤ x) (hq : 2 ≤ q) :
    log (1 + (B / (x+1))^q) ≤
      q * ((phi B (x+1) + 4 * psi B (x+1)) - (phi B x + 4 * psi B x)) := by
  have h₁ := phi_diff hb hx
  have h₂ := psi_diff hb hx
  have hy : 0 < B / (x+1) := by positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  by_cases h : B ≤ x+1
  · have hl := log_le_sub_one_of_pos (show 0 < (1+B/(x+1))⁻¹ by positivity)
    rw [log_inv, show (1+B/(x+1))⁻¹ - 1 = -(B / (B+x+1)) by field_simp; ring] at hl
    have he : B / (x+1) ≤ 2 * (B / (B+x+1)) := by
      field_simp
      nlinarith
    have hu := log_le_sub_one_of_pos (show 0 < 1 + (B / (x+1))^q by positivity)
    have hp := pow_le_pow_of_le_one hy.le ((div_le_one (by positivity)).mpr h) hq
    have ha := pow_le_pow_left₀ hy.le he 2
    refine le_trans ?_ (le_mul_of_one_le_left (by linarith [sq_nonneg (B / (B+x+1))]) hq')
    linarith
  · have he : 1 ≤ 2 * (B / (B+x+1)) := by field_simp; linarith
    have hc : B / (B+x+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpow : 1 + (B / (x+1))^q ≤ (1+B/(x+1))^q := by
      simpa using (pow_add_pow_le (by norm_num : (0 : ℝ) ≤ 1) hy.le
        (show q ≠ 0 by omega))
    have hu := log_le_log (by positivity) hpow
    rw [log_pow] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith

lemma smooth_sum {B : ℝ} {q : ℕ} (hb : 0 < B) (hq : 2 ≤ q) (t : ℕ) :
    ∑ i ∈ range t, log (1 + (B / ((i : ℝ)+1))^q) ≤ 5 * q * B := by
  let f := fun i : ℕ => phi B i + 4 * psi B i
  calc
    _ ≤ ∑ i ∈ range t, (q : ℝ) * (f (i+1) - f i) :=
      sum_le_sum fun i _ => by simpa [f] using log_smooth hb (Nat.cast_nonneg i) hq
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub]
      have ha : phi B t ≤ B := by
        unfold phi
        by_cases ht : t = 0
        · simp [ht, hb.le]
        have ht' : (0 : ℝ) < t := by positivity
        have h := log_le_sub_one_of_pos (show 0 < 1 + B/t by positivity)
        rw [mul_comm, ← le_div_iff₀ ht']
        linarith
      have he : psi B t ≤ B := by
        unfold psi
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hz : f 0 = 0 := by simp [f, phi, psi]
      rw [hz, sub_zero, show 5 * (q : ℝ) * B = q * (5 * B) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f
      linarith

lemma tangent_degree {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    log (1 + r*x) ≤ log x + (r-1) + 2 * log (1 + 1/x) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+r*x)/(x+1) by positivity)
  have h' := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div (by positivity) (by positivity)] at h h'
  rw [show 1 + 1/x = (x+1)/x by field_simp, log_div (by positivity) hx.ne']
  have he : (1+r*x)/(x+1) + x/(x+1) ≤ r + 1 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

noncomputable def stir (x : ℝ) := x * log x - x

lemma stir_diff {x : ℝ} (hx : 0 ≤ x) :
    log x ≤ stir (x+1) - stir x + if x = 0 then 1 else 0 := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [stir]
  have h₁ := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div h.ne' (by positivity), show x/(x+1) - 1 = -1/(x+1) by field_simp; ring] at h₁
  simp only [h.ne', ite_false, stir]
  linarith only [(le_div_iff₀ (by positivity)).mp h₁]

lemma log_factorial_upper (t : ℕ) :
    ∑ i ∈ range t, log ((i : ℝ)+1) ≤ stir t + 1 + log t := by
  let f := fun i : ℕ => stir i + log i
  calc
    _ ≤ ∑ i ∈ range t, (f (i+1) - f i + if i = 0 then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have h := stir_diff (Nat.cast_nonneg (α := ℝ) i)
      simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_eq_zero] at *
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_sub, sum_ite_eq', show f 0 = 0 by simp [f, stir]]
      unfold f
      split <;> linarith

/-- A finite upper estimate before absorbing the logarithmic boundary term. -/
theorem cost_bound {q t : ℕ} {D L : ℝ} (hq : 2 ≤ q) (ht : 0 < t) (hd : 0 < D)
    (hl : (t : ℝ) ≤ L) :
    cost (q+1) t ((L-t) / (t : ℝ)^(q+1)) ≤
      t * (log D - q) + (L / D - t) + q * (1 + log t) +
        10 * q * (t * D ^ (-(1 : ℝ) / q)) := by
  let B := (t : ℝ) * D ^ (-(1 : ℝ) / q)
  let r := L / (t * D)
  have ht' : (0 : ℝ) < t := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb : 0 < B := by unfold B; positivity
  have hr : 0 ≤ r := div_nonneg (ht'.le.trans hl) (by positivity)
  have he : B ^ q = (t : ℝ)^q * D⁻¹ := by
    unfold B
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le, div_mul_cancel₀ _ hq'.ne', Real.rpow_neg_one]
  unfold cost
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ ∑ i ∈ range t, (log D + q * (log ((i : ℝ)+1) - log t) + (r-1) +
        2 * log (1 + (B / ((i : ℝ)+1))^q)) := by
      apply sum_le_sum
      intro i _
      let y := (i : ℝ)+1
      have hy : 0 < y := by unfold y; positivity
      let x := D * (y / t)^q
      have hx : 0 < x := by unfold x; positivity
      have ha : (L-t) / (t : ℝ)^(q+1) * y^q ≤ r*x := by
        unfold r x
        rw [div_pow, pow_succ]
        field_simp
        nlinarith [show 0 ≤ (t : ℝ)*y^q by positivity]
      have hc := (log_le_log (by have := sub_nonneg.mpr hl; positivity)
        (add_le_add_right ha 1)).trans (tangent_degree hr hx)
      rw [show 1 / x = (B / y)^q by
        unfold x; rw [div_pow, div_pow, he]; field_simp,
        show log x = log D + q * (log y - log t) by
          unfold x; rw [log_mul hd.ne' (by positivity), log_pow, log_div hy.ne' ht'.ne']] at hc
      exact hc
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hr' : (t : ℝ) * r = L / D := by unfold r; field_simp
      have h₁ := mul_le_mul_of_nonneg_left (log_factorial_upper t) hq'.le
      unfold stir at h₁
      change _ ≤ _ + 10 * q * B
      linarith only [h₁, hr', smooth_sum hb hq t]

end Lee
