module

public import FixedProof.LastTools.Quantile

@[expose] public section

/-!
# Lemma 12 for all interval lengths and counts
-/

open Finset

namespace LastTools

lemma bulk_half {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1 / 2) {l k : ℕ} (hl : 2 ≤ l) (hk : k ≤ l)
    (h1 : p₀ / 2 ≤ (k : ℝ) / l) (h2 : (k : ℝ) / l ≤ 1 - p₀ / 2) : Bulk (p₀ / 6) l (l / 2) k := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have s1 : (l : ℝ) / 3 ≤ (l / 2 : ℕ) := by
    have : ((l : ℕ) : ℝ) ≤ ((3 * (l / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this; linarith
  have s2 : ((l / 2 : ℕ) : ℝ) ≤ l / 2 := Nat.cast_div_le
  set s : ℕ := l / 2 with hs
  set π : ℝ := (k : ℝ) / l
  have t1 : 1 / 3 ≤ (s : ℝ) / l := by rw [le_div_iff₀ hl0]; linarith
  have t2 : (s : ℝ) / l ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine ⟨by positivity, by linarith, by omega, by omega, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc p₀ / 6 * l ≤ (l / 2) * (p₀ / 2) := by nlinarith
      _ ≤ _ := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  · calc p₀ / 6 * l = (l / 3) * (p₀ / 2) := by ring
      _ ≤ _ := mul_le_mul s1 (by linarith) (by positivity) (by positivity)
  · calc p₀ / 6 * l = (l / 3) * (p₀ / 2) := by ring
      _ ≤ _ := mul_le_mul s1 h1 (by positivity) (by positivity)
  · calc p₀ / 6 * l ≤ (l / 2) * (p₀ / 2) := by nlinarith
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  · nlinarith [mul_nonneg (by linarith : 0 ≤ π - p₀ / 2) (by linarith : 0 ≤ 1 - p₀ / 2 - π)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ (s : ℝ) / l - 1 / 3) (by linarith : 0 ≤ 1 / 2 - (s : ℝ) / l)]

lemma sd_diff {p₀ p r : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ ≤ p) (hp2 : p ≤ 1 - p₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |√(r * (1 - r)) - √(p * (1 - p))| ≤ 1 / p₀ * |r - p| := by
  set σ := √(p * (1 - p)) with hσ
  set σ' := √(r * (1 - r)) with hσ'
  have hσp : p₀ ≤ σ := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_le_mul hp1 (by linarith : p₀ ≤ 1 - p) hp0.le (by linarith)]
  have hσ'0 : 0 ≤ σ' := Real.sqrt_nonneg _
  have e1 : σ' ^ 2 = r * (1 - r) := Real.sq_sqrt (mul_nonneg hr0 (by linarith))
  have e2 : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have e3 : (σ' - σ) * (σ' + σ) = (r - p) * (1 - r - p) := by
    rw [show (σ' - σ) * (σ' + σ) = σ' ^ 2 - σ ^ 2 by ring, e1, e2]; ring
  have e4 : |σ' - σ| * (σ' + σ) ≤ |r - p| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ σ' + σ), ← abs_mul, e3, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp0]
  exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans e4

lemma mul_abs_le (a b : ℝ) : |a| * |b| ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, sq_nonneg a, sq_nonneg b]

/-- **Lemma 12** (quantile coupling). For `p₀ > 0` there is a constant `C` such that for `l ≥ 2`, `s = ⌊l/2⌋`, `k ≤ l`,
`p ∈ [p₀, 1-p₀]` and every real `z` the quantile `Y` at `Φ(z)` of the number of marked positions among the first `s` of `l`
positions, `k` of them marked, satisfies `|Y - sk/l - √(p(1-p)) √(s(l-s)/l) z| ≤ C (1 + z² + (k-lp)²/l)`. -/
theorem quantile_coupling {p₀ : ℝ} (hp0 : 0 < p₀) : ∃ C : ℝ, 0 < C ∧ ∀ (l k : ℕ) (p z : ℝ), 2 ≤ l →
    k ≤ l → p₀ ≤ p → p ≤ 1 - p₀ →
    |(qhyp l k (l / 2) (Phi z) : ℝ) - (l / 2 : ℕ) * (k / l) -
      √(p * (1 - p)) * √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * z| ≤
      C * (1 + z ^ 2 + (k - l * p) ^ 2 / l) := by
  set μ : ℝ := p₀ / 6 with hμ
  have hμ0 : 0 < μ := by positivity
  obtain ⟨q₀, hq₀⟩ := exists_large hμ0
  set c : ℝ := μ * (μ ^ 2 / 64) / 128 with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := 84 / μ ^ 2 + 2000 / μ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K + 1 / p₀ + 3 + 2 * (q₀ ^ 2 + 1 / c ^ 2 + 4 / p₀ ^ 2), by positivity, ?_⟩
  intro l k p z hl hk hp1 hp2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hp3 : p₀ ≤ 1 / 2 := by linarith
  set s : ℕ := l / 2 with hs
  have s2 : (s : ℝ) ≤ l / 2 := Nat.cast_div_le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsl : s ≤ l := by omega
  set D : ℝ := (k - l * p) ^ 2 / l with hD
  have hD0 : 0 ≤ D := by positivity
  set τ : ℝ := √((s : ℝ) * (l - s) / l) with hτ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτl : τ ≤ √l := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hl0]; nlinarith
  have hql := Real.sq_sqrt hl0.le
  have hq0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 hl0
  have hπ0 : (0 : ℝ) ≤ k / l := by positivity
  have hπ1 : (k : ℝ) / l ≤ 1 := (div_le_one hl0).2 (by exact_mod_cast hk)
  have hσ1 : √(p * (1 - p)) ≤ 1 := by
    exact Real.sqrt_le_one.2 (by nlinarith)
  have hσ0 : 0 ≤ √(p * (1 - p)) := Real.sqrt_nonneg _
  have hz2 := sq_nonneg z
  have hY : (qhyp l k s (Phi z) : ℝ) ≤ s := by exact_mod_cast qhyp_le hk hsl (Phi_lt_one z).le
  have hY0 : (0 : ℝ) ≤ qhyp l k s (Phi z) := Nat.cast_nonneg _
  -- the trivial bound
  have triv : |(qhyp l k s (Phi z) : ℝ) - s * (k / l) - √(p * (1 - p)) * τ * z| ≤ 2 * l + z ^ 2 := by
    have h1 : |(qhyp l k s (Phi z) : ℝ) - s * (k / l)| ≤ l := by
      have := mul_le_mul_of_nonneg_left hπ1 hs0
      have := mul_nonneg hs0 hπ0
      rw [abs_le]; constructor <;> linarith
    have h2 : |√(p * (1 - p)) * τ * z| ≤ l + z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hσ0 hτ0)]
      have h3 : √(p * (1 - p)) * τ ≤ √l :=
        (mul_le_mul hσ1 hτl hτ0 zero_le_one).trans_eq (one_mul _)
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg z)
      have h5 := mul_abs_le (√(l : ℝ)) z
      rw [hql, abs_of_pos hq0] at h5
      linarith
    refine (abs_sub _ _).trans ?_
    linarith
  -- if `l` is bounded by the error terms, the trivial bound suffices
  have suff : (l : ℝ) ≤ (q₀ ^ 2 + 1 / c ^ 2 + 4 / p₀ ^ 2) * (1 + z ^ 2 + D) →
      |(qhyp l k s (Phi z) : ℝ) - s * (k / l) - √(p * (1 - p)) * τ * z| ≤
      (K + 1 / p₀ + 3 + 2 * (q₀ ^ 2 + 1 / c ^ 2 + 4 / p₀ ^ 2)) * (1 + z ^ 2 + D) := by
    intro h
    refine triv.trans ?_
    have h1 : 0 ≤ (K + 1 / p₀ + 2) * (1 + z ^ 2 + D) := by positivity
    linarith
  have hq02 : 0 ≤ q₀ ^ 2 := sq_nonneg _
  have hc2 : 0 < 1 / c ^ 2 := by positivity
  have hp02 : 0 < 4 / p₀ ^ 2 := by positivity
  rcases lt_or_ge √(l : ℝ) q₀ with hA | hA
  · refine suff ?_
    have h1 : (l : ℝ) ≤ q₀ ^ 2 := by rw [← hql]; exact pow_le_pow_left₀ hq0.le hA.le 2
    have h2 : 0 ≤ (1 / c ^ 2 + 4 / p₀ ^ 2) * (1 + z ^ 2 + D) := by positivity
    have h3 : 0 ≤ q₀ ^ 2 * (z ^ 2 + D) := by positivity
    linarith
  rcases lt_or_ge (c * √l) |z| with hB | hB
  · refine suff ?_
    have h1 : (l : ℝ) ≤ 1 / c ^ 2 * z ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hB.le 2
      rw [mul_pow, hql, sq_abs] at this
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    have h2 : 0 ≤ (q₀ ^ 2 + 4 / p₀ ^ 2) * (1 + z ^ 2 + D) := by positivity
    have h3 : 0 ≤ 1 / c ^ 2 * (1 + D) := by positivity
    linarith
  have hDe : D = l * (k / l - p) ^ 2 := by rw [hD]; field_simp
  rcases lt_or_ge (p₀ / 2) |(k : ℝ) / l - p| with hC | hC
  · refine suff ?_
    have h1 : (l : ℝ) ≤ 4 / p₀ ^ 2 * D := by
      have := pow_le_pow_left₀ (by positivity) hC.le 2
      rw [sq_abs] at this
      have h4 := mul_le_mul_of_nonneg_left this hl0.le
      rw [← hDe] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h2 : 0 ≤ (q₀ ^ 2 + 1 / c ^ 2) * (1 + z ^ 2 + D) := by positivity
    have h3 : 0 ≤ 4 / p₀ ^ 2 * (1 + z ^ 2) := by positivity
    linarith
  -- the bulk
  have hC' := abs_le.1 hC
  have hbulk : Bulk μ l s k := bulk_half hp0 hp3 hl hk (by linarith) (by linarith)
  have hmain := hbulk.quantile (hq₀ _ hA) (z := z) (by
    refine hB.trans (le_of_eq ?_); rw [hc]; ring)
  have hsd : √(bvar l s k) = √((k : ℝ) / l * (1 - k / l)) * τ := by
    unfold bvar; rw [Real.sqrt_mul (by nlinarith)]
  set σ := √(p * (1 - p)) with hσ
  set σ' := √((k : ℝ) / l * (1 - k / l)) with hσ'
  have hdiff : |σ' - σ| ≤ 1 / p₀ * |(k : ℝ) / l - p| := sd_diff hp0 hp1 hp2 hπ0 hπ1
  have hrep : |(σ' - σ) * τ * z| ≤ 1 / p₀ * (D + z ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hτ0]
    have h1 := mul_abs_le (√(l : ℝ) * ((k : ℝ) / l - p)) z
    rw [mul_pow, hql, ← hDe, abs_mul, abs_of_pos hq0] at h1
    calc _ ≤ (1 / p₀ * |(k : ℝ) / l - p|) * √l * |z| := by gcongr
      _ = 1 / p₀ * (√l * |(k : ℝ) / l - p| * |z|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (qhyp l k s (Phi z) : ℝ) - s * (k / l) - σ * τ * z =
      ((qhyp l k s (Phi z) : ℝ) - s * (k / l) - √(bvar l s k) * z) + (σ' - σ) * τ * z := by
    rw [hsd]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hmain hrep).trans ?_)
  have h1 : 0 ≤ (3 + 2 * (q₀ ^ 2 + 1 / c ^ 2 + 4 / p₀ ^ 2)) * (1 + z ^ 2 + D) := by positivity
  have h2 : 0 ≤ K * D := by positivity
  have h3 : 0 ≤ 1 / p₀ := by positivity
  linarith

end LastTools
