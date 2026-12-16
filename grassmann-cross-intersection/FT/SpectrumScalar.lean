module

public import FT.SpectrumLeading

@[expose] public section

/-! Bounds for the containment-degree multipliers of rectangular disjointness. -/
noncomputable section
open Module
namespace FT

variable {q : ℝ} {n a b j : ℕ}

/-- Absolute ratio of consecutive disjointness multipliers. -/
def stepRatio (q : ℝ) (n a b j : ℕ) :=
  (qnum q b - qnum q j) / (qnum q n - qnum q (a+j)) * q^j

def multiplier (q : ℝ) (n a b : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => -stepRatio q n a b j * multiplier q n a b j

lemma stepRatio_half (hq : 2 ≤ q) (hab : a+b ≤ n) (hja : j < a) (hjb : j < b) :
    stepRatio q n a b j ≤ 1/2 ∧ 0 ≤ stepRatio q n a b j := by
  have hq' : 1 < q := by linarith
  have hn := qnum_strictMono hq' (show a+j < n by omega)
  have hb := qnum_strictMono hq' hjb
  have hp : 0 < q := by linarith
  have he := qnum_mono hq' hab
  rw [qnum_add hq' a b] at he
  have hqpow : 2 * q^j ≤ q^a := by
    calc
      _ ≤ q * q^j := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = q^(j+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hq'.le hja
  unfold stepRatio
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num), qnum_add hq' a j]
    linarith [mul_le_mul_of_nonneg_right hqpow (sub_nonneg.mpr hb.le)]
  · exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)

lemma multiplier_one (q : ℝ) (n a b : ℕ) :
    multiplier q n a b 1 = -(qnum q b / (qnum q n - qnum q a)) := by
  simp [multiplier, stepRatio]

lemma multiplier_gap (hq : 2 ≤ q) (hab : a+b ≤ n) (hja : j < a) (hjb : j < b)
    (hj : 0 < j) :
    |multiplier q n a b (j+1)| ≤ |multiplier q n a b 1| / 2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨h,h'⟩ := stepRatio_half hq hab hja hjb
    rw [multiplier, abs_mul, abs_neg, abs_of_nonneg h']
    have h0 : |multiplier q n a b (j+1)| ≤ |multiplier q n a b 1| := by
      rcases Nat.eq_zero_or_pos j with hje|hjp
      · subst j; exact le_rfl
      · linarith [ih (by omega) (by omega) hjp, abs_nonneg (multiplier q n a b 1)]
    exact (mul_le_mul h h0 (abs_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
lemma odds_pos (ha : 0 < a) (han : a < finrank K V) : 0 < odds K V a := by
  have hq : 1 < (Fintype.card K : ℝ) := by linarith [card_ge_two K]
  exact div_pos (qnum_pos hq ha) (sub_pos.mpr (qnum_strictMono hq han))

lemma multiplier_one_prod (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (a b : ℕ) :
    multiplier (Fintype.card K) (finrank K V) a b 1 *
    multiplier (Fintype.card K) (finrank K V) b a 1 = odds K V a * odds K V b := by
  rw [multiplier_one, multiplier_one]
  unfold odds
  ring

lemma multiplier_gap_prod (hab : a+b ≤ finrank K V) (hja : j < a) (hjb : j < b)
    (hj : 0 < j) :
    multiplier (Fintype.card K) (finrank K V) a b (j+1) *
    multiplier (Fintype.card K) (finrank K V) b a (j+1) ≤ odds K V a * odds K V b / 4 := by
  have h₁ := multiplier_gap (card_ge_two K) hab hja hjb hj
  have h₂ := multiplier_gap (card_ge_two K) (show b+a ≤ finrank K V by omega) hjb hja hj
  have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  rw [← abs_mul, div_mul_div_comm, ← abs_mul, multiplier_one_prod,
    abs_of_pos (mul_pos (odds_pos (by omega) (by omega)) (odds_pos (by omega) (by omega)))] at h
  norm_num at h
  rw [← abs_mul] at h
  exact (le_abs_self _).trans h

end FT
