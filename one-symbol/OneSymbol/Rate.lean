module

public import OneSymbol.Spread
public import Mathlib.Data.Nat.Log

@[expose] public noncomputable section

namespace OneSymbol
open SpreadLemma

/-- Mossel, Niles-Weed, Sun and Zadik, Theorem 1.2, in failure form. -/
theorem spread {n m : ℕ} (hm : 2 ≤ m) {w : Finset (Fin n) → ℝ}
    {R p : ℝ} (hw : IsProbW w) (hs : IsSpreadW R w)
    (hsupp : ∀ a, w a ≠ 0 → a.card ≤ m)
    (hR : 0 < R) (hp : p ≤ 1)
    (hrate : (6 * 240^3 / Real.log 2) * Real.log m / R ≤ p) :
    ∑ W : Finset (Fin n), biasedW p W * failInd w W ≤ 1/10 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm := Real.log_le_log (by norm_num : (0:ℝ) < 2) hm'
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  let t := 2 * (Nat.log 2 m + 1 + 1)
  have ht : (t : ℝ) * Real.log 2 ≤ 6 * Real.log m := by
    dsimp [t]
    push_cast
    linarith
  let q : ℝ := 240^3 / R
  have hq : 0 < q := by unfold q; positivity
  have htq : (t : ℝ) * q ≤ p := by
    apply le_trans _ hrate
    unfold q
    field_simp
    linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by unfold t; omega)
  have hq1 : q ≤ 1 := by nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -q by linarith) t
  rw [← sub_eq_add_neg] at hb
  have hcut : 1 - (1 - q)^t ≤ p := by linarith
  have hc : 1 ≤ (1/240 : ℝ)^3 * (q * R) := by
    unfold q
    rw [div_mul_cancel₀ _ hR.ne']
    norm_num
  have h := fail_prob_le_biased hw hs hq hq1 (by norm_num : (0:ℝ) < 1/240)
    (by norm_num) hR hc (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    hsupp rfl hp hcut
  exact h.trans (by norm_num)

end OneSymbol
