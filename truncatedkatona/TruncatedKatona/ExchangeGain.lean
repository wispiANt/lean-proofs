module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Exchange

/-- The exact threshold for a strict gain by retaining H and adding its swaps. -/
theorem gain (s p w h : ℕ) (hp : 0 < p) (hs : p ≤ s)
    (hg : (s + 1 - p) * w < (s + 1) * h) :
    s.choose p * w < (s.choose p + s.choose (p - 1)) * h := by
  have hpos := Nat.choose_pos (show p ≤ s + 1 by omega)
  have hsum : s.choose p + s.choose (p - 1) = (s + 1).choose p := by
    cases p with
    | zero => omega
    | succ p => rw [Nat.choose_succ_succ, Nat.add_comm]; rfl
  rw [hsum]
  apply (mul_lt_mul_iff_left₀ (show 0 < s + 1 by omega)).mp
  calc
    _ = s.choose p * (s + 1) * w := by ring
    _ = (s + 1).choose p * ((s + 1 - p) * w) := by
      rw [Nat.choose_mul_succ_eq, Nat.mul_assoc]
    _ < (s + 1).choose p * ((s + 1) * h) := Nat.mul_lt_mul_of_pos_left hg hpos
    _ = _ := by ring

open Real

/-- The estimate is uniform in the tail size N and in the mean deficit δ. -/
theorem uniformDeficit {n N d δ : ℝ} (hN : 0 < N) (hn : N ≤ n)
    (hd : 0 < d) (hl : n ≤ 2*d^2) (hδ : d ≤ δ) :
    (n-N) * (2 * δ * exp (-2 * δ^2 / N) / N) ≤
      n * exp (-2 * d^2 / n) / (exp 1 * d) := by
  have hn' := hN.trans_le hn
  have hmono : δ * exp (-2 * δ^2 / N) ≤ d * exp (-2 * d^2 / N) := by
    let z := 2*(δ^2 - d^2)/N
    have hz : δ ≤ d * (z+1) := by
      unfold z
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (sub_nonneg.mpr (hn.trans hl)),
        mul_nonneg hd.le (sq_nonneg (δ-d)), mul_nonneg (sub_nonneg.mpr hδ) (sq_nonneg d)]
    have he := hz.trans (mul_le_mul_of_nonneg_left (add_one_le_exp z) hd.le)
    calc
      _ ≤ d * exp z * exp (-2 * δ^2 / N) := mul_le_mul_of_nonneg_right he (exp_pos _).le
      _ = _ := by rw [mul_assoc, ← exp_add]; unfold z; ring_nf
  let x := 2*d^2/n
  let y := (n-N)/N
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hn) hN.le
  have he : x * y ≤ exp (x*y - 1) := by linarith [add_one_le_exp (x*y - 1)]
  calc
    _ = 2 * y * (δ * exp (-2 * δ^2 / N)) := by unfold y; ring
    _ ≤ 2 * y * (d * exp (-2 * d^2 / N)) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2*d/x) * (x*y) * exp (-2 * d^2 / N) := by field_simp
    _ ≤ (2*d/x) * exp (x*y - 1) * exp (-2 * d^2 / N) := by gcongr
    _ = _ := by
      have heq : x*y - 1 + -2*d^2/N = -2*d^2/n - 1 := by
        unfold x y
        field_simp
        ring
      rw [mul_assoc, ← exp_add, heq, exp_sub]
      unfold x
      field_simp

/-- The midpoint estimate on residual size r and the star estimate on trace
size h imply a strict improvement whenever the uniform test passes. -/
theorem exchangeGain {s p t w h : ℕ} {N n d δ r : ℝ}
    (hp : 2 * p = s + t) (hs : p ≤ s) (ht : 2 ≤ t) (hw : 0 < w)
    (hN : 0 < N) (hn : n = N + s + 1)
    (hd : 0 < d) (hl : n ≤ 2*d^2) (hδ : d ≤ δ)
    (hstar : (w : ℝ) / 2 - h ≤ δ / N * r)
    (hmid : r ≤ 2 * w * exp (-2 * δ^2 / N))
    (htest : n * exp (-2 * d^2 / n) / (exp 1 * d) < ((t : ℝ) - 1) / 2) :
    s.choose p * w < (s.choose p + s.choose (p - 1)) * h := by
  apply gain _ _ _ _ (by omega) hs
  have hle : N ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (α := ℝ) s)]
  have hδp := hd.trans_le hδ
  have hu := (uniformDeficit hN hle hd hl hδ).trans_lt htest
  have hbound : (n - N) * (w / 2 - (h : ℝ)) < (t - 1 : ℝ) / 2 * w := by
    calc
      _ ≤ (n - N) * (δ / N * r) := mul_le_mul_of_nonneg_left hstar (sub_nonneg.mpr hle)
      _ ≤ (n - N) * (δ / N * (2 * w * exp (-2 * δ^2 / N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity))
          (sub_nonneg.mpr hle)
      _ = (n - N) * (2 * δ * exp (-2 * δ^2 / N) / N) * w := by ring
      _ < _ := mul_lt_mul_of_pos_right hu (by positivity)
  have hpe : (2 : ℝ) * p = s + (t : ℝ) := by exact_mod_cast hp
  have hg : ((s : ℝ) + 1 - p) * w < (s + 1 : ℝ) * h := by
    rw [hn] at hbound
    nlinarith [congrArg (fun a : ℝ => a * w) hpe]
  have hsp : p ≤ s + 1 := by omega
  exact_mod_cast hg

end Exchange
