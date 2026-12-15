module

public import Fusible.EveryBand
public import Fusible.Digit2
public import Fusible.CoarseShift

@[expose] public section

/-!
# the IntBase hypothesis of the every-band theorem

`EB.IntBase` (EveryBand.lean): at an integer base `M ≥ 2`, the first successor `S P` of every limit
`P` in a window of `M` has a split with a child below `Z M`, assuming only Good below `P`.

Informal proof, built on the digit case and the integer facts. Write `M = K + 1`, `N = M + 1`,
`E = m(K) = m(M-1)`, `e = m(M)`, `H = e·2^-n`. Take any ordered split `u = S P = a ~ b`; if `a < Z M`
it is the witness. Otherwise the row is HIGH and:

* **(D) digit case, `a < M + 3E/4`** (Case D, ¶1): the digit move at levels
  `K, K+1` builds a fusible limit `w = u - k·H < N`; the coarse-shift obstruction
  contradicts it under smaller Good. Lean: `digit`, from `build` (general level, dominance at level
  `K ≥ 2` or Lemma E/H at level 1), `low_window` and `coarse_shift_ih`.
* **(R) regrouping, `a ≥ M + 3E/4`** (¶2-4): `u = L ~ Q` with `L = c(a) ~ c(b)`,
  `Q = T a ~ T b`, and `L < M + 3E/4`; if `(L, Q)` is HIGH, (D) applies to it at the same `P, n`.
  - edit range `M + 3E/4 ≤ a < M + E` (bullet 2): proved here, using the integer fact I2'
    `h(M - E) ≥ h(M-1) + 2` (`gapsep`, proved) and the grid bound on `base b`;
  - medial range `a ≥ M + E` (bullet 1): uses I3 (record-low) at the two bases,
    stated as `RecordLow` (above the run of `M-1`; the run part is ENX Cor. 2.13) and proved.

Result: `intBase_holds: EB.IntBase` (via `intBase_of_recordLow` and `recordLow_proved`, the
Lemma 1(1) argument from Theorem-6 dominance), and `conj_7_1_everyband_ib` (every-band theorem without
IntBase). Standard axioms, no sorry.
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace IB
open FusibleNumber.Theorem6 (Word Valid Digits Ordered Point value Flat FlatStrict bit point_bounds
  value_pos value_cons value_lt value_nonneg head_bounds bit_succ bit_le bit_lt bit_pos flat_value
  value_shift)

/-! ## 0. Coarse shift under smaller Good only

`CS.coarse_shift` takes `HeightIHFromOne P` but uses only its Good projection (CoarseShift.lean). This is the same proof with the binder `IH P`. -/

theorem coarse_shift_ih {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (v0 : 0 < v) (ns : ¬ IsSucc v)
    (ihP : IH P) {w : ℚ} (hw : IsFusible w) (hwl : ¬ IsSucc w) (hw0 : 0 < w) {k : ℕ}
    (hwd : w = S P - k * (gapOf v / 2 ^ n)) (hwv : w < v + 1) : False := by
  have hP : IsFusible P := row.pred.1
  have iv := row.window
  have hv : IsFusible v := iv.1
  have g0 : 0 < gapOf v := gapOf_pos v
  have g1 : gapOf v ≤ 1 / 2 := by
    calc gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
      _ ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = 1 / 2 := by norm_num
  have H0 : 0 < gapOf v / 2 ^ n := by positivity
  have Hg : gapOf v / 2 ^ n ≤ gapOf v := div_le_self g0.le (one_le_pow₀ (by norm_num))
  have hH : (1 : ℚ) / 2 ^ (hmax v + (n + 1)) = gapOf v / 2 ^ n := by
    unfold gapOf
    rw [show hmax v + (n + 1) = (hmax v + 1) + n by ring, pow_add]; field_simp
  have gP : gapOf P = 1 / 2 ^ (hmax P + 1) := rfl
  have gPpos : 0 < gapOf P := gapOf_pos P
  have lim : Limit (edge v (S v) n) := by
    simpa only [edges, FusibleNumber.Theorem6.edge] using FusibleNumber.Theorem6.edge_limit hv v0 n
  have le0 : edge v (S v) n ≤ S P := iv.2.2.2.2.1
  have lo : edge v (S v) n ≤ P := by
    by_contra hlt; push_neg at hlt
    rcases lt_or_eq_of_le le0 with h | h
    · exact (succ_eq hP).2 _ lim.1 ⟨hlt, h⟩
    · exact lim.2.2 ⟨P, hP, h⟩
  have e0 : edge v (S v) n = v + gapOf v + 1 - gapOf v / 2 ^ n := by unfold edge; simp only [S]; ring
  have e1 : S v + 1 - (S v - v) / 2 ^ (n + 1) = v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := by
    simp only [S]; rw [pow_succ]; ring
  have hiS : S P < S v + 1 - (S v - v) / 2 ^ (n + 1) := iv.2.2.2.2.2
  rw [e1] at hiS
  have hiS' : P + gapOf P < v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := hiS
  have lo' : v + gapOf v + 1 - gapOf v / 2 ^ n ≤ P := e0 ▸ lo
  have hi' : P < v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := by linarith
  have ivP : InIv v (S v) P n := ⟨iv.1, iv.2.1, iv.2.2.1, iv.2.2.2.1, lo, by rw [e1]; exact hi'⟩
  have hr : IsFusible (partner v (S v) P n) := membership hP ivP ihP
  have req : partner v (S v) P n = 2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n := by
    simp only [partner, S]; ring
  rw [req] at hr
  obtain ⟨hcF, hcH⟩ := Splits.sj_fus hv (n + 1)
  have ceq : Splits.sj v (n + 1) = v + 2 * gapOf v - gapOf v / 2 ^ n := by rw [Splits.sj_c, hH]
  have cr : |Splits.sj v (n + 1) - (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n)| < 1 := by
    rw [ceq, abs_lt]; constructor <;> linarith
  obtain ⟨-, hcK, hrK⟩ := Splits.fuse_lb (v := P) hcF hr cr (by rw [ceq]; ring)
  rw [hcH] at hcK
  have gw : EnxLimit.Grid w (hmax P + 1) := by
    rw [hwd]
    have g1 : EnxLimit.Grid P (hmax P + 1) := Splits.gridF hP (by omega)
    have g2 : EnxLimit.Grid (gapOf P) (hmax P + 1) := by
      rw [gP]; simpa using CS.inv_pow_grid (le_refl (hmax P + 1)) 1
    have g3 : EnxLimit.Grid ((k : ℚ) * (gapOf v / 2 ^ n)) (hmax P + 1) := by
      rw [← hH]; exact CS.inv_pow_grid (by omega) k
    exact gSub (gAdd g1 g2) g3
  have hw0F : IsFusible (w - 1 / 2 ^ (hmax P + 1)) := limit_sub_grid hw hw0 hwl gw
  have w₀eq : w - 1 / 2 ^ (hmax P + 1) = P - k * (gapOf v / 2 ^ n) := by
    rw [hwd, ← gP]; simp only [S]; ring
  rw [w₀eq] at hw0F
  have tall : hmax P + 1 < hmax (P - k * (gapOf v / 2 ^ n)) + 1 := by
    obtain ⟨-, gap⟩ := succ_eq hw0F
    have nb := gap w hw
    have wv : w = (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax P + 1) := by rw [← w₀eq]; ring
    have le : (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) ≤ w := by
      by_contra h; push_neg at h
      exact nb ⟨by rw [wv]; linarith [gP ▸ gPpos], h⟩
    have ne : (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) ≠ w :=
      fun e => hwl ⟨_, hw0F, e.symm⟩
    have lt : (1 : ℚ) / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) < 1 / 2 ^ (hmax P + 1) := by
      have := lt_of_le_of_ne le ne; rw [wv] at this; linarith
    by_contra h; push_neg at h
    have : (1 : ℚ) / 2 ^ (hmax P + 1) ≤ 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
    linarith
  have kpos : (0 : ℚ) < k * (gapOf v / 2 ^ n) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      have : w = S P := by rw [hwd, h]; simp
      exact hwl ⟨P, hP, this⟩
    · have : (0 : ℚ) < k := by exact_mod_cast h
      positivity
  have w₀v : P - k * (gapOf v / 2 ^ n) < v + 1 := by
    rw [← w₀eq]; have : (0 : ℚ) < 1 / 2 ^ (hmax P + 1) := by positivity
    linarith
  have k2 : 2 ^ n ≤ k := by
    by_contra h; push_neg at h
    have h' : ((k : ℚ) + 1) ≤ 2 ^ n := by exact_mod_cast h
    have : ((k : ℚ) + 1) * (gapOf v / 2 ^ n) ≤ gapOf v := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le k2
  have R0 : 0 < Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) := by
    unfold Edef; apply div_pos _ g0; linarith
  have R1 : Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) ≤ 1 / 2 ^ n := by
    unfold Edef; rw [div_le_iff₀ g0]
    have : 1 / 2 ^ n * gapOf v = gapOf v / 2 ^ n := by ring
    linarith
  have hE : Edef v (P - k * (gapOf v / 2 ^ n)) = ((2 * x + 1 : ℕ) : ℚ) / 2 ^ (n + 1)
      + Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) / 2 := by
    unfold Edef; rw [hx]; push_cast
    rw [pow_succ]; field_simp; ring
  have pw : Pw (Edef v (P - k * (gapOf v / 2 ^ n)))
      (Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n)) := by
    rw [hE]; exact CS.prefix_pw (by omega) R0 R1
  have inW : InW v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) := by
    unfold InW; constructor <;> linarith
  have mon := MonP.monStar P ihP v _ _ hv ns hr inW hw0F w₀v (by linarith) (by linarith) pw
  omega

/-! ## 1. Small arithmetic and integer facts -/

theorem bit_add (c d : ℕ) : bit (c + d) = bit c / 2 ^ d := by
  show (1:ℚ) / 2 ^ (c + d) = 1 / 2 ^ c / 2 ^ d
  rw [pow_add]; ring

theorem gap_le_shift {x z : ℚ} {k : ℕ} (h : hmax x + k ≤ hmax z) : gapOf z ≤ gapOf x / 2 ^ k := by
  unfold gapOf
  rw [div_div, ← pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem gap_le_half (x : ℚ) : gapOf x ≤ 1 / 2 := by
  calc gapOf x = 1 / 2 ^ (hmax x + 1) := rfl
    _ ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = 1 / 2 := by norm_num

/-- `1 - 2^-k` is fusible (`0 ~ (1 - 2^-(k-1))`). -/
theorem one_sub_fus (k : ℕ) : IsFusible (1 - 1 / 2 ^ k : ℚ) := by
  induction k with
  | zero => simpa using IsFusible.zero
  | succ k ih =>
    have hp : (0:ℚ) < 1 / 2 ^ k := by positivity
    have hle : (1:ℚ) / 2 ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h := IsFusible.fuse _ _ IsFusible.zero ih (by rw [abs_lt]; constructor <;> linarith)
    convert h using 1
    have e : (1:ℚ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ]; ring
    rw [e]; ring

theorem add_nat_fus {x : ℚ} (hx : IsFusible x) (j : ℕ) : IsFusible (x + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have := add_one ih
    push_cast
    rwa [← add_assoc]

/-- The strip of `M = K + 1`: base `K`, window `0`. -/
theorem strip_M (K : ℕ) : InIv (K:ℚ) (S (K:ℚ)) ((K:ℚ) + 1) 0 := by
  have hv := Theorem6.integer_fusible K
  have g0 := gapOf_pos (K:ℚ)
  refine Theorem6.iv_of_edges hv ?_ ?_
  · show (K:ℚ) + gapOf (K:ℚ) + 1 - gapOf (K:ℚ) / 2 ^ 0 ≤ (K:ℚ) + 1
    rw [pow_zero, div_one]; linarith
  · show (K:ℚ) + 1 < (K:ℚ) + gapOf (K:ℚ) + 1 - gapOf (K:ℚ) / 2 ^ (0 + 1)
    rw [zero_add, pow_one]; linarith

/-- Good at `M = K + 1` (smaller Good): `T M = M - E` is fusible and `h(M) = h(M - E) + 1`. -/
theorem good_M {K : ℕ} {P : ℚ} (ih : IH P) (hP : (K:ℚ) + 1 < P) :
    IsFusible ((K:ℚ) + 1 - gapOf (K:ℚ)) ∧
      hmax ((K:ℚ) + 1) = hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) + 1 := by
  have hv := Theorem6.integer_fusible K
  have h := ih _ (add_one hv) hP _ _ _ (strip_M K)
  have e : partner (K:ℚ) (S (K:ℚ)) ((K:ℚ) + 1) 0 = (K:ℚ) + 1 - gapOf (K:ℚ) := by
    simp only [partner, S]; ring
  rw [e] at h
  exact h

/-- **I2' (gap separation)**, I2 in the weak form used here: `h(M - E) ≥ h(M - 1) + 2`.
If `h(M-E) ≤ h(M-1)`, the successor of `M - E` would be at least `M`; if `h(M-E) = h(M-1) + 1`, the
successor is `M - E/2 = (M - 2 + (1 - E/2)) + 1`, a limit. -/
theorem gapsep {K : ℕ} (hK : 1 ≤ K) {P : ℚ} (ih : IH P) (hP : (K:ℚ) + 1 < P) :
    hmax (K:ℚ) + 2 ≤ hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) := by
  obtain ⟨fy, -⟩ := good_M ih hP
  have lim : Theorem6.Limit ((K:ℚ) + 1) := Theorem6.add_one_limit (Theorem6.integer_fusible K)
  have gK := gapOf_pos (K:ℚ)
  have gy := gapOf_pos ((K:ℚ) + 1 - gapOf (K:ℚ))
  have slt : (K:ℚ) + 1 - gapOf (K:ℚ) + gapOf ((K:ℚ) + 1 - gapOf (K:ℚ)) < (K:ℚ) + 1 := by
    rcases lt_trichotomy ((K:ℚ) + 1 - gapOf (K:ℚ) + gapOf ((K:ℚ) + 1 - gapOf (K:ℚ))) ((K:ℚ) + 1)
      with h | h | h
    · exact h
    · exact (lim.2.2 ⟨_, fy, h.symm⟩).elim
    · exact ((succ_eq fy).2 _ lim.1 ⟨by linarith, h⟩).elim
  have h1 : hmax (K:ℚ) + 1 ≤ hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) := by
    by_contra! hc
    have := gap_le_shift (x := (K:ℚ) + 1 - gapOf (K:ℚ)) (z := (K:ℚ)) (k := 0) (by omega)
    simp only [pow_zero, div_one] at this
    linarith
  by_contra! hc
  have he : hmax (K:ℚ) + 1 = hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) := by omega
  have g2 : gapOf (K:ℚ) = 2 * gapOf ((K:ℚ) + 1 - gapOf (K:ℚ)) := SE1.gap_two he
  have f1 : IsFusible ((K:ℚ) + 1 - gapOf (K:ℚ) + gapOf ((K:ℚ) + 1 - gapOf (K:ℚ)) - 1) := by
    have h := add_nat_fus (one_sub_fus (hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) + 1)) (K - 1)
    rw [Nat.cast_sub hK, Nat.cast_one] at h
    have gdef : gapOf ((K:ℚ) + 1 - gapOf (K:ℚ)) = 1 / 2 ^ (hmax ((K:ℚ) + 1 - gapOf (K:ℚ)) + 1) := rfl
    convert h using 1
    rw [← gdef]; linarith
  have sL := Theorem6.add_one_limit f1
  exact sL.2.2 ⟨_, fy, by ring⟩

/-- `8 e ≤ E`: `h(M) = h(M - E) + 1 ≥ h(M-1) + 3`. -/
theorem gap8 {K : ℕ} (hK : 1 ≤ K) {P : ℚ} (ih : IH P) (hP : (K:ℚ) + 1 < P) :
    8 * gapOf ((K:ℚ) + 1) ≤ gapOf (K:ℚ) := by
  obtain ⟨-, gM⟩ := good_M ih hP
  have sep := gapsep hK ih hP
  have h3 : hmax (K:ℚ) + 3 ≤ hmax ((K:ℚ) + 1) := by omega
  have := gap_le_shift h3
  have e : gapOf (K:ℚ) / 2 ^ 3 = gapOf (K:ℚ) / 8 := by norm_num
  linarith

/-- A point of `[M, M + E)` has base `K = M - 1`. -/
theorem base_eq {K : ℕ} {a : ℚ} (lo : (K:ℚ) + 1 ≤ a) (hi : a < (K:ℚ) + 1 + gapOf (K:ℚ)) :
    base a = K := by
  have hKf := Theorem6.integer_fusible K
  have a1 : (1:ℚ) ≤ a := by have : (0:ℚ) ≤ K := by positivity
                            linarith
  have bs := base_spec a1
  have bK : (K:ℚ) ≤ base a := bs.2.2 _ hKf (by linarith)
  rcases bK.lt_or_eq with h | h
  · exfalso
    apply (succ_eq hKf).2 _ bs.1
    refine ⟨h, ?_⟩
    have := bs.2.1
    change base a < (K:ℚ) + gapOf (K:ℚ)
    linarith
  · exact h.symm

/-! ## 2. The digit case at a general integer base (Case D) -/

/-- The window of `u = S P` at base `M = K + 1`. -/
theorem window_u {K : ℕ} {P a b : ℚ} {n : ℕ} (row : PairedHigh P ((K:ℚ) + 1) a b n) :
    (K:ℚ) + 2 + gapOf ((K:ℚ) + 1) - gapOf ((K:ℚ) + 1) / 2 ^ n ≤ P + gapOf P ∧
    P + gapOf P < (K:ℚ) + 2 + gapOf ((K:ℚ) + 1) - gapOf ((K:ℚ) + 1) / 2 ^ n / 2 := by
  obtain ⟨lo, hi⟩ := row.window.2.2.2.2
  have ee : S ((K:ℚ) + 1) - ((K:ℚ) + 1) = gapOf ((K:ℚ) + 1) := by simp only [S]; ring
  rw [ee] at lo hi
  have h2 : gapOf ((K:ℚ) + 1) / 2 ^ (n + 1) = gapOf ((K:ℚ) + 1) / 2 ^ n / 2 := by
    rw [pow_succ]; ring
  rw [h2] at hi
  simp only [S] at lo hi
  constructor <;> linarith

/-- `N = M + 1 ≤ P` (the limit `N` cannot be skipped by `S P ≥ N`). -/
theorem two_le_P {K : ℕ} {P a b : ℚ} {n : ℕ} (row : PairedHigh P ((K:ℚ) + 1) a b n) :
    (K:ℚ) + 2 ≤ P := by
  obtain ⟨L1, -⟩ := window_u row
  have e0 := gapOf_pos ((K:ℚ) + 1)
  have Hg : gapOf ((K:ℚ) + 1) / 2 ^ n ≤ gapOf ((K:ℚ) + 1) :=
    div_le_self e0.le (one_le_pow₀ (by norm_num))
  have lim : Theorem6.Limit ((K:ℚ) + 2) := by
    have h := Theorem6.add_one_limit (add_one (Theorem6.integer_fusible K))
    rwa [show (K:ℚ) + 1 + 1 = (K:ℚ) + 2 by ring] at h
  exact Theorem6.limit_le_pred lim row.pred.1 (by show (K:ℚ) + 2 ≤ P + gapOf P; linarith)

/-- `a ∈ (M, M + 3E/4)` has base `K`, window 0 or 1 (generalizes `D2.low_window`). -/
theorem low_window {K : ℕ} {a : ℚ} (aK : (K:ℚ) + 1 < a)
    (hi : a < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ)) :
    (T a = 2 * a - ((K:ℚ) + 1) - gapOf (K:ℚ) ∧ a < (K:ℚ) + 1 + gapOf (K:ℚ) / 2) ∨
      (T a = 2 * a - ((K:ℚ) + 1) - 3 / 2 * gapOf (K:ℚ) ∧ (K:ℚ) + 1 + gapOf (K:ℚ) / 2 ≤ a) := by
  have E0 := gapOf_pos (K:ℚ)
  have b_eq := base_eq (K := K) aK.le (by linarith)
  have a1 : (1:ℚ) ≤ a := by have : (0:ℚ) ≤ K := by positivity
                            linarith
  have iv := strip_spec a1
  rw [b_eq] at iv
  obtain ⟨lo, up⟩ := iv.2.2.2.2
  have hT : T a = partner (base a) (base a + gapOf (base a)) a (idx a) := rfl
  rw [b_eq] at hT
  have ee : (K:ℚ) + gapOf (K:ℚ) - K = gapOf (K:ℚ) := by ring
  rw [ee] at lo up
  have hn : idx a = 0 ∨ idx a = 1 := by
    by_contra! h
    have h2 : 2 ≤ idx a := by omega
    have hp : (4:ℚ) ≤ 2 ^ (idx a) := by
      calc (4:ℚ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (idx a) := pow_le_pow_right₀ (by norm_num) h2
    have : gapOf (K:ℚ) / 2 ^ (idx a) ≤ gapOf (K:ℚ) / 4 :=
      div_le_div_of_nonneg_left E0.le (by norm_num) hp
    linarith
  rcases hn with h | h
  · left
    rw [h] at lo up hT
    refine ⟨?_, ?_⟩
    · rw [hT]; unfold partner; ring
    · rw [zero_add, pow_one] at up; linarith
  · right
    rw [h] at lo up hT
    refine ⟨?_, ?_⟩
    · rw [hT]; unfold partner; ring
    · rw [pow_one] at lo; linarith

/-- `value (τ + 1) = value τ / 2`. -/
theorem shift_value (τ : Word) : value (τ.map (· + 1)) = value τ / 2 := by
  have hv := value_shift (s := 1) (w := τ.map (· + 1)) (by
    intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega)
  have he : (τ.map (· + 1)).map (· - 1) = τ := by
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id τ]
    congr 1
  rw [he, pow_one] at hv
  linarith

theorem flat_trans {x y z : Word} (h1 : Flat x y) (h2 : Flat y z) : Flat x z :=
  ⟨h2.1.trans h1.1, fun i hi => (h1.2 i (lt_of_lt_of_le hi h2.1)).trans (h2.2 i hi)⟩

theorem flat_succ (τ : Word) : Flat τ (τ.map (· + 1)) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hi' : i < τ.length := by simpa using hi
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  omega

/-- The left operand: a sublist `x` of the shifted word of a fusible `Point K τ < P` is a limit at
level `K` (`x = []` gives `M`; otherwise `FlatStrict τ x`, dominance at level `K ≥ 2` or Lemma E/H at
level 1; Case D step 5, I1, I4). -/
theorem left_limit {P : ℚ} {K : ℕ} (hK : 1 ≤ K) (gP : IH P)
    {τ x : Word} (hτ : Valid τ) (fτ : IsFusible (Point K τ)) (lτ : Point K τ < P)
    (hx : x.Sublist (τ.map (· + 1))) : Limit (Point K x) := by
  cases x with
  | nil =>
    have e : Point K [] = (K:ℚ) + 1 := by simp [Point, value]
    rw [e]; exact Theorem6.add_one_limit (Theorem6.integer_fusible K)
  | cons c x' =>
    have ord : Ordered (τ.map (· + 1)) :=
      List.pairwise_map.mpr (hτ.1.1.imp (fun h => Nat.succ_lt_succ h))
    have hxo : Ordered (c :: x') := List.Pairwise.sublist hx ord
    have hxv : Valid (c :: x') := ⟨⟨hxo, fun i hi => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp (hx.subset hi); omega⟩, List.cons_ne_nil _ _⟩
    have fl : Flat τ (c :: x') := flat_trans (flat_succ τ) (wordList_flat_sublist ord hx)
    have st : FlatStrict τ (c :: x') := by
      refine ⟨fl, Or.inr ?_⟩
      obtain ⟨t0, τ', rfl⟩ : ∃ t0 τ', τ = t0 :: τ' := by
        cases τ with
        | nil => exact (hτ.2 rfl).elim
        | cons t0 τ' => exact ⟨t0, τ', rfl⟩
      obtain ⟨j, hj, hjc⟩ := List.mem_map.mp (hx.subset (by simp : c ∈ c :: x'))
      have : t0 ≤ j := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hτ.1.1).1 j hj).le
      show t0 < c
      omega
    exact strict_digits_limit hK gP fτ lτ ⟨τ, c :: x', hτ, hxv, rfl, rfl, Or.inl st⟩

/-- Generalizes `D2.limit_point` to levels `K, K+1`. -/
theorem limit_point {P b : ℚ} {K : ℕ} (hK : 1 ≤ K) (hP : (K:ℚ) + 1 < P) (gP : IH P)
    (hb : IsFusible b) (bP : b < P) {β τ x y : Word} (hβ : Valid β) (eb : Point (K + 1) β = b)
    (hτ : Valid τ) (fτ : IsFusible (Point K τ)) (lτ : Point K τ < P)
    (hx : x.Sublist (τ.map (· + 1))) (hy : Ordered y) (hy0 : y ≠ []) (hf : Flat β y)
    (hlt : value x < value y) :
    IsFusible ((K:ℚ) + 2 - (value x + value y) / 2) ∧
      ¬ IsSucc ((K:ℚ) + 2 - (value x + value y) / 2) := by
  have hlim := left_limit hK gP hτ fτ lτ hx
  have hyv : Valid y :=
    ⟨⟨hy, fun i hi => by
      have := wordList_flat_ge (k := 1) hf (fun j hj => by have := hβ.1.2 j hj; omega) i hi
      omega⟩, hy0⟩
  have hP' : ((K + 1 : ℕ) : ℚ) < P := by push_cast; exact hP
  have dom := (FusibleNumber.Theorem6.repaired_theorem6.2.2 P (K + 1) (by omega) hP' gP).2.2.1
  have hr : IsFusible (Point (K + 1) y) :=
    (dom.1 β y hβ hyv (eb.symm ▸ bP) (eb.symm ▸ hb)).1 hf
  have hbv : value β = (K:ℚ) + 2 - b := by rw [← eb]; unfold Point; push_cast; ring
  have hyb := flat_value hf
  have hx0 := value_nonneg x
  have b2 := (point_bounds (N := K + 1) hβ).1
  rw [eb] at b2
  push_cast at b2
  have legal : |Point K x - Point (K + 1) y| < 1 := by
    unfold Point; push_cast; rw [abs_lt]; constructor <;> linarith
  have e : (Point K x + Point (K + 1) y + 1) / 2 = (K:ℚ) + 2 - (value x + value y) / 2 := by
    unfold Point; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [← e]; exact IsFusible.fuse _ _ hlim.1 hr legal
  · rw [← e]; exact R2.limit_fuse_ns hlim.1 hlim.2.1 hlim.2.2 hr legal

/-- **The digit edit, general level** (generalizes `D2.build`; Case D steps 3-7). -/
theorem build {P b : ℚ} {K : ℕ} (hK : 1 ≤ K) (hP : (K:ℚ) + 1 < P) (gP : IH P) (hb : IsFusible b)
    (bP : b < P) {β τ : Word} (hβ : Valid β) (eb : Point (K + 1) β = b)
    (hτ : Valid τ) (fτ : IsFusible (Point K τ)) (lτ : Point K τ < P)
    {j : ℕ} {α : ℚ} (hα0 : 0 ≤ α) (hαB : α < value β) (hαj : α < bit j)
    (hβj : ∀ i ∈ β, j ≤ i + 1) (hg : EnxLimit.Grid (value (τ.map (· + 1)) - (bit j - α)) j) :
    IsFusible ((K:ℚ) + 2 - (value β - α) / 2) ∧ ¬ IsSucc ((K:ℚ) + 2 - (value β - α) / 2) := by
  have ord : Ordered (τ.map (· + 1)) :=
    List.pairwise_map.mpr (hτ.1.1.imp (fun h => Nat.succ_lt_succ h))
  rcases hα0.lt_or_eq with hα | hα
  · obtain ⟨hv, hs, ho, hm⟩ := D2.low_tail ord hg (by linarith) (by linarith [bit_pos j])
    obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := wordList_split_rec _ j β _ le_rfl hβ.1.1 ho hβj hm
      (by rw [hv]; linarith)
    have h := limit_point hK hP gP hb bP hβ eb hτ fτ lτ (hx.trans hs) hy hy0 hf hlt
    have e2 : value x + value y = value β - α := by rw [he, hv]; ring
    rwa [e2] at h
  · subst hα
    have h := limit_point hK hP gP hb bP hβ eb hτ fτ lτ (List.nil_sublist _) hβ.1.1 hβ.2
      (wordList_flat_refl β) (by rw [FusibleNumber.Theorem6.value_nil]; exact value_pos hβ.2)
    simpa [FusibleNumber.Theorem6.value_nil] using h

set_option maxHeartbeats 4000000 in
/-- **(D) The digit case** (Case D; ¶1): no HIGH row at base `M = K + 1` has
`a < M + 3E/4`, under smaller Good only. -/
theorem digit {K : ℕ} (hK : 1 ≤ K) {P a b : ℚ} {n : ℕ} (row : PairedHigh P ((K:ℚ) + 1) a b n)
    (ih : IH P) (ha : a < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ)) : False := by
  have s := row.split
  have sv : (a + b + 1) / 2 = P + gapOf P := s.value
  obtain ⟨L1, L2⟩ := window_u row
  have E0 := gapOf_pos (K:ℚ)
  have e0 := gapOf_pos ((K:ℚ) + 1)
  have E2 := gap_le_half (K:ℚ)
  have K1 : (1:ℚ) ≤ K := by exact_mod_cast hK
  have H0 : 0 < gapOf ((K:ℚ) + 1) / 2 ^ n := by positivity
  have Hg : gapOf ((K:ℚ) + 1) / 2 ^ n ≤ gapOf ((K:ℚ) + 1) :=
    div_le_self e0.le (one_le_pow₀ (by norm_num))
  have za : (K:ℚ) + 1 + 2 * gapOf ((K:ℚ) + 1) ≤ a := row.high
  have NP := two_le_P row
  have hPK : (K:ℚ) + 1 < P := by linarith
  have e8 := gap8 hK ih hPK
  obtain ⟨-, gM⟩ := good_M ih hPK
  have sep := gapsep hK ih hPK
  obtain ⟨f, hf⟩ : ∃ f, f = hmax (K:ℚ) + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = hmax ((K:ℚ) + 1) + 1 := ⟨_, rfl⟩
  have gf : gapOf (K:ℚ) = bit f := by rw [hf]; rfl
  have gG : gapOf ((K:ℚ) + 1) = bit G := by rw [hG]; rfl
  have fG : f + 3 ≤ G := by omega
  have hHb : gapOf ((K:ℚ) + 1) / 2 ^ n = bit (G + n) := by rw [gG, bit_add G n]
  -- `0 ≤ A - B < 2e`, `A = a - M`, `B = N - b`
  have hBA : (K:ℚ) + 2 - b ≤ a - ((K:ℚ) + 1) := by linarith
  have hBA2 : a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1) < (K:ℚ) + 2 - b := by linarith
  have bN : b < (K:ℚ) + 2 - gapOf ((K:ℚ) + 1) / 2 ^ n := by linarith
  have bP : b < P := by linarith
  have aP : a < P := lt_of_le_of_lt row.ordered bP
  have aK : (K:ℚ) + 1 < a := by linarith
  have a1 : (1:ℚ) ≤ a := by linarith
  have af := (ih a s.left aP) _ _ _ (strip_spec a1)
  change IsFusible (T a) ∧ hmax a = hmax (T a) + 1 at af
  have win := low_window aK ha
  have la : (K:ℚ) < T a ∧ T a < (K:ℚ) + 1 := by
    rcases win with ⟨e1, h⟩ | ⟨e1, h⟩ <;> rw [e1] <;> constructor <;> linarith
  obtain ⟨τ, hτ, eτ⟩ := D2.word_of (N := K) af.1 la.1 la.2
  obtain ⟨β, hβ, eb⟩ := D2.word_of (N := K + 1) s.right (by push_cast; linarith)
    (by push_cast; linarith)
  have hbv : value β = (K:ℚ) + 2 - b := by rw [← eb]; unfold Point; push_cast; ring
  have hτv : value τ = (K:ℚ) + 1 - T a := by rw [← eτ]; unfold Point; ring
  have htv : value (τ.map (· + 1)) = value τ / 2 := shift_value τ
  have fτ : IsFusible (Point K τ) := by rw [eτ]; exact af.1
  have lτ : Point K τ < P := by rw [eτ]; linarith [T_lt a1]
  have bld := @build P b K hK hPK ih s.right bP β τ hβ eb hτ fτ lτ
  have v0 : (0:ℚ) < (K:ℚ) + 1 := by positivity
  have ns : ¬ IsSucc ((K:ℚ) + 1) := (Theorem6.add_one_limit (Theorem6.integer_fusible K)).2.2
  have close : ∀ (α : ℚ) (k : ℕ),
      (k : ℚ) * (gapOf ((K:ℚ) + 1) / 2 ^ n) = (a - ((K:ℚ) + 1) - α) / 2 → 0 ≤ α →
      α < (K:ℚ) + 2 - b →
      IsFusible ((K:ℚ) + 2 - (value β - α) / 2) ∧ ¬ IsSucc ((K:ℚ) + 2 - (value β - α) / 2) →
      False := by
    intro α k hk hα0 hαB hfus
    refine coarse_shift_ih row v0 ns ih hfus.1 hfus.2 ?_ (k := k) ?_ ?_
    · rw [hbv]; linarith
    · rw [hbv, hk]; simp only [S]; linarith
    · rw [hbv]; linarith
  rcases win with ⟨e1, aw⟩ | ⟨e1, aw⟩
  · -- window 0: value (τ+1) = E/2 - A
    have htv0 : value (τ.map (· + 1)) = gapOf (K:ℚ) / 2 - (a - ((K:ℚ) + 1)) := by
      rw [htv, hτv, e1]; ring
    have bf1 : bit (f + 1) = gapOf (K:ℚ) / 2 := by rw [gf, bit_succ f]
    by_cases hB : 2 * (gapOf ((K:ℚ) + 1) / 2 ^ n) ≤ (K:ℚ) + 2 - b
    · -- `L` = leading power of `B`, `C = L ⌊A/L⌋`
      obtain ⟨c0, ρ, rfl⟩ : ∃ c0 ρ, β = c0 :: ρ := by
        cases β with
        | nil => exact (hβ.2 rfl).elim
        | cons c0 ρ => exact ⟨c0, ρ, rfl⟩
      have hb1 := head_bounds hβ.1.1
      rw [hbv] at hb1
      have cf : f + 1 < c0 := by
        apply D2.lt_of_bit_lt; rw [bf1]; linarith [hb1.1]
      have cG : c0 < G + n := by
        apply D2.lt_of_bit_lt; rw [← hHb]; linarith [hb1.2]
      obtain ⟨d, hd⟩ : ∃ d, G + n = c0 + 1 + d := ⟨G + n - 1 - c0, by omega⟩
      have Lp := bit_pos c0
      obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(a - ((K:ℚ) + 1)) / bit c0⌋ := ⟨_, rfl⟩
      have m0 : 0 ≤ m := by
        rw [hm]; exact Int.floor_nonneg.mpr (div_nonneg (by linarith) Lp.le)
      have fl1 : (m : ℚ) ≤ (a - ((K:ℚ) + 1)) / bit c0 := by rw [hm]; exact Int.floor_le _
      have fl2 : (a - ((K:ℚ) + 1)) / bit c0 < m + 1 := by rw [hm]; exact Int.lt_floor_add_one _
      rw [le_div_iff₀ Lp] at fl1
      rw [div_lt_iff₀ Lp] at fl2
      have hβj : ∀ i ∈ c0 :: ρ, c0 ≤ i + 1 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := (List.pairwise_cons.mp hβ.1.1).1 i hi; omega
      have hg : EnxLimit.Grid (value (τ.map (· + 1)) -
          (bit c0 - (a - ((K:ℚ) + 1) - m * bit c0))) c0 := by
        have eq : value (τ.map (· + 1)) - (bit c0 - (a - ((K:ℚ) + 1) - m * bit c0))
            = bit (f + 1) - ((m + 1 : ℤ) : ℚ) / 2 ^ c0 := by
          rw [htv0, bf1]; push_cast
          have h2 : bit c0 = 1 / 2 ^ c0 := rfl
          rw [h2]; field_simp; ring
        rw [eq]; exact gSub (gPow (f + 1) c0 (by omega)) ⟨m + 1, rfl⟩
      have f' := bld (j := c0) (α := a - ((K:ℚ) + 1) - m * bit c0) (by nlinarith)
        (by rw [hbv]; nlinarith [hb1.1]) (by nlinarith) hβj hg
      refine close _ (m.toNat * 2 ^ d) ?_ (by nlinarith) (by nlinarith [hb1.1]) f'
      have mt : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg m0
      rw [hHb, hd]; push_cast; rw [mt]
      have pb := D2.pow_bit c0 d
      have e2 : (m : ℚ) * 2 ^ d * bit (c0 + 1 + d) = m * ((2:ℚ) ^ d * bit (c0 + 1 + d)) := by ring
      rw [e2, pb]; ring
    · -- `C = 2e`, split at `bit j = 2H`
      push_neg at hB
      obtain ⟨j, hj⟩ : ∃ j, G + n = j + 1 := ⟨G + n - 1, by omega⟩
      have bj : bit j = 2 * (gapOf ((K:ℚ) + 1) / 2 ^ n) := by
        rw [hHb, hj, bit_succ j]; ring
      have gj : 2 * gapOf ((K:ℚ) + 1) = bit (G - 1) := by
        rw [gG]; obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
        rw [bit_succ G', show G' + 1 - 1 = G' by omega]; ring
      have hβj : ∀ i ∈ β, j ≤ i + 1 := by
        intro i hi
        have := wordList_gt_of_value_lt hβ.1.1 (j := j) (by rw [hbv, bj]; linarith) i hi
        omega
      have hg : EnxLimit.Grid (value (τ.map (· + 1)) -
          (bit j - (a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1)))) j := by
        have eq : value (τ.map (· + 1)) - (bit j - (a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1)))
            = bit (f + 1) - bit (G - 1) - bit j := by
          rw [htv0, ← gj, bf1]; ring
        rw [eq]
        exact gSub (gSub (gPow (f + 1) j (by omega)) (gPow (G - 1) j (by omega))) (gPow j j le_rfl)
      have hα0 : 0 ≤ a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1) := by linarith
      have hαB : a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1) < value β := by rw [hbv]; linarith
      have hαj : a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1) < bit j := by rw [bj]; linarith
      have f' := bld hα0 hαB hαj hβj hg
      have e2 : ((2 ^ n : ℕ) : ℚ) * (gapOf ((K:ℚ) + 1) / 2 ^ n)
          = (a - ((K:ℚ) + 1) - (a - ((K:ℚ) + 1) - 2 * gapOf ((K:ℚ) + 1))) / 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
      exact close _ (2 ^ n) e2 hα0 (by linarith) f'
  · -- window 1: value (τ+1) = 3E/4 - A; `C = E/2`, split at `bit (f+2) = E/4`
    have htv1 : value (τ.map (· + 1)) = 3 / 4 * gapOf (K:ℚ) - (a - ((K:ℚ) + 1)) := by
      rw [htv, hτv, e1]; ring
    have b2 : bit (f + 2) = gapOf (K:ℚ) / 4 := by rw [gf, bit_add f 2]; norm_num
    have hβj : ∀ i ∈ β, f + 2 ≤ i + 1 := by
      intro i hi
      have := wordList_gt_of_value_lt hβ.1.1 (j := f) (by rw [hbv, ← gf]; linarith) i hi
      omega
    have hg : EnxLimit.Grid (value (τ.map (· + 1)) -
        (bit (f + 2) - (a - ((K:ℚ) + 1) - gapOf (K:ℚ) / 2))) (f + 2) := by
      have eq : value (τ.map (· + 1)) - (bit (f + 2) - (a - ((K:ℚ) + 1) - gapOf (K:ℚ) / 2)) = 0 := by
        rw [htv1, b2]; ring
      rw [eq]; exact ⟨0, by simp⟩
    have f' := bld (j := f + 2) (α := a - ((K:ℚ) + 1) - gapOf (K:ℚ) / 2) (by linarith)
      (by rw [hbv]; linarith) (by rw [b2]; linarith) hβj hg
    obtain ⟨d, hd⟩ : ∃ d, G + n = f + 2 + d := ⟨G + n - (f + 2), by omega⟩
    refine close _ (2 ^ d) ?_ (by linarith) (by linarith) f'
    rw [hHb, hd, bit_add (f + 2) d, b2]; push_cast; field_simp; try ring

/-! ## 3. Regrouping (¶2-4) -/

/-- The canonical split `t = c(t) ~ T t` with `0 ≤ T t - c(t) < 1`, `t - T t ≤ m(base t)`, and
`c(t) ∈ [S(base t), Z(base t))`. -/
theorem canon {t : ℚ} (t1 : 1 ≤ t) :
    IsFusible (Splits.sj (base t) (idx t + 1)) ∧
    (Splits.sj (base t) (idx t + 1) + T t + 1) / 2 = t ∧
    0 ≤ T t - Splits.sj (base t) (idx t + 1) ∧ T t - Splits.sj (base t) (idx t + 1) < 1 ∧
    t - T t ≤ gapOf (base t) ∧ base t + gapOf (base t) ≤ Splits.sj (base t) (idx t + 1) ∧
    Splits.sj (base t) (idx t + 1) < base t + 2 * gapOf (base t) := by
  have bs := base_spec t1
  have iv := strip_spec t1
  have g0 := gapOf_pos (base t)
  have gh := gap_le_half (base t)
  have eqc : Splits.sj (base t) (idx t + 1)
      = base t + 2 * gapOf (base t) - gapOf (base t) / 2 ^ (idx t) := by
    rw [Splits.sj_c, show hmax (base t) + (idx t + 1) = hmax (base t) + 1 + idx t by omega,
      Splits.pw_add]
    rfl
  have hT : T t = 2 * t - 1 - Splits.sj (base t) (idx t + 1) := by
    show partner (base t) (base t + gapOf (base t)) t (idx t) = _
    rw [eqc]; unfold partner; ring
  obtain ⟨lo, up⟩ := iv.2.2.2.2
  have ee : base t + gapOf (base t) - base t = gapOf (base t) := by ring
  rw [ee] at lo up
  have half : gapOf (base t) / 2 ^ (idx t + 1) = gapOf (base t) / 2 ^ (idx t) / 2 := by
    rw [pow_succ]; ring
  rw [half] at up
  have Hk : 0 < gapOf (base t) / 2 ^ (idx t) := by positivity
  have Hle : gapOf (base t) / 2 ^ (idx t) ≤ gapOf (base t) :=
    div_le_self g0.le (one_le_pow₀ (by norm_num))
  refine ⟨(Splits.sj_fus bs.1 _).1, by rw [hT]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT, eqc]; linarith
  · rw [hT, eqc]; linarith
  · rw [hT, eqc]; linarith
  · rw [eqc]; linarith
  · rw [eqc]; linarith

theorem regroup {a b ca Ta cb Tb : ℚ} (fa : IsFusible ca) (fTa : IsFusible Ta) (fb : IsFusible cb)
    (fTb : IsFusible Tb) (ea : (ca + Ta + 1) / 2 = a) (eb : (cb + Tb + 1) / 2 = b)
    (lc : |ca - cb| < 1) (lT : |Ta - Tb| < 1)
    (da0 : 0 ≤ Ta - ca) (da1 : Ta - ca < 1) (db0 : 0 ≤ Tb - cb) (db1 : Tb - cb < 1) :
    Split ((a + b + 1) / 2) ((ca + cb + 1) / 2) ((Ta + Tb + 1) / 2) ∧
      (ca + cb + 1) / 2 ≤ (Ta + Tb + 1) / 2 := by
  refine ⟨⟨IsFusible.fuse _ _ fa fb lc, IsFusible.fuse _ _ fTa fTb lT, ?_, ?_⟩, by linarith⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [← ea, ← eb]; ring

/-- **Named premise I3 (record-low), above the run of `M - 1`** (used for the medial frame): under smaller Good, every
fusible `y` with `Z(M-1) ≤ y < M` has `h(y) ≥ h(M-1) + 1`. Used only in the medial range `a ≥ M + E`. -/
def RecordLow : Prop := ∀ (K : ℕ) (P y : ℚ), 1 ≤ K → (K:ℚ) + 1 < P → IH P → IsFusible y →
  Z (K:ℚ) ≤ y → y < (K:ℚ) + 1 → hmax (K:ℚ) + 1 ≤ hmax y

/-- Medial range: a base in `[S(M-1), M)` has gap at most `E/2` (run part by ENX Cor. 2.13, the rest
by `RecordLow`). -/
theorem medial_gap (rl : RecordLow) {K : ℕ} (hK : 1 ≤ K) {P t : ℚ} (hP : (K:ℚ) + 1 < P) (ih : IH P)
    (lo : (K:ℚ) + 1 + gapOf (K:ℚ) ≤ t) (hi : t < (K:ℚ) + 2) :
    (K:ℚ) + gapOf (K:ℚ) ≤ base t ∧ base t < (K:ℚ) + 1 ∧ gapOf (base t) ≤ gapOf (K:ℚ) / 2 := by
  have hKf := Theorem6.integer_fusible K
  have E0 := gapOf_pos (K:ℚ)
  have t1 : (1:ℚ) ≤ t := by have : (0:ℚ) ≤ K := by positivity
                            linarith
  have bs := base_spec t1
  have sK : IsFusible ((K:ℚ) + gapOf (K:ℚ)) := (succ_eq hKf).1
  have b1 : (K:ℚ) + gapOf (K:ℚ) ≤ base t := bs.2.2 _ sK (by linarith)
  have b2 : base t < (K:ℚ) + 1 := by linarith [bs.2.1]
  refine ⟨b1, b2, ?_⟩
  have hh : hmax (K:ℚ) + 1 ≤ hmax (base t) := by
    by_cases hz : Z (K:ℚ) ≤ base t
    · exact rl K P (base t) hK hP ih bs.1 hz b2
    · push_neg at hz
      have tg := Cell.two_gapOf (K:ℚ)
      obtain ⟨j, hj, hjh⟩ := run_char hKf bs.1 (by linarith) (by simp only [Z] at hz; linarith)
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        norm_num at hj
        linarith
      · omega
  have := gap_le_shift (x := (K:ℚ)) (z := base t) (k := 1) hh
  simpa using this

/-- Edit range: `base b ∈ [M - E, M)` has gap at most `E/4` (grid bound with `I2'`). -/
theorem edit_gap {K : ℕ} (hK : 1 ≤ K) {P b : ℚ} (hP : (K:ℚ) + 1 < P) (ih : IH P)
    (lo : (K:ℚ) + 2 - gapOf (K:ℚ) ≤ b) (hi : b < (K:ℚ) + 2 - gapOf (K:ℚ) / 2) :
    (K:ℚ) + 1 - gapOf (K:ℚ) ≤ base b ∧ base b < (K:ℚ) + 1 ∧ gapOf (base b) ≤ gapOf (K:ℚ) / 4 := by
  obtain ⟨fy, -⟩ := good_M ih hP
  have sep := gapsep hK ih hP
  have E0 := gapOf_pos (K:ℚ)
  have E2 := gap_le_half (K:ℚ)
  have b1 : (1:ℚ) ≤ b := by have : (1:ℚ) ≤ K := by exact_mod_cast hK
                            linarith
  have bs := base_spec b1
  have h1 : (K:ℚ) + 1 - gapOf (K:ℚ) ≤ base b := bs.2.2 _ fy (by linarith)
  have h2 : base b < (K:ℚ) + 1 := by linarith [bs.2.1]
  refine ⟨h1, h2, ?_⟩
  have gy : EnxLimit.Grid ((K:ℚ) + 1 - gapOf (K:ℚ)) (hmax (K:ℚ) + 2) := by
    show EnxLimit.Grid ((K:ℚ) + 1 - 1 / 2 ^ (hmax (K:ℚ) + 1)) (hmax (K:ℚ) + 2)
    exact gSub (gAdd ⟨(K : ℤ) * 2 ^ (hmax (K:ℚ) + 2), by push_cast; field_simp⟩ (gOne _))
      (gPow _ _ (by omega))
  have q : (1:ℚ) / 2 ^ (hmax (K:ℚ) + 2) = gapOf (K:ℚ) / 2 := by
    show (1:ℚ) / 2 ^ (hmax (K:ℚ) + 2) = 1 / 2 ^ (hmax (K:ℚ) + 1) / 2
    rw [show hmax (K:ℚ) + 2 = hmax (K:ℚ) + 1 + 1 by omega, pow_succ]; ring
  have hk := SW.hmax_base_ge b1 fy (by linarith) (by rw [q]; linarith) gy sep
  have := gap_le_shift (x := (K:ℚ)) (z := base b) (k := 2) hk
  have e4 : gapOf (K:ℚ) / 2 ^ 2 = gapOf (K:ℚ) / 4 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- **(R) Regrouping** (¶2-4): a HIGH row with `a ≥ M + 3E/4` regroups at the same `u` into
`u = L ~ Q`, `L ≤ Q`, `L < M + 3E/4`. -/
theorem reroute (rl : RecordLow) {K : ℕ} (hK : 1 ≤ K) {P a b : ℚ} {n : ℕ}
    (row : PairedHigh P ((K:ℚ) + 1) a b n) (ih : IH P)
    (ha : (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ) ≤ a) :
    ∃ L Q, Split (S P) L Q ∧ L ≤ Q ∧ L < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ) := by
  have s := row.split
  have sv : (a + b + 1) / 2 = P + gapOf P := s.value
  obtain ⟨L1, L2⟩ := window_u row
  have E0 := gapOf_pos (K:ℚ)
  have e0 := gapOf_pos ((K:ℚ) + 1)
  have E2 := gap_le_half (K:ℚ)
  have K1 : (1:ℚ) ≤ K := by exact_mod_cast hK
  have H0 : 0 < gapOf ((K:ℚ) + 1) / 2 ^ n := by positivity
  have Hg : gapOf ((K:ℚ) + 1) / 2 ^ n ≤ gapOf ((K:ℚ) + 1) :=
    div_le_self e0.le (one_le_pow₀ (by norm_num))
  have NP := two_le_P row
  have hPK : (K:ℚ) + 1 < P := by linarith
  have e8 := gap8 hK ih hPK
  have za : (K:ℚ) + 1 + 2 * gapOf ((K:ℚ) + 1) ≤ a := row.high
  have ab := row.ordered
  have bN : b < (K:ℚ) + 2 := by linarith
  have bP : b < P := by linarith
  have aP : a < P := lt_of_le_of_lt ab bP
  have a1 : (1:ℚ) ≤ a := by linarith
  have b1 : (1:ℚ) ≤ b := by linarith
  obtain ⟨fca, eqa, da0, da1, dla, bca, cza⟩ := canon a1
  obtain ⟨fcb, eqb, db0, db1, dlb, bcb, czb⟩ := canon b1
  have fTa : IsFusible (T a) := ((ih a s.left aP) _ _ _ (strip_spec a1)).1
  have fTb : IsFusible (T b) := ((ih b s.right bP) _ _ _ (strip_spec b1)).1
  have Ta_lt := T_lt a1
  have Tb_lt := T_lt b1
  have limK1 : Limit ((K:ℚ) + 1) := Theorem6.add_one_limit (Theorem6.integer_fusible K)
  have zb : base b < (K:ℚ) + 1 → base b + 2 * gapOf (base b) ≤ (K:ℚ) + 1 :=
    fun h => MD.run_end_le (base_spec b1).1 limK1 h
  have za' : base a < (K:ℚ) + 1 → base a + 2 * gapOf (base a) ≤ (K:ℚ) + 1 :=
    fun h => MD.run_end_le (base_spec a1).1 limK1 h
  set ca := Splits.sj (base a) (idx a + 1) with hca
  set cb := Splits.sj (base b) (idx b + 1) with hcb
  have gb0 := gapOf_pos (base b)
  have fin : ∀ L Q, Split ((a + b + 1) / 2) L Q → L ≤ Q →
      L < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ) →
      ∃ L Q, Split (S P) L Q ∧ L ≤ Q ∧ L < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ) := by
    intro L Q sp LQ Ls
    rw [s.value] at sp
    exact ⟨L, Q, sp, LQ, Ls⟩
  by_cases hE : a < (K:ℚ) + 1 + gapOf (K:ℚ)
  · -- edit range: base a = M - 1, base b ∈ [M - E, M) with gap ≤ E/4
    have ba := base_eq (K := K) (by linarith) hE
    rw [ba] at dla bca cza
    have bL : (K:ℚ) + 2 - gapOf (K:ℚ) ≤ b := by linarith
    have bH : b < (K:ℚ) + 2 - gapOf (K:ℚ) / 2 := by linarith
    obtain ⟨gb1, gb2, gb3⟩ := edit_gap hK hPK ih bL bH
    have zb' := zb gb2
    obtain ⟨sp, LQ⟩ := regroup fca fTa fcb fTb eqa eqb
      (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
      da0 da1 db0 db1
    exact fin _ _ sp LQ (by linarith)
  · -- medial range: both bases in [S(M-1), M) with gap ≤ E/2
    push_neg at hE
    obtain ⟨ga1, ga2, ga3⟩ := medial_gap rl hK hPK ih hE (by linarith)
    obtain ⟨gb1, gb2, gb3⟩ := medial_gap rl hK hPK ih (le_trans hE ab) bN
    have za'' := za' ga2
    have zb' := zb gb2
    have ga0 := gapOf_pos (base a)
    obtain ⟨sp, LQ⟩ := regroup fca fTa fcb fTb eqa eqb
      (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
      da0 da1 db0 db1
    exact fin _ _ sp LQ (by linarith)

/-! ## 4. IntBase -/

/-- **IntBase from the record-low premise.** At an integer base `M ≥ 2`, the first successor of every
limit `P` in a window of `M` has a split with a child below `Z M`, under smaller Good. -/
theorem intBase_of_recordLow (rl : RecordLow) : EB.IntBase := by
  intro M P n M2 hP iv ih
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  push_cast at iv ⊢
  have vpos : (0:ℚ) < (K:ℚ) + 1 := by positivity
  have ivu := raised_iv hP.1 vpos iv
  have SPf : IsFusible (S P) := (succ_eq hP.1).1
  obtain ⟨a, b, s, ab, -⟩ := EB.tallest' SPf (by simp only [S]; linarith [gapOf_pos P, hP.2.1])
  by_cases nh : a < Z ((K:ℚ) + 1)
  · exact ⟨a, b, s, nh⟩
  have row : PairedHigh P ((K:ℚ) + 1) a b n := ⟨hP, ivu, s, ab, le_of_not_gt nh⟩
  by_cases ha : a < (K:ℚ) + 1 + 3 / 4 * gapOf (K:ℚ)
  · exact (digit hK row ih ha).elim
  obtain ⟨L, Q, s', LQ, Ls⟩ := reroute rl hK row ih (le_of_not_gt ha)
  by_cases nh' : L < Z ((K:ℚ) + 1)
  · exact ⟨L, Q, s', nh'⟩
  exact (digit hK ⟨hP, ivu, s', LQ, le_of_not_gt nh'⟩ ih Ls).elim

/-! ## 5. RecordLow, proved (Lemma 1(1), (H1))

For fusible `w ∈ (K, K+1)` put `e = h(K) + 1` (so `m(K) = 2^-e`, word of `S K` is `[1..e]`). The least
point `z` of the `2^-(e+1)` grid above `w` satisfies `w < z ≤ w + 2^-(e+1)`, `z ≤ K + 1`, and (if `z < K+1`)
the word of `K + 1 - z` has entries in `[1, e+1]` and length at most `e` (length `e+1` would force
`z = K + 2^-(e+1) < S K ≤ w`), so it is flat-dominated by `[1..e]`; Theorem 6 at level `K` (dominance
for `K ≥ 2`, Lemma E/H for `K = 1`, both under smaller Good) makes `z` fusible. Hence the successor gap
of `w` is below `m(K)`, i.e. `h(w) ≥ h(K) + 1`. -/

theorem flat_fus {P : ℚ} {K : ℕ} (hK : 1 ≤ K) (gP : IH P) (hKP : (K:ℚ) + 1 < P)
    {x y : Word} (hx : Valid x) (hy : Valid y) (fx : IsFusible (Point K x)) (lx : Point K x < P)
    (hf : Flat x y) : IsFusible (Point K y) := by
  by_cases h2 : 2 ≤ K
  · have hP' : (K:ℚ) < P := by linarith
    exact ((FusibleNumber.Theorem6.repaired_theorem6.2.2 P K h2 hP' gP).2.2.1.1 x y hx hy lx fx).1 hf
  · have h1 : K = 1 := by omega
    subst h1
    cases x with
    | nil => exact (hx.2 rfl).elim
    | cons a xs =>
      cases y with
      | nil => exact (hy.2 rfl).elim
      | cons b ys => exact (FusibleNumber.Theorem6.level_one_dominance hx.1 hy.1 hf).1 fx

theorem value_range' (s n : ℕ) : value (List.range' (s + 1) n) = bit s - bit (s + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, value_cons, ih (s + 1), show s + 1 + n = s + (n + 1) by omega, bit_succ s]
    ring

theorem value_range1 (n : ℕ) : value (List.range' 1 n) = 1 - bit n := by
  have h := value_range' 0 n
  simpa using h

theorem range_ordered (s n : ℕ) : Ordered (List.range' s n) := by
  show List.Pairwise (· < ·) (List.range' s n)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range']
  omega

theorem ordered_ge : ∀ {l : Word} {b : ℕ}, Ordered l → (∀ j ∈ l, b ≤ j) →
    ∀ (i : ℕ) (hi : i < l.length), b + i ≤ l[i]
  | [], _, _, _, i, hi => by simp at hi
  | a :: l, b, ho, hb, i, hi => by
    cases i with
    | zero => simpa using hb a (by simp)
    | succ i =>
      have ho' : Ordered l := (List.pairwise_cons.mp ho).2
      have hb' : ∀ j ∈ l, b + 1 ≤ j := fun j hj => by
        have := (List.pairwise_cons.mp ho).1 j hj; have := hb a (by simp); omega
      have := ordered_ge ho' hb' i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      omega

theorem ordered_le : ∀ {l : Word} {n : ℕ}, Ordered l → (∀ j ∈ l, j ≤ n) →
    ∀ (i : ℕ) (hi : i < l.length), l[i] + (l.length - 1 - i) ≤ n
  | [], _, _, _, i, hi => by simp at hi
  | a :: l, n, ho, hn, i, hi => by
    have ho' : Ordered l := (List.pairwise_cons.mp ho).2
    have hn' : ∀ j ∈ l, j ≤ n := fun j hj => hn j (by simp [hj])
    cases i with
    | zero =>
      cases l with
      | nil => simpa using hn a (by simp)
      | cons c l' =>
        have h0 := ordered_le ho' hn' 0 (by simp)
        have hac : a < c := (List.pairwise_cons.mp ho).1 c (by simp)
        simp only [List.getElem_cons_zero, List.length_cons] at h0 ⊢
        omega
    | succ i =>
      have := ordered_le ho' hn' i (by simpa using hi)
      simp only [List.getElem_cons_succ, List.length_cons]
      omega

theorem len_le {l : Word} {n : ℕ} (ho : Ordered l) (h1 : ∀ j ∈ l, 1 ≤ j) (hn : ∀ j ∈ l, j ≤ n) :
    l.length ≤ n := by
  rcases Nat.eq_zero_or_pos l.length with h | h
  · omega
  · have a := ordered_ge ho h1 (l.length - 1) (by omega)
    have b := hn _ (List.getElem_mem (by omega : l.length - 1 < l.length))
    omega

theorem forced {l : Word} {n : ℕ} (ho : Ordered l) (h1 : ∀ j ∈ l, 1 ≤ j) (hn : ∀ j ∈ l, j ≤ n)
    (hl : l.length = n) : l = List.range' 1 n := by
  apply List.ext_getElem (by simp [hl])
  intro i hi1 hi2
  have a := ordered_ge ho h1 i hi1
  have b := ordered_le ho hn i hi1
  simp only [List.getElem_range']
  omega

theorem flat_range {l : Word} {n : ℕ} (ho : Ordered l) (h1 : ∀ j ∈ l, 1 ≤ j) (hn : l.length ≤ n) :
    Flat (List.range' 1 n) l := by
  refine ⟨by simpa using hn, fun i hi => ?_⟩
  have a := ordered_ge ho h1 i hi
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.getElem_range']
  omega

/-- **(H1) record-low at every integer `K ≥ 1`** under smaller Good: fusible `w ∈ (K, K+1)` has
`h(w) ≥ h(K) + 1`. -/
theorem recordLow_H1 {K : ℕ} (hK : 1 ≤ K) {P w : ℚ} (hP : (K:ℚ) + 1 < P) (ih : IH P)
    (fw : IsFusible w) (lo : (K:ℚ) < w) (hi : w < (K:ℚ) + 1) : hmax (K:ℚ) + 1 ≤ hmax w := by
  have hKf := Theorem6.integer_fusible K
  obtain ⟨e, he⟩ : ∃ e, e = hmax (K:ℚ) + 1 := ⟨_, rfl⟩
  have gK : gapOf (K:ℚ) = bit e := by rw [he]; rfl
  have e1 : 1 ≤ e := by omega
  have up := bit_pos e
  have bb : bit (e + 1) = bit e / 2 := bit_succ e
  have be1 : bit e ≤ 1 / 2 := by rw [← gK]; exact gap_le_half _
  have wS : (K:ℚ) + bit e ≤ w := by
    by_contra h; push_neg at h
    have h' : w < (K:ℚ) + gapOf (K:ℚ) := by rw [gK]; exact h
    exact (succ_eq hKf).2 w fw ⟨lo, h'⟩
  -- the least point of the 2^-(e+1) grid above `w`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊w * 2 ^ (e + 1)⌋ := ⟨_, rfl⟩
  have p0 : (0:ℚ) < 2 ^ (e + 1) := by positivity
  have fl1 : (m:ℚ) ≤ w * 2 ^ (e + 1) := by rw [hm]; exact Int.floor_le _
  have fl2 : w * 2 ^ (e + 1) < m + 1 := by rw [hm]; exact Int.lt_floor_add_one _
  have bdef : bit (e + 1) = 1 / 2 ^ (e + 1) := rfl
  obtain ⟨z, hz⟩ : ∃ z : ℚ, z = ((m + 1 : ℤ) : ℚ) / 2 ^ (e + 1) := ⟨_, rfl⟩
  have zeq : z = (m:ℚ) / 2 ^ (e + 1) + bit (e + 1) := by rw [hz, bdef]; push_cast; ring
  have zw : z ≤ w + bit (e + 1) := by
    have h1 : (m:ℚ) / 2 ^ (e + 1) ≤ w := by rw [div_le_iff₀ p0]; linarith
    linarith
  have wz : w < z := by
    have h1 : w < ((m:ℚ) + 1) / 2 ^ (e + 1) := by rw [lt_div_iff₀ p0]; linarith
    have h2 : z = ((m:ℚ) + 1) / 2 ^ (e + 1) := by rw [hz]; push_cast; ring
    linarith
  have gz : EnxLimit.Grid z (e + 1) := ⟨m + 1, hz⟩
  have zN : z ≤ (K:ℚ) + 1 := by
    have h0 := mul_lt_mul_of_pos_right hi p0
    have h1 : (m:ℚ) < ((((K:ℤ) + 1) * 2 ^ (e + 1) : ℤ) : ℚ) := by push_cast; linarith
    have h2 : m + 1 ≤ ((K:ℤ) + 1) * 2 ^ (e + 1) := Int.add_one_le_iff.mpr (by exact_mod_cast h1)
    have h3 : ((m + 1 : ℤ) : ℚ) ≤ ((((K:ℤ) + 1) * 2 ^ (e + 1) : ℤ) : ℚ) := by exact_mod_cast h2
    rw [hz, div_le_iff₀ p0]; push_cast at h3 ⊢; linarith
  have fz : IsFusible z := by
    rcases zN.lt_or_eq with zN' | zN'
    · have dpos : 0 < (K:ℚ) + 1 - z := by linarith
      have b0 : bit 0 = (1:ℚ) := by norm_num
      have dlt : (K:ℚ) + 1 - z < bit 0 := by rw [b0]; linarith
      have dg : EnxLimit.Grid ((K:ℚ) + 1 - z) (0 + (e + 1)) := by
        rw [zero_add]
        exact gSub (gAdd ⟨(K : ℤ) * 2 ^ (e + 1), by push_cast; field_simp⟩ (gOne _)) gz
      obtain ⟨t, ht, tv, tb⟩ := FusibleNumber.Theorem6.digits_of_grid (e + 1) 0 _ dg dpos.le dlt
      have tne : t ≠ [] := by
        intro h; rw [h, FusibleNumber.Theorem6.value_nil] at tv; linarith
      have t1 : ∀ j ∈ t, 1 ≤ j := fun j hj => by have := (tb j hj).1; omega
      have tE : ∀ j ∈ t, j ≤ e + 1 := fun j hj => by have := (tb j hj).2; omega
      have tlen : t.length ≤ e := by
        rcases (len_le ht t1 tE).lt_or_eq with h | h
        · omega
        · exfalso
          rw [forced ht t1 tE h, value_range1] at tv
          linarith
      have tv' : Valid t := ⟨⟨ht, fun j hj => by have := t1 j hj; omega⟩, tne⟩
      have xv : Valid (List.range' 1 e) := by
        refine ⟨⟨range_ordered 1 e, fun j hj => ?_⟩, ?_⟩
        · obtain ⟨i, -, rfl⟩ := List.mem_range'.mp hj; omega
        · intro h; have := congrArg List.length h; simp at this; omega
      have px : Point K (List.range' 1 e) = (K:ℚ) + bit e := by
        unfold Point; rw [value_range1]; ring
      have fx : IsFusible (Point K (List.range' 1 e)) := by
        rw [px, ← gK]; exact (succ_eq hKf).1
      have lx : Point K (List.range' 1 e) < P := by rw [px]; linarith
      have h := flat_fus hK ih hP xv tv' fx lx (flat_range ht t1 tlen)
      have pt : Point K t = z := by unfold Point; rw [tv]; ring
      rwa [pt] at h
    · rw [zN']; exact add_one hKf
  -- the successor gap of `w` is below `m(K) = bit e`
  have gw : gapOf w < bit e := by
    by_contra hc; push_neg at hc
    exact (succ_eq fw).2 z fz ⟨wz, by change z < w + gapOf w; linarith⟩
  by_contra hc; push_neg at hc
  have := gap_le_shift (x := w) (z := (K:ℚ)) (k := 0) (by omega)
  simp only [pow_zero, div_one] at this
  rw [gK] at this
  linarith

/-- `RecordLow`, proved. -/
theorem recordLow_proved : RecordLow := by
  intro K P y hK hP ih fy lo hi
  have g0 := gapOf_pos (K:ℚ)
  exact recordLow_H1 hK hP ih fy (by simp only [Z] at lo; linarith) hi

/-- **IntBase holds** (EveryBand.lean), standard axioms. -/
theorem intBase_holds : EB.IntBase := intBase_of_recordLow recordLow_proved

/-- **The every-band theorem with IntBase discharged**: 7.1 for every fusible from Item1, Item2,
Item4 and Item3. -/
theorem conj_7_1_everyband_ib (i1 : EB.Item1) (i2 : EB.Item2) (i3 : EB.Item3) (i4 : EB.Item4)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  EB.conj_7_1_everyband i1 i2 i3 i4 intBase_holds iv hq

/-- The every-band theorem with IntBase replaced by the narrower record-low premise. -/
theorem conj_7_1_everyband_rl (i1 : EB.Item1) (i2 : EB.Item2) (i3 : EB.Item3) (i4 : EB.Item4)
    (rl : RecordLow) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  EB.conj_7_1_everyband i1 i2 i3 i4 (intBase_of_recordLow rl) iv hq

end IB
end
end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.IB.coarse_shift_ih
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.gapsep
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.digit
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.reroute
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.intBase_of_recordLow
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.conj_7_1_everyband_rl
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.recordLow_H1
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.recordLow_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.intBase_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.IB.conj_7_1_everyband_ib
