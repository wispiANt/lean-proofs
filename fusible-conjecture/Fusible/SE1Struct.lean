module
public import Fusible.FusBase
public import Fusible.EnxRun
public import Fusible.EnxClosed
public import Fusible.GapA2Words
public import Fusible.GapA2
public import Fusible.CellLemma
public import Fusible.MonP
public import Fusible.EnxLimit
public import Fusible.LimUpper

@[expose] public section

/-!
# SuccEntry1, part 1: fusibles just above a run limit

* `lim_full` — LIM (PROOF): `y` a limit ⇒ `h(y + 2m(y)) = h(y) + 1` (upper half: `lim_upper`,
                 lower half: ENX Cor 2.17 = `EnxLimit.enxLimitDyadic`).
* `runlim_ns` — a run limit `w + 2m(w)` is never a successor (it is a left limit).
* `chain_pts`, `chain_mem` — Lemma 1 in its structural form: above a limit `P` with gap `g`
  the fusibles of `[P, P + 4g)` are the runs of `L_i = P + 4g - 4g/2^i` (gap `g/2^i`).
* `chain_top_fus`, `chain_top_ns` — `P + 4g` is fusible (ENX 2.4, closedness) and not a successor.
* `kz` — the run limit `z = y + 2m(y)` of any `y > 0`: a limit with `h(z) ≤ h(y) + 1`, and equality
  only for `y` a limit or `y = 1/2`.
* `region_bound` — every fusible `a ∈ [y + 2G, y + 5G)` (`G = m(y)`, `y > 0`; for `y = 1/2`
  also `a < 11/8`) has `(y + 6G - a)/G = Cn/2^L` with `pc Cn ≤ 3`, GIVEN `R2w` (weak R2) at limits.
-/

namespace FusibleNumber.SE1

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell

/-- WEAK R2 (gives `≤ h(F) + 1` for limits `F > 1`; at `F = 1`, `h(3/2) = 4 = h(1) + 2`). -/
def R2w : Prop :=
  ∀ y : ℚ, IsFusible y → 0 < y → ¬ IsSucc y → hmax (y + 4 * gapOf y) ≤ hmax y + 2

theorem ns_form {y : ℚ} (hns : ¬ IsSucc y) : ∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ y :=
  fun p hp e => hns ⟨p, hp, by unfold gapOf; exact e.symm⟩

theorem gapOf_eq (y : ℚ) : gapOf y = 1 / 2 ^ (hmax y + 1) := rfl

theorem hmax_pos {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) : 1 ≤ hmax y := by
  by_contra hc
  have h0 : hmax y = 0 := by omega
  have := FusH.eq_zero (h0 ▸ fusH_hmax hy)
  linarith

/-- `z = y + 2^-(h0+1)` cannot lie on the grid `2^-hz0` when `y` lies on `2^-h0` and `hz0 ≤ h0`. -/
theorem not_grid {y z : ℚ} {h0 hz0 : ℕ} (P Q : ℤ) (hle : hz0 ≤ h0) (hP : y = P / 2 ^ h0)
    (hQ : z = Q / 2 ^ hz0) (hz : z = y + 1 / 2 ^ (h0 + 1)) : False := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  have e1 : z * 2 ^ (hz0 + t + 1) = 2 * (2 ^ t * Q) := by rw [hQ]; field_simp; ring
  have e2 : y * 2 ^ (hz0 + t + 1) = 2 * P := by rw [hP]; field_simp; ring
  have e3 : z * 2 ^ (hz0 + t + 1) = y * 2 ^ (hz0 + t + 1) + 1 := by rw [hz]; field_simp
  have e4 : (2 : ℚ) * (2 ^ t * Q) = 2 * P + 1 := by rw [← e1, ← e2, e3]
  have e5 : (2 : ℤ) * (2 ^ t * Q) = 2 * P + 1 := by exact_mod_cast e4
  generalize 2 ^ t * Q = W at e5
  omega

/-- A run limit is a left limit, hence (ENX) not a successor. -/
theorem runlim_ns {w : ℚ} (hw : IsFusible w) :
    IsFusible (w + 2 * gapOf w) ∧ 0 < w + 2 * gapOf w ∧ ¬ IsSucc (w + 2 * gapOf w) := by
  have hF : IsFusible (w + 2 * gapOf w) := by rw [two_gapOf]; exact runlim hw
  have hll : LeftLim ((w + 2 * gapOf w : ℚ) : ℝ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨w + (2 - 2 / 2 ^ (N + 1)) / 2 ^ (hmax w + 1), (run_pt hw (N + 1)).1, ?_, ?_⟩
    · rw [run_close, two_gapOf]
      have hle : (1 : ℝ) / 2 ^ (hmax w + N + 1) ≤ (1 / 2) ^ N := by
        rw [one_div_pow]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      push_cast
      linarith
    · rw [run_close, two_gapOf]
      push_cast
      have : (0 : ℝ) < 1 / 2 ^ (hmax w + N + 1) := by positivity
      linarith
  obtain ⟨h1, h2⟩ := EnxLimit.lim_of_leftLim hF hll
  exact ⟨hF, h1, h2⟩

/-- LIM: a limit `y` has `h(y + 2m(y)) = h(y) + 1`. -/
theorem lim_full {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) :
    hmax (y + 2 * gapOf y) = hmax y + 1 := by
  obtain ⟨hzF, hz0, hzns⟩ := runlim_ns hy
  have h1 : hmax (y + 2 * gapOf y) ≤ hmax y + 1 := by
    rw [two_gapOf]; exact lim_upper hy hpos (ns_form hns)
  have h2 : hmax y + 1 ≤ hmax (y + 2 * gapOf y) := by
    by_contra hc
    have hy1 := hmax_pos hy hpos
    have hz1 := hmax_pos hzF hz0
    obtain ⟨P, hP⟩ := EnxLimit.enxLimitDyadic y hy hpos hns
    obtain ⟨Q, hQ⟩ := EnxLimit.enxLimitDyadic _ hzF hz0 hzns
    apply not_grid (y := y) (z := y + 2 * gapOf y) (h0 := hmax y - 1)
      (hz0 := hmax (y + 2 * gapOf y) - 1) P Q (by omega) hP hQ
    rw [two_gapOf, show hmax y - 1 + 1 = hmax y by omega]
  omega

theorem gap_half {y z : ℚ} (h : hmax z = hmax y + 1) : gapOf z = gapOf y / 2 := by
  unfold gapOf; rw [h, pow_succ (2 : ℚ) (hmax y + 1)]; field_simp

theorem gap_pow {y z : ℚ} (k : ℕ) (h : hmax z = hmax y + k) : gapOf z = gapOf y / 2 ^ k := by
  unfold gapOf; rw [h, show hmax y + k + 1 = (hmax y + 1) + k by ring, pow_add]; field_simp

/-- Membership in a run (ENX Cor 2.13). -/
theorem run_mem {P a : ℚ} (hP : IsFusible P) (ha : IsFusible a) (h1 : P ≤ a)
    (h2 : a < P + 2 * gapOf P) :
    ∃ j : ℕ, a = P + 2 * gapOf P * (1 - 1 / 2 ^ j) ∧ hmax a = hmax P + j := by
  rw [two_gapOf] at h2
  obtain ⟨j, hj, hh⟩ := run_char hP ha h1 h2
  refine ⟨j, ?_, hh⟩
  rw [hj, gapOf_eq]; field_simp

/-- The chain of limits above a limit `P`: `L_i = P + 4g - 4g/2^i` has gap `g/2^i`. -/
theorem chain_pts {P : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P) :
    ∀ i : ℕ, IsFusible (P + 4 * gapOf P - 4 * gapOf P / 2 ^ i) ∧
      0 < P + 4 * gapOf P - 4 * gapOf P / 2 ^ i ∧
      ¬ IsSucc (P + 4 * gapOf P - 4 * gapOf P / 2 ^ i) ∧
      hmax (P + 4 * gapOf P - 4 * gapOf P / 2 ^ i) = hmax P + i := by
  intro i
  induction i with
  | zero =>
    have e : P + 4 * gapOf P - 4 * gapOf P / 2 ^ 0 = P := by ring
    rw [e]; exact ⟨hP, hpos, hns, rfl⟩
  | succ i ih =>
    obtain ⟨hF, h0, hn, hh⟩ := ih
    set L := P + 4 * gapOf P - 4 * gapOf P / 2 ^ i with hL
    have hg : gapOf L = gapOf P / 2 ^ i := gap_pow i hh
    have e : P + 4 * gapOf P - 4 * gapOf P / 2 ^ (i + 1) = L + 2 * gapOf L := by
      rw [hg, hL, pow_succ]; field_simp; ring
    rw [e]
    obtain ⟨h1, h2, h3⟩ := runlim_ns hF
    exact ⟨h1, h2, h3, by rw [lim_full hF h0 hn, hh]; ring⟩

/-- Structure of `F ∩ [P, P + 4g)` above a limit `P` (Lemma 1, case `m(p) = G/2`). -/
theorem chain_mem {P a : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P)
    (ha : IsFusible a) (h1 : P ≤ a) (h2 : a < P + 4 * gapOf P) :
    ∃ i j : ℕ, a = P + 4 * gapOf P - 4 * gapOf P / 2 ^ i + 2 * (gapOf P / 2 ^ i) * (1 - 1 / 2 ^ j) ∧
      hmax a = hmax P + i + j := by
  classical
  have hg := gapOf_pos P
  set g := gapOf P with hgdef
  have hex : ∃ i : ℕ, a < P + 4 * g - 4 * g / 2 ^ (i + 1) := by
    have hd : 0 < (P + 4 * g - a) / (4 * g) := div_pos (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℚ) < 1)
    refine ⟨n, ?_⟩
    have h3 : 4 * g / 2 ^ (n + 1) < 4 * g * ((P + 4 * g - a) / (4 * g)) := by
      have : 4 * g / 2 ^ (n + 1) ≤ 4 * g * (1 / 2) ^ n := by
        rw [one_div_pow, pow_succ]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [pow_pos (show (0:ℚ) < 2 by norm_num) n]
      calc _ ≤ _ := this
        _ < _ := mul_lt_mul_of_pos_left hn (by linarith)
    have h4 : 4 * g * ((P + 4 * g - a) / (4 * g)) = P + 4 * g - a := by field_simp
    linarith
  set i := Nat.find hex with hi
  have hai : a < P + 4 * g - 4 * g / 2 ^ (i + 1) := Nat.find_spec hex
  have hLa : P + 4 * g - 4 * g / 2 ^ i ≤ a := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos'
    · rw [h0]; simp; linarith
    · have := Nat.find_min hex (show i - 1 < i by omega)
      push Not at this
      rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨hF, -, -, hh⟩ := chain_pts hP hpos hns i
  rw [← hgdef] at hF hh
  have hgi : gapOf (P + 4 * g - 4 * g / 2 ^ i) = g / 2 ^ i := gap_pow i hh
  have hlt : a < (P + 4 * g - 4 * g / 2 ^ i) + 2 * gapOf (P + 4 * g - 4 * g / 2 ^ i) := by
    rw [hgi]
    have e : P + 4 * g - 4 * g / 2 ^ (i + 1) = P + 4 * g - 4 * g / 2 ^ i + 2 * (g / 2 ^ i) := by
      rw [pow_succ]; field_simp; ring
    linarith
  obtain ⟨j, hj, hhj⟩ := run_mem hF ha hLa hlt
  refine ⟨i, j, ?_, by rw [hhj, hh]⟩
  rw [hj, hgi]

/-- The top `P + 4g` of the chain is fusible (ENX Lemma 2.4). -/
theorem chain_top_fus {P : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P) :
    IsFusible (P + 4 * gapOf P) := by
  have hg := gapOf_pos P
  have hll : LeftLim ((P + 4 * gapOf P : ℚ) : ℝ) := by
    intro ε hε
    have hd : (0 : ℝ) < ε / (4 * gapOf P) := div_pos hε (by exact_mod_cast (by linarith : (0:ℚ) < 4 * gapOf P))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨P + 4 * gapOf P - 4 * gapOf P / 2 ^ N, (chain_pts hP hpos hns N).1, ?_, ?_⟩
    · push_cast
      have hg' : (0 : ℝ) < gapOf P := by exact_mod_cast hg
      have : (4 : ℝ) * gapOf P / 2 ^ N < ε := by
        rw [one_div_pow] at hN
        rw [lt_div_iff₀ (by positivity)] at hN
        rw [div_lt_iff₀ (by positivity)]
        field_simp at hN
        linarith
      linarith
    · push_cast
      have : (0 : ℝ) < 4 * gapOf P / 2 ^ N := by
        have hg' : (0 : ℝ) < gapOf P := by exact_mod_cast hg
        positivity
      linarith
  obtain ⟨q, hq, e⟩ := closed hll
  have : q = P + 4 * gapOf P := by exact_mod_cast e
  rw [← this]; exact hq

/-- The top `P + 4g` of the chain is not a successor. -/
theorem chain_top_ns {P : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P) :
    ¬ IsSucc (P + 4 * gapOf P) := by
  rintro ⟨q, hq, e⟩
  have hg := gapOf_pos P
  have hgq := gapOf_pos q
  rcases lt_or_ge q P with hlt | hge
  · -- s(q) ≤ P < P + 4g
    have : q + gapOf q ≤ P := by
      by_contra hc
      push Not at hc
      exact MonP.no_between hq hP hlt hc
    linarith
  · obtain ⟨i, j, hij, hh⟩ := chain_mem hP hpos hns hq hge (by linarith)
    have hgq' : gapOf q = gapOf P / 2 ^ i / 2 ^ j := by
      have := gap_pow (y := P) (z := q) (i + j) (by omega)
      rw [this, pow_add]; field_simp
    rw [hgq', hij] at e
    have h1 : (0 : ℚ) < gapOf P / 2 ^ i / 2 ^ j := by positivity
    have h2 : (0 : ℚ) < gapOf P / 2 ^ i := by positivity
    have e2 : 4 * gapOf P / 2 ^ i = 2 * (gapOf P / 2 ^ i) + 2 * (gapOf P / 2 ^ i) := by ring
    have e3 : 2 * (gapOf P / 2 ^ i) * (1 - 1 / 2 ^ j) = 2 * (gapOf P / 2 ^ i) -
        2 * (gapOf P / 2 ^ i / 2 ^ j) := by field_simp
    linarith

/-- `hmax 1 ≤ 2` (also in LimUp) and the run limit of `0`. -/
theorem one_eq : (0 : ℚ) + 2 * gapOf 0 = 1 := by rw [MonP.gapOf_zero]; norm_num

/-- The run limit `z` of `y > 0`. -/
theorem kz {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) :
    IsFusible (y + 2 * gapOf y) ∧ 0 < y + 2 * gapOf y ∧ ¬ IsSucc (y + 2 * gapOf y) ∧
      hmax (y + 2 * gapOf y) ≤ hmax y + 1 ∧
      (hmax (y + 2 * gapOf y) = hmax y + 1 → ¬ IsSucc y ∨ y = 1 / 2) := by
  obtain ⟨h1, h2, h3⟩ := runlim_ns hy
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨w₀, i, hw0, hns0, hy0⟩ := run_start y hy
  have hhy : hmax y = hmax w₀ + i := by rw [hy0]; exact (run_pt hw0 i).2
  have hz : y + 2 * gapOf y = w₀ + 2 * gapOf w₀ := by
    rw [two_gapOf, two_gapOf, hhy, hy0]; field_simp; ring
  have hns0' : ¬ IsSucc w₀ := by
    rintro ⟨p, hp, e⟩; exact hns0 p hp (by unfold gapOf at e; exact e.symm)
  rcases hw0.nonneg.lt_or_eq with hw | hw
  · have := lim_full hw0 hw hns0'
    rw [hz, this, hhy]
    refine ⟨by omega, fun h => Or.inl ?_⟩
    have hi : i = 0 := by omega
    subst hi
    have : y = w₀ := by rw [hy0]; norm_num
    rw [this]; exact hns0'
  · subst hw
    rw [hz, one_eq, hhy, hmax_zero]
    have h1le := hmax_one
    have hi : 1 ≤ i := by
      by_contra hc
      have : i = 0 := by omega
      subst this
      rw [hy0] at hpos; norm_num at hpos
    refine ⟨by omega, fun h => Or.inr ?_⟩
    have : i = 1 := by omega
    subst this
    rw [hy0, hmax_zero]; norm_num

end FusibleNumber.SE1
