module
public import Fusible.FusBase
public import Fusible.EnxRun
public import Fusible.Framework
public import Fusible.GapA2
public import Fusible.EnxLimit

@[expose] public section

/-!
# Split classes and the splits with `a` on `x`'s run

Setting (`Setting x n r`, window indexing `n ≥ 1`, as `GapA2.High`): `x ∈ F`, `K = h(x)`, `H = 2^-(K+n)`,
`c = s^n(x)`, `r ∈ F ∩ [x + 1 - H, x + 1)`, `u = c ~ r` (`uOf x n r`). A split is `a + b = c + r`
(`(a + b + 1)/2 = u`), `|a - b| < 1`. `setting_of_iniv` and `split_of_eq` connect this to Framework's
`Bound4`/`InIv`/`partner` (Lean index `n_L = n - 1`).

* `split_cases` — `a > x`, and either `a ≥ z = x + 2m(x)` (HIGH) or `a = s^j(x)`, `j ≥ 1`
                   (`j < n`: A; `j = n`: CAN, then `b = r`; `j > n`: RUN).
* `can_height` — CAN: `h(c) ≤ h(r)` (no limit hypothesis needed).
* `run_a_side` — L8: RUN, `r` a limit or the endpoint: `h(a) ≤ h(r) - 1` or `h(a) ≤ h(b)`.
* `runJ_a_side` — L4: RUN-J (`b ≥ x + 1 - H`), `r` a limit: `h(a) + 1 ≤ h(r)`.
* `theoremE` — endpoint `r`, limit base `x > 0`: every RUN split has `h(a), h(b) ≤ h(r) - 1`.
* `succBase_runLow` — L3: successor base, under IH: every RUN-low split has `h(a), h(b) ≤ h(r)`.
* `classA` — L2: every A split, under IH: `h(a), h(b) ≤ h(r)` (in fact `h(a) < K + n ≤ h(r)`).
* `succ_r_bound` — Lemma 3: `r` a successor other than the endpoint, under IH: (4) for every split.
* `limit_parent` — L1: a split with a limit part forces `r` to be a limit or the endpoint (under IH).
-/

namespace FusibleNumber.Splits

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.EnxLimit

/-- The run point `s^j(x) = x + 2m(x)(1 - 2^-j)` (EnxRun's `run_pt` form). -/
noncomputable def sj (x : ℚ) (j : ℕ) : ℚ := x + (2 - 2 / 2 ^ j) / 2 ^ (hmax x + 1)

/-- Setting: `r ∈ F ∩ J`, `J = [x + 1 - H, x + 1)`, `H = 2^-(h(x)+n)`, `n ≥ 1`. -/
structure Setting (x : ℚ) (n : ℕ) (r : ℚ) : Prop where
  hx : IsFusible x
  hn : 1 ≤ n
  hr : IsFusible r
  hrlo : x + 1 - 1 / 2 ^ (hmax x + n) ≤ r
  hrhi : r < x + 1

/-! ### Arithmetic -/

theorem pw_add (K i : ℕ) : (1 : ℚ) / 2 ^ (K + i) = 1 / 2 ^ K / 2 ^ i := by
  rw [pow_add]; field_simp

theorem sj_eq (x : ℚ) (j : ℕ) : sj x j = x + 1 / 2 ^ hmax x - 1 / 2 ^ hmax x / 2 ^ j := by
  unfold sj; rw [pow_succ]; field_simp; ring

theorem sj_fus {x : ℚ} (hx : IsFusible x) (j : ℕ) :
    IsFusible (sj x j) ∧ hmax (sj x j) = hmax x + j := run_pt hx j

theorem two_gap (x : ℚ) : 2 * gapOf x = 1 / 2 ^ hmax x := by
  unfold gapOf; rw [pow_succ]; field_simp; try ring

theorem inv_pow_le_half {i : ℕ} (hi : 1 ≤ i) : (1 : ℚ) / 2 ^ i ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  calc (2 : ℚ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi

theorem div_pow_le {A : ℚ} (hA : 0 ≤ A) {i j : ℕ} (h : i ≤ j) : A / 2 ^ j ≤ A / 2 ^ i :=
  div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- `c = s^n(x)` in GapA2's form. -/
theorem sj_c (x : ℚ) (n : ℕ) : sj x n = x + 2 * gapOf x - 1 / 2 ^ (hmax x + n) := by
  rw [sj_eq, two_gap, pw_add]

/-- A fusion bounds the parent's height from below. -/
theorem fuse_lb {p t v : ℚ} (hp : IsFusible p) (ht : IsFusible t) (hpt : |p - t| < 1)
    (hv : v = (p + t + 1) / 2) : IsFusible v ∧ hmax p + 1 ≤ hmax v ∧ hmax t + 1 ≤ hmax v := by
  have h := FusH.fuse _ _ _ _ (fusH_hmax hp) (fusH_hmax ht) hpt
  rw [← hv] at h
  have := le_hmax h
  exact ⟨h.isFusible, by omega, by omega⟩

theorem gridF {v : ℚ} (hv : IsFusible v) {m : ℕ} (hm : hmax v ≤ m) : Grid v m :=
  (fusH_hmax hv).dyadic m hm

theorem not_grid_half (q : ℕ) : ¬ Grid (1 / 2 ^ (q + 1)) q := by
  intro h
  have := gStep (u := 0) (v := 1 / 2 ^ (q + 1)) ⟨0, by simp⟩ h (by positivity)
  have e : (1 : ℚ) / 2 ^ (q + 1) = 1 / 2 ^ q / 2 := by rw [pow_succ]; field_simp
  have : (0 : ℚ) < 1 / 2 ^ q := by positivity
  linarith

theorem Setting.rpos {x : ℚ} {n : ℕ} {r : ℚ} (hS : Setting x n r) : 0 < r := by
  have := hS.hx.nonneg
  have := inv_pow_le_half (i := hmax x + n) (by have := hS.hn; omega)
  linarith [hS.hrlo]

/-! ### From Framework's `InIv`/`partner` to the setting -/

/-- `q ∈ I_n(x)` (Framework) with partner `r`: the setting with window index `n + 1`, and `q = u`. -/
theorem setting_of_iniv {x y q : ℚ} {n : ℕ} (hiv : InIv x y q n) (hr : IsFusible (partner x y q n)) :
    Setting x (n + 1) (partner x y q n) ∧ uOf x (n + 1) (partner x y q n) = q := by
  obtain ⟨hx, hy, hxy, hgap, hq1, hq2⟩ := hiv
  have hm := succ_unique hx hy hxy (fun w hw h => hgap w hw h)
  have hm' : y - x = 1 / 2 ^ hmax x / 2 := by rw [hm, pow_succ]; field_simp; ring
  have e1 : (1 : ℚ) / 2 ^ (hmax x + (n + 1)) = 1 / 2 ^ hmax x / 2 / 2 ^ n := by
    rw [pw_add, pow_succ]; field_simp
  set A := (1 : ℚ) / 2 ^ hmax x
  have e2 : (y - x) / 2 ^ (n + 1) = (y - x) / 2 ^ n / 2 := by rw [pow_succ]; field_simp
  have e3 : (2 - 1 / 2 ^ n) * (A / 2) = A - A / 2 / 2 ^ n := by field_simp; try ring
  refine ⟨⟨hx, by omega, hr, ?_, ?_⟩, ?_⟩
  · rw [e1]; unfold partner; rw [hm'] at hq1 ⊢; rw [e3]; linarith
  · unfold partner; rw [e2] at hq2; rw [hm'] at hq2 ⊢
    have : (0 : ℚ) < A / 2 / 2 ^ n := by positivity
    rw [e3]; linarith
  · unfold uOf partner; rw [two_gap, e1, hm', e3]; ring

/-- A split of `q` (Framework's `Bound4` form) is a split of `c + r`. -/
theorem split_of_eq {x y q a b : ℚ} {n : ℕ} (hiv : InIv x y q n) (hr : IsFusible (partner x y q n))
    (h : (a + b + 1) / 2 = q) : a + b = sj x (n + 1) + partner x y q n := by
  have hu := (setting_of_iniv hiv hr).2
  unfold uOf at hu
  rw [sj_c]; linarith

/-! ### the split classes -/

theorem split_a_gt {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) : x < a := by
  have h1 := (abs_lt.mp hab).1
  rw [sj_eq] at hsum
  have h2 : (1 : ℚ) / 2 ^ (hmax x + n) = 1 / 2 ^ hmax x / 2 ^ n := pw_add _ _
  have h3 : (1 : ℚ) / 2 ^ hmax x / 2 ^ n ≤ 1 / 2 ^ hmax x / 2 := by
    have := div_pow_le (A := (1 : ℚ) / 2 ^ hmax x) (by positivity) hS.hn
    rwa [pow_one] at this
  have := hS.hrlo
  rw [h2] at this
  linarith

/-- `a` lies on `x`'s run (A, CAN or RUN) or at/above `z = x + 2m(x)` (HIGH). -/
theorem split_cases {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (ha : IsFusible a) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) : x + 2 * gapOf x ≤ a ∨ ∃ j, 1 ≤ j ∧ a = sj x j := by
  rw [two_gap]
  by_cases hz : x + 1 / 2 ^ hmax x ≤ a
  · exact Or.inl hz
  · right
    have hxa := split_a_gt hS hab hsum
    obtain ⟨j, hj, -⟩ := run_char hS.hx ha hxa.le (by linarith)
    refine ⟨j, ?_, hj⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; norm_num at hj; linarith
    · exact h0

/-- CAN: `h(c) = h(x) + n ≤ h(r)`; strict for an interior `r`. -/
theorem can_height {x r : ℚ} {n : ℕ} (hS : Setting x n r) : hmax (sj x n) ≤ hmax r := by
  rw [(sj_fus hS.hx n).2]
  rcases hS.hrlo.lt_or_eq with hlt | heq
  · by_contra hc
    push Not at hc
    have hg := gridF hS.hr (m := hmax x + n) hc.le
    have hT : Grid (x + 1 - 1 / 2 ^ (hmax x + n)) (hmax x + n) :=
      gSub (gAdd (gridF hS.hx (by omega)) (gOne _)) (gPow _ _ le_rfl)
    have := gStep hT hg hlt
    linarith [hS.hrhi]
  · have h := fusH_window (fusH_hmax hS.hx) (hmax x + n)
    rw [heq] at h
    have := le_hmax h
    omega

/-- `b = r - H + 2^-(K+j)` for a RUN or A split. -/
theorem b_eq {x r a b : ℚ} {n j : ℕ} (ha : a = sj x j) (hsum : a + b = sj x n + r) :
    b = r - 1 / 2 ^ hmax x / 2 ^ n + 1 / 2 ^ hmax x / 2 ^ j := by
  rw [ha, sj_eq, sj_eq] at hsum; linarith

/-! ### L8 and L4: the `a` side of a RUN split -/

/-- L8: RUN split (`a = s^j(x)`, `j > n`), `r` a limit or the endpoint:
`h(a) ≤ h(r) - 1` or `h(a) ≤ h(b)`. -/
theorem run_a_side {x r b : ℚ} {n j : ℕ} (hS : Setting x n r)
    (hrl : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n)) (hj : n < j) (hb : IsFusible b)
    (hsum : sj x j + b = sj x n + r) : hmax (sj x j) ≤ hmax r - 1 ∨ hmax (sj x j) ≤ hmax b := by
  rw [(sj_fus hS.hx j).2]
  by_cases h : hmax x + j ≤ hmax r - 1
  · exact Or.inl h
  right
  by_contra hlt
  push Not at hlt
  have hn := hS.hn
  obtain ⟨q, hq⟩ : ∃ q, hmax x + j = q + 1 := ⟨hmax x + j - 1, by omega⟩
  have gb : Grid b q := gridF hb (by omega)
  have gH : Grid (1 / 2 ^ (hmax x + n)) q := gPow _ _ (by omega)
  have gr : Grid r q := by
    rcases hrl with hns | he
    · obtain ⟨p, hp⟩ := enxLimitDyadic r hS.hr hS.rpos hns
      exact gUp ⟨p, hp⟩ (by omega)
    · rw [he]; exact gSub (gAdd (gridF hS.hx (by omega)) (gOne _)) gH
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add, hq] at e
  have : Grid (1 / 2 ^ (q + 1)) q := by
    have := gAdd (gSub gb gr) gH
    rwa [show b - r + 1 / 2 ^ (hmax x + n) = 1 / 2 ^ (q + 1) by rw [e]; ring] at this
  exact not_grid_half q this

/-- L4: RUN-J split (`b ≥ x + 1 - H`), `r` a limit: `h(a) + 1 ≤ h(r)`. -/
theorem runJ_a_side {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hns : ¬ IsSucc r) (hj : n < j)
    (hsum : sj x j + b = sj x n + r) (hbJ : x + 1 - 1 / 2 ^ (hmax x + n) ≤ b) :
    hmax (sj x j) + 1 ≤ hmax r := by
  rw [(sj_fus hS.hx j).2]
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ : ∃ q, hmax x + j = q + 1 := ⟨hmax x + j - 1, by omega⟩
  obtain ⟨p, hp⟩ := enxLimitDyadic r hS.hr hS.rpos hns
  have gr : Grid r q := gUp ⟨p, hp⟩ (by omega)
  have gT : Grid (x + 1) q := gAdd (gridF hS.hx (by omega)) (gOne _)
  have h1 := gStep gr gT hS.hrhi
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add, hq] at e
  have e2 : (1 : ℚ) / 2 ^ (q + 1) = 1 / 2 ^ q / 2 := by rw [pow_succ]; field_simp
  have : (0 : ℚ) < 1 / 2 ^ q := by positivity
  linarith

/-! ### Theorem E: endpoint `r`, limit base -/

/-- THEOREM E : `r = x + 1 - H` (endpoint), `x > 0` a limit, RUN split (`j > n`):
`X = 2r - 1 - b = x - 2^-(K+j) ∈ F` (ENX 2.15) and `r = X ~ b`, so `h(b) ≤ h(r) - 1`; the `a` side by L8. -/
theorem theoremE {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hrE : r = x + 1 - 1 / 2 ^ (hmax x + n))
    (hxpos : 0 < x) (hxns : ¬ IsSucc x) (hj : n < j) (hb : IsFusible b)
    (hsum : sj x j + b = sj x n + r) : hmax b + 1 ≤ hmax r ∧ hmax (sj x j) + 1 ≤ hmax r := by
  have hX := limit_sub_grid hS.hx hxpos hxns (q := hmax x + j) (gridF hS.hx (by omega))
  have e := b_eq rfl hsum
  have hn := hS.hn
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hA2 : A ≤ 1 := by
    rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hA0 : 0 < A := by positivity
  have hjn : A / 2 ^ j ≤ A / 2 ^ n / 2 := by
    have := div_pow_le hA0.le (show n + 1 ≤ j by omega)
    rwa [pow_succ, ← div_div] at this
  have hnh : A / 2 ^ n ≤ A / 2 := by
    have := div_pow_le hA0.le (show 1 ≤ n by omega); rwa [pow_one] at this
  have hp0 : 0 < A / 2 ^ j := by positivity
  rw [pw_add, ← hA] at hX hrE
  have hfl := fuse_lb hX hb (v := r)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [e, hrE]; ring)
  refine ⟨hfl.2.2, ?_⟩
  rcases run_a_side hS (Or.inr (by rw [pw_add, ← hA]; exact hrE)) hj hb hsum with h | h <;> omega

/-! ### L3: successor base, RUN-low -/

theorem r_lt_u {x r : ℚ} {n : ℕ} (hS : Setting x n r) : r < uOf x n r := by
  unfold uOf
  have := hS.hrhi
  have h2 := two_gap x
  have : (1 : ℚ) / 2 ^ (hmax x + n) ≤ 1 / 2 ^ hmax x :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

/-- L3: `x = s(x⁻)`, RUN-low split (`j > n`, `b < x + 1 - H`), under IH below `u`:
`b ∈ I_(n-1)(x⁻)`, `b = s^(n-1)(x) ~ t`, and the swap gives `r = s^(j-1)(x) ~ t`. -/
theorem succBase_runLow {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hxs : IsSucc x)
    (hIH : IH (uOf x n r)) (hj : n < j) (hb : IsFusible b) (hsum : sj x j + b = sj x n + r)
    (hlow : b < x + 1 - 1 / 2 ^ (hmax x + n)) : hmax (sj x j) ≤ hmax r ∧ hmax b ≤ hmax r := by
  obtain ⟨p, hp, hxp⟩ := hxs
  have hK : hmax x = hmax p + 1 := by rw [hxp]; unfold gapOf; exact hmax_succ hp
  have hxpA : x - p = 1 / 2 ^ hmax x := by
    rw [hK]; have : x - p = gapOf p := by rw [hxp]; ring
    rw [this]; rfl
  have e := b_eq rfl hsum
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hS.hn; omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  rw [pw_add, ← hA] at hlow
  have hA0 : 0 < A := by positivity
  have hAh : A ≤ 1 / 2 := by rw [hA, hK]; exact inv_pow_le_half (by omega)
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  have pm1 : A / 2 ^ (m + 1) = A / 2 ^ m / 2 := by rw [pow_succ]; field_simp
  have pi1 : A / 2 ^ (i + 1) = A / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have hmi : A / 2 ^ i ≤ A / 2 ^ (m + 1) := div_pow_le hA0.le (by omega)
  have hi : A / 2 ^ i ≤ A / 2 := by have := div_pow_le hA0.le (show 1 ≤ i by omega); rwa [pow_one] at this
  have hm0 : A / 2 ^ m ≤ A := by have := div_pow_le hA0.le (show 0 ≤ m by omega); rwa [pow_zero, div_one] at this
  have hp0 : 0 < A / 2 ^ (i + 1) := by positivity
  -- b ∈ I_m(p), so IH at b
  have hiv : InIv p x b m := by
    refine ⟨hp, hS.hx, by linarith, fun w hw hmem => ?_, ?_, ?_⟩
    · have := gap hp w hw
      rw [hxp] at hmem; unfold gapOf at hmem; exact this hmem
    · (try rw [hxpA]); linarith
    · (try rw [hxpA]); linarith
  have hbu : b < uOf x (m + 1) r := by linarith [r_lt_u hS]
  obtain ⟨ht, hbt⟩ := hIH b hb hbu p x m hiv
  set t := partner p x b m with htdef
  have htv : t = 2 * b - 1 - p - (2 - 1 / 2 ^ m) * A := by rw [htdef, partner, hxpA]
  have hsi := sj_fus hS.hx i
  have hsie : sj x i = x + A - A / 2 ^ i := by rw [sj_eq]
  have hp' : p = x - A := by linarith
  have e2 : (2 - 1 / 2 ^ m) * A = 2 * A - A / 2 ^ m := by field_simp
  have hfl := fuse_lb hsi.1 ht (v := r)
    (by rw [abs_lt, hsie, htv, e2, hp', e]; constructor <;> linarith)
    (by rw [hsie, htv, e2, hp', e]; linarith)
  have := (sj_fus hS.hx (i + 1)).2
  rw [hsi.2] at hfl
  constructor <;> omega

/-! ### L2: class A -/

theorem b_lt_u {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hj : 1 ≤ j)
    (hb : b = sj x n + r - sj x j) : b < uOf x n r := by
  unfold uOf
  rw [hb, sj_eq, sj_eq, two_gap, pw_add]
  have := hS.hrhi
  set A := (1 : ℚ) / 2 ^ hmax x
  have : A / 2 ^ j ≤ A / 2 := by
    have := div_pow_le (A := A) (by positivity) hj; rwa [pow_one] at this
  have : 0 < A / 2 ^ n := by positivity
  linarith

theorem succ_iv {x A : ℚ} (hx : IsFusible x) (hA : A = 1 / 2 ^ hmax x) {b : ℚ} {m : ℕ}
    (h1 : x + A / 2 + 1 - A / 2 / 2 ^ m ≤ b) (h2 : b < x + A / 2 + 1 - A / 2 / 2 ^ (m + 1)) :
    InIv x (x + A / 2) b m := by
  subst hA
  have hs := succ_eq hx
  have e : (1 : ℚ) / 2 ^ (hmax x + 1) = 1 / 2 ^ hmax x / 2 := by rw [pow_succ]; field_simp
  rw [e] at hs
  refine ⟨hx, hs.1, by have : (0:ℚ) < 1 / 2 ^ hmax x / 2 := by positivity
                       linarith, fun w hw hmem => hs.2 w hw hmem, ?_, ?_⟩ <;>
    simp only [add_sub_cancel_left] <;> linarith

/-- L2, `j = 1`: `b ∈ I_(n-2)(x)`, `b = s^(n-1)(x) ~ t`; swap: `r = x ~ t`. -/
theorem classA1 {x r b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hn : 2 ≤ n)
    (hb : IsFusible b) (hbe : b = sj x n + r - sj x 1) : hmax b ≤ hmax r := by
  have hbu := b_lt_u hS le_rfl hbe
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  rw [sj_eq, sj_eq, ← hA] at hbe
  have hA0 : 0 < A := by positivity
  have q2 : A / 2 ^ (m + 2) = A / 2 / 2 ^ m / 2 := by rw [pow_add]; field_simp
  have q1 : A / 2 / 2 ^ (m + 1) = A / 2 / 2 ^ m / 2 := by rw [pow_succ]; field_simp
  have hpos : 0 < A / 2 / 2 ^ m := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hm1 : A / 2 / 2 ^ m ≤ A / 2 := by
    have := div_pow_le (A := A / 2) (by positivity) (show 0 ≤ m by omega); rwa [pow_zero, div_one] at this
  rw [pow_one] at hbe
  have hiv : InIv x (x + A / 2) b m := succ_iv hS.hx hA (by rw [hbe, q2]; linarith)
    (by rw [hbe, q1, q2]; linarith)
  obtain ⟨ht, hbt⟩ := hIH b hb hbu x _ m hiv
  have htv : partner x (x + A / 2) b m = 2 * b - 1 - x - (2 - 1 / 2 ^ m) * (A / 2) := by
    rw [partner]; ring
  have e2 : (2 - 1 / 2 ^ m) * (A / 2) = A - A / 2 / 2 ^ m := by field_simp; try ring
  rw [e2] at htv
  have hfl := fuse_lb hS.hx ht (v := r)
    (by rw [abs_lt, htv, hbe, q2]; constructor <;> linarith) (by rw [htv, hbe, q2]; linarith)
  omega

/-- L2, `j = 2`: `b ∈ I_0(x)`, `b = s^1(x) ~ t'`; swap: `b'' = z ~ t'` is the `j = 1` partner. -/
theorem classA2 {x r b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hn : 3 ≤ n)
    (hb : IsFusible b) (hbe : b = sj x n + r - sj x 2) : hmax b ≤ hmax r := by
  have hbu := b_lt_u hS (by norm_num) hbe
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  have hbe' := hbe
  rw [sj_eq, sj_eq, ← hA] at hbe'
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hn3 : A / 2 ^ n ≤ A / 2 ^ 3 := div_pow_le hA0.le hn
  have p3 : A / 2 ^ 3 = A / 8 := by norm_num
  have p2 : A / 2 ^ 2 = A / 4 := by norm_num
  have hHp : 0 < A / 2 ^ n := by positivity
  have hiv : InIv x (x + A / 2) b 0 := succ_iv hS.hx hA
    (by rw [pow_zero, div_one, hbe']; linarith) (by rw [zero_add, pow_one, hbe']; linarith)
  obtain ⟨ht, hbt⟩ := hIH b hb hbu x _ 0 hiv
  have htv : partner x (x + A / 2) b 0 = 2 * b - 1 - x - A / 2 := by rw [partner]; norm_num; try ring
  have hz := runlim hS.hx
  rw [← hA] at hz
  have hfl := fuse_lb hz ht (v := b + A / 4)
    (by rw [abs_lt, htv, hbe']; norm_num; constructor <;> linarith) (by rw [htv]; ring)
  have h1 := classA1 hS hIH (by omega) hfl.1
    (by rw [hbe, sj_eq, sj_eq, sj_eq, ← hA]; norm_num; ring)
  omega

/-- L2, `3 ≤ j < n`: `b = s^1(x) ~ t`; swap: `b' = s^(j-1)(x) ~ t` is the `j = 2` partner. -/
theorem classA3 {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hj3 : 3 ≤ j)
    (hjn : j < n) (hb : IsFusible b) (hbe : b = sj x n + r - sj x j) : hmax b ≤ hmax r := by
  have hbu := b_lt_u hS (by omega) hbe
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  have hbe' := hbe
  rw [sj_eq, sj_eq, ← hA] at hbe'
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have pi1 : A / 2 ^ (i + 1) = A / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have hni : A / 2 ^ n ≤ A / 2 ^ i / 4 := by
    have := div_pow_le hA0.le (show i + 2 ≤ n by omega)
    rwa [pow_add, ← div_div, show (2:ℚ) ^ 2 = 4 by norm_num] at this
  have hi2 : A / 2 ^ i ≤ A / 4 := by
    have := div_pow_le hA0.le (show 2 ≤ i by omega); rwa [show (2:ℚ) ^ 2 = 4 by norm_num] at this
  have hHp : 0 < A / 2 ^ n := by positivity
  have hiv : InIv x (x + A / 2) b 0 := succ_iv hS.hx hA
    (by rw [pow_zero, div_one, hbe']; linarith) (by rw [zero_add, pow_one, hbe']; linarith)
  obtain ⟨ht, hbt⟩ := hIH b hb hbu x _ 0 hiv
  have htv : partner x (x + A / 2) b 0 = 2 * b - 1 - x - A / 2 := by rw [partner]; norm_num; try ring
  have hsi := sj_fus hS.hx i
  have hsie : sj x i = x + A - A / 2 ^ i := by rw [sj_eq]
  have hfl := fuse_lb hsi.1 ht (v := b + A / 4 - A / 2 ^ i / 2)
    (by rw [abs_lt, htv, hsie, hbe', pi1]; constructor <;> linarith) (by rw [htv, hsie]; ring)
  have h1 := classA2 hS hIH (by omega) hfl.1
    (by rw [hbe, sj_eq, sj_eq, sj_eq, ← hA, pi1]; norm_num; ring)
  omega

/-- L2, class A (`a = s^j(x)`, `1 ≤ j < n`), under IH below `u`: `h(a), h(b) ≤ h(r)`. -/
theorem classA {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hj1 : 1 ≤ j)
    (hjn : j < n) (hb : IsFusible b) (hsum : sj x j + b = sj x n + r) :
    hmax (sj x j) ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hc := can_height hS
  rw [(sj_fus hS.hx n).2] at hc
  refine ⟨by rw [(sj_fus hS.hx j).2]; omega, ?_⟩
  have hbe : b = sj x n + r - sj x j := by linarith
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h
  · subst h; exact classA1 hS hIH (by omega) hb hbe
  · subst h; exact classA2 hS hIH (by omega) hb hbe
  · exact classA3 hS hIH h hjn hb hbe

/-! ### Lemma 3 and L1: a successor `r` -/

/-- A successor `r = s(r_0)` other than the endpoint: `r_0 ∈ J`, IH at `v = c ~ r_0` gives
`h(v) = h(r_0) + 1`, so `u = s(v)` and `h(u) = h(r) + 1` (Lemma 3). -/
theorem succ_r {x r : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hrs : IsSucc r)
    (hne : r ≠ x + 1 - 1 / 2 ^ (hmax x + n)) :
    ∃ v, IsFusible v ∧ uOf x n r = v + gapOf v ∧ hmax (uOf x n r) = hmax r + 1 := by
  obtain ⟨r0, hr0, hrr⟩ := hrs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hS.hn; omega⟩
  have hrh : hmax r = hmax r0 + 1 := by rw [hrr]; unfold gapOf; exact hmax_succ hr0
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hH : (1 : ℚ) / 2 ^ (hmax x + (m + 1)) = A / 2 / 2 ^ m := by
    rw [pw_add, ← hA, pow_succ]; field_simp
  have hHA : A / 2 / 2 ^ m ≤ A / 2 := by
    have := div_pow_le (A := A / 2) (by positivity) (show 0 ≤ m by omega)
    rwa [pow_zero, div_one] at this
  have hHp : 0 < A / 2 / 2 ^ m := by positivity
  have hrlo := hS.hrlo
  rw [hH] at hrlo hne
  have hrhi := hS.hrhi
  have hg0 : 0 < gapOf r0 := by unfold gapOf; positivity
  -- r_0 ∈ J
  have hE : IsFusible (x + 1 - A / 2 / 2 ^ m) := by
    have := window hS.hx (hmax x + (m + 1)); rwa [hH] at this
  have hr0J : x + 1 - A / 2 / 2 ^ m ≤ r0 := by
    by_contra hc
    push Not at hc
    have hlt : x + 1 - A / 2 / 2 ^ m < r := lt_of_le_of_ne hrlo (Ne.symm hne)
    exact (succ_eq hr0).2 _ hE ⟨hc, by unfold gapOf at hrr; linarith⟩
  have hc := sj_fus hS.hx (m + 1)
  have q1 : A / 2 ^ (m + 1) = A / 2 / 2 ^ m := by rw [pow_succ]; field_simp
  have q2 : A / 2 / 2 ^ (m + 1) = A / 2 / 2 ^ m / 2 := by rw [pow_succ]; field_simp
  have hce : sj x (m + 1) = x + A - A / 2 / 2 ^ m := by rw [sj_eq, ← hA, q1]
  have hcr0 : |sj x (m + 1) - r0| < 1 := by rw [abs_lt, hce]; constructor <;> linarith
  have hv := IsFusible.fuse _ _ hc.1 hr0 hcr0
  set v := (sj x (m + 1) + r0 + 1) / 2 with hvdef
  have hvu : v < uOf x (m + 1) r := by unfold uOf; rw [hvdef, ← sj_c]; linarith
  have hiv : InIv x (x + A / 2) v m := succ_iv hS.hx hA
    (by rw [hvdef, hce]; linarith) (by rw [hvdef, hce, q2]; linarith)
  obtain ⟨-, hvh⟩ := hIH v hv hvu x _ m hiv
  have hpv : partner x (x + A / 2) v m = r0 := by
    rw [partner, hvdef, hce]; field_simp; ring
  rw [hpv] at hvh
  have hue : uOf x (m + 1) r = v + gapOf v := by
    unfold uOf; rw [← sj_c, hvdef, hrr]; unfold gapOf; rw [hvh, pow_succ (2 : ℚ) (hmax r0 + 1)]
    field_simp; ring
  refine ⟨v, hv, hue, ?_⟩
  rw [hue]; unfold gapOf; rw [hmax_succ hv, hvh, hrh]

/-- Lemma 3: at a successor `r` other than the endpoint, (4) holds for every split. -/
theorem succ_r_bound {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r))
    (hrs : IsSucc r) (hne : r ≠ x + 1 - 1 / 2 ^ (hmax x + n)) (ha : IsFusible a) (hb : IsFusible b)
    (hab : |a - b| < 1) (hsum : a + b = sj x n + r) : hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  obtain ⟨v, -, -, hu⟩ := succ_r hS hIH hrs hne
  have hfl := fuse_lb ha hb hab (v := uOf x n r) (by unfold uOf; rw [← sj_c, ← hsum])
  omega

/-- L1: a split with a limit part `a` forces `r` to be a limit or the endpoint. -/
theorem limit_parent {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r))
    (ha : IsFusible a) (hapos : 0 < a) (hans : ¬ IsSucc a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hue, -⟩ := succ_r hS hIH hcon.1 hcon.2
  have hu : uOf x n r = (a + b + 1) / 2 := by unfold uOf; rw [← sj_c, ← hsum]
  have hg0 : 0 < gapOf v := by unfold gapOf; positivity
  have hab' := abs_lt.mp hab
  set δ := min (gapOf v) (1 - |a - b|) with hδ
  have hδ0 : 0 < δ := lt_min hg0 (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ0 (show (1 : ℚ) / 2 < 1 by norm_num)
  have hi : (1 : ℚ) / 2 ^ (hmax a + N) < δ := by
    have : (1 : ℚ) / 2 ^ (hmax a + N) ≤ 1 / 2 ^ N :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [one_div_pow] at hN; linarith
  have h1 := min_le_left (gapOf v) (1 - |a - b|)
  have h2 := min_le_right (gapOf v) (1 - |a - b|)
  have he0 : (0 : ℚ) < 1 / 2 ^ (hmax a + N) := by positivity
  have ha' := limit_sub_grid ha hapos hans (q := hmax a + N) (gridF ha (by omega))
  have habs : |a - 1 / 2 ^ (hmax a + N) - b| < 1 := by
    rw [abs_lt]; constructor <;> cases abs_cases (a - b) <;> linarith
  have hw := IsFusible.fuse _ _ ha' hb habs
  have hgv : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
  apply (succ_eq hv).2 _ hw
  constructor <;> linarith

end FusibleNumber.Splits
