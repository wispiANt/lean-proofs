module
public import Fusible.FusBase
public import Fusible.EnxRun
public import Fusible.EnxClosed
public import Fusible.Framework
public import Fusible.GapA2Words
public import Fusible.GapA2
public import Fusible.CellLemma
public import Fusible.GC
public import Fusible.FASuperset
public import Fusible.MonP
public import Fusible.Splits
public import Fusible.SE1Struct
public import Fusible.R2w

@[expose] public section

/-!
# The word test `P` for RUN splits, and the `b` sides of RUN-J and RUN-low

Setting as `Splits` (`Setting x n r`, `K = h(x)`, `e = m(x)`, `H = 2^-(K+n)`, `T = x + 1`), a RUN split
`a = s^j(x)` (`j > n`), `b = r - H + 2^-(K+j)`. In `e` units, with `ρ = E_x(r)`:
`E_x(b) = ρ + 2^(1-n) - 2^(1-j)` (`edef_run`).

Word lemmas (counts `cnt`, test `Pw`: one owner, GapA2Words; `cnt_split`, `cnt_succ`, `cnt_le_add`: GC):
* `cnt_add_bit_le` — adding one bit raises every count by at most one.
* `cnt_top_add` — a top bit `2^α` above `L ∈ (0, 2^α]` adds one entry at every threshold `≤ α`.
* `Pw_runJ` — `0 < ρ ≤ 2^β`, `β < α` ⇒ `P(ρ + 2^α - 2^β, ρ)`.
* `Pw_runLow` — the test after the descents of the RUN-low reduction (below).

Split classes:
* `runJ_b_side` — `Pw_runJ` and MON-P at `Y = x`: RUN-J (`b ≥ T - H`), every base: `h(b) ≤ h(r)`.
* `runJ_closed` — RUN-J, every base: `h(a), h(b) ≤ h(r)` (a side: L4, or Lemma 3 at a successor `r`).
* `runLow_b_side` — at a base with condition C (`CondC x n`: `Y = x - 2H ∈ F`,
  `m(Y) = H`): one window map takes `b` into `W(Y)`; `r` lies in the cell of `s^i(Y)` (`i ≥ 1`), one map
  and `i` successor descents (`succ_chain`) take it into `W(Y)`; `Pw_runLow` gives `P` there, MON-P at
  `Y` gives `h(b) + 1 ≤ h(r)`. No split on `D < 1/2` is needed.
* `runLow_closed` — RUN-low under C: `h(a), h(b) ≤ h(r)` (a side: L8, or Lemma 3).
* `nonHigh_closed` — every split with `a < z = x + 2m(x)` (A, CAN, RUN-J, RUN-low) at a successor base
  or a base with C: `h(a), h(b) ≤ h(r)`.

Condition C requires `Y = x - 2H ∈ F` and `m(Y) = H`.
-/

namespace FusibleNumber.RunWords

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.Splits

/-! ### Part 1: word arithmetic -/

/-- Adding one bit `2^β` raises the count at every threshold by at most one. -/
theorem cnt_add_bit_le {L : ℚ} (hL : 0 < L) (β t : ℤ) : cnt (L + 2 ^ β) t ≤ cnt L t + 1 := by
  unfold cnt
  have ht : (0:ℚ) < 2 ^ t := zpow_pos (by norm_num) t
  have hy : 0 < L / 2 ^ t := div_pos hL ht
  have c0 : 0 < ⌈L / 2 ^ t⌉ := Int.ceil_pos.mpr hy
  have e : (L + 2 ^ β) / 2 ^ t = L / 2 ^ t + 2 ^ (β - t) := by
    rw [add_div, zpow_sub₀ (by norm_num)]
  rw [e]
  rcases le_or_gt t β with h | h
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, β - t = d := ⟨(β - t).toNat, by omega⟩
    have e2 : (2:ℚ) ^ (β - t) = ((2 ^ d : ℕ) : ℚ) := by rw [hd, zpow_natCast]; push_cast; rfl
    rw [e2, Int.ceil_add_natCast]
    generalize ⌈L / 2 ^ t⌉ = c at c0 ⊢
    have hp := pc_add (c - 1).toNat (2 ^ d)
    rw [pc_pow] at hp
    generalize 2 ^ d = D at hp ⊢
    have : (c + (D : ℤ) - 1).toNat = (c - 1).toNat + D := by omega
    rw [this]; exact hp
  · have hd0 : (0:ℚ) < 2 ^ (β - t) := zpow_pos (by norm_num) _
    have hd1 : (2:ℚ) ^ (β - t) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h1 : ⌈L / 2 ^ t + 2 ^ (β - t)⌉ ≤ ⌈L / 2 ^ t⌉ + 1 := by
      have := Int.ceil_add_le (L / 2 ^ t) (2 ^ (β - t))
      rwa [ceil_unit hd0 hd1] at this
    have h2 : ⌈L / 2 ^ t⌉ ≤ ⌈L / 2 ^ t + 2 ^ (β - t)⌉ := Int.ceil_le_ceil (by linarith)
    generalize ⌈L / 2 ^ t + 2 ^ (β - t)⌉ = c' at h1 h2 ⊢
    generalize ⌈L / 2 ^ t⌉ = c at c0 h1 h2 ⊢
    rcases (show c' = c ∨ c' = c + 1 by omega) with h3 | h3
    · rw [h3]; omega
    · rw [h3]
      have hp := pc_add (c - 1).toNat 1
      rw [pc_one] at hp
      have : (c + 1 - 1).toNat = (c - 1).toNat + 1 := by omega
      rw [this]; exact hp

/-- A top bit `2^α` above `L ∈ (0, 2^α]`: one more entry at every threshold `t ≤ α`. -/
theorem cnt_top_add {L : ℚ} (hL0 : 0 < L) {α t : ℤ} (hL : L ≤ 2 ^ α) (ht : t ≤ α) :
    cnt (2 ^ α + L) t = cnt L t + 1 := by
  have hM : (2:ℚ) ^ ((α - t).toNat) * 2 ^ t = 2 ^ α := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    congr 1; omega
  have := cnt_split 1 (α - t).toNat t L hL0 (by rw [hM]; exact hL)
  rw [hM, Nat.cast_one, one_mul, pc_one] at this
  omega

/-- RUN-J word test : `0 < ρ ≤ 2^β`, `β < α` ⇒ `P(ρ + 2^α - 2^β, ρ)`. -/
theorem Pw_runJ {R : ℚ} {α β : ℤ} (hab : β < α) (hR0 : 0 < R) (hR : R ≤ 2 ^ β) :
    Pw (R + (2 ^ α - 2 ^ β)) R := by
  intro i hi
  have hiβ : i < β := by
    by_contra hc
    push Not at hc
    have : R ≤ 2 ^ i := hR.trans (zpow_le_zpow_right₀ (by norm_num) hc)
    rw [cnt_small hR0 this] at hi; omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, α - β = d := ⟨(α - β).toNat, by omega⟩
  have hM : (2:ℚ) ^ ((β - (i - 1)).toNat) * 2 ^ (i - 1) = 2 ^ β := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]; congr 1; omega
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hα : (2:ℚ) ^ α = 2 ^ d * 2 ^ β := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]; congr 1; omega
  have hH : R + (2 ^ α - 2 ^ β) =
      ((2 ^ d - 1 : ℕ) : ℚ) * (2 ^ ((β - (i - 1)).toNat) * 2 ^ (i - 1)) + R := by
    rw [hM, Nat.cast_sub h1, hα]; push_cast; ring
  rw [hH, cnt_split _ _ _ R hR0 (by rw [hM]; exact hR), pc_pow_sub_one]
  have := cnt_succ R (i - 1)
  rw [show i - 1 + 1 = i by ring] at this
  omega

/-- The RUN-low word test at the common frame: `b`'s word is `X = ρ + 2^α - 2^β` shifted by `s` minus two
entries, `r`'s word is `ρ` shifted by `s - i` minus `2 + i` entries, `2^β < ρ ≤ 2^(α + 1 - i)`, `i ≥ 1`. -/
theorem Pw_runLow {ρ X Eb Er : ℚ} {α β s : ℤ} {i : ℕ} (hi : 1 ≤ i)
    (hρβ : 2 ^ β < ρ) (hρ : ρ ≤ 2 ^ (α + 1 - i)) (hX : X = ρ + 2 ^ α - 2 ^ β)
    (hb : ∀ k, cnt Eb k = cnt X (k + s) - 2) (hr : ∀ k, cnt Er k = cnt ρ (k + s - i) - (2 + i)) :
    Pw Eb Er := by
  intro k hk
  rw [hr] at hk ⊢
  rw [hb]
  have hρ0 : 0 < ρ := lt_trans (zpow_pos (by norm_num) _) hρβ
  have hL0 : 0 < ρ - 2 ^ β := by linarith
  have htα : k - 1 + s < α := by
    by_contra hc
    push Not at hc
    have : ρ ≤ 2 ^ (k + s - i) := hρ.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    rw [cnt_small hρ0 this] at hk; omega
  have hLα : ρ - 2 ^ β ≤ 2 ^ α := by
    have : (2:ℚ) ^ (α + 1 - i) ≤ 2 ^ α := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := zpow_pos (by norm_num : (0:ℚ) < 2) β
    linarith
  have h1 : cnt X (k - 1 + s) = cnt (ρ - 2 ^ β) (k - 1 + s) + 1 := by
    rw [hX, show ρ + 2 ^ α - 2 ^ β = 2 ^ α + (ρ - 2 ^ β) by ring]
    exact cnt_top_add hL0 hLα htα.le
  have h2 : cnt ρ (k - 1 + s) ≤ cnt (ρ - 2 ^ β) (k - 1 + s) + 1 := by
    have := cnt_add_bit_le hL0 β (k - 1 + s)
    rwa [sub_add_cancel] at this
  have h3 := cnt_le_add ρ (k + s - i) (i - 1)
  have e : k + s - (i : ℤ) + ((i - 1 : ℕ) : ℤ) = k - 1 + s := by omega
  rw [e] at h3
  omega

/-! ### Part 2: `E_x` of a RUN split -/

theorem edef_mul (x t : ℚ) : Edef x t = (x + 1 - t) * 2 ^ (hmax x + 1) := by
  unfold Edef gapOf; field_simp

theorem pow_ratio (K m : ℕ) : (1:ℚ) / 2 ^ (K + m) * 2 ^ (K + 1) = 2 ^ ((1:ℤ) - m) := by
  rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, pow_add, pow_add]; field_simp

/-- `E_x(b) = E_x(r) + 2^(1-n) - 2^(1-j)` for a RUN or A split. -/
theorem edef_run {x r b : ℚ} {n j : ℕ} (hsum : sj x j + b = sj x n + r) :
    Edef x b = Edef x r + 2 ^ ((1:ℤ) - n) - 2 ^ ((1:ℤ) - j) := by
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add] at e
  rw [edef_mul, edef_mul, ← pow_ratio (hmax x) n, ← pow_ratio (hmax x) j, e]; ring

theorem H_le_gap (x : ℚ) {n : ℕ} (hn : 1 ≤ n) : (1:ℚ) / 2 ^ (hmax x + n) ≤ gapOf x :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ### Part 3: RUN-J, every base -/

/-- `Pw_runJ` and MON-P (`Y = x`): the `b` side of a RUN-J split (`b ≥ T - H`): `h(b) ≤ h(r)`. -/
theorem runJ_b_side {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hj : n < j)
    (hb : IsFusible b) (hsum : sj x j + b = sj x n + r)
    (hbJ : x + 1 - 1 / 2 ^ (hmax x + n) ≤ b) : hmax b ≤ hmax r := by
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add] at e
  have hHg := H_le_gap x hS.hn
  have hg := gapOf_pos x
  have hq0 : (0:ℚ) < 1 / 2 ^ (hmax x + j) := by positivity
  have hqH : (1:ℚ) / 2 ^ (hmax x + j) < 1 / 2 ^ (hmax x + n) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hrlo := hS.hrlo
  have hrhi := hS.hrhi
  have hWr : InW x r := ⟨by linarith, hrhi⟩
  have hWb : InW x b := ⟨by linarith, by linarith⟩
  have hru := r_lt_u hS
  have hP : Pw (Edef x b) (Edef x r) := by
    rw [edef_run hsum, add_sub_assoc]
    apply Pw_runJ (by omega)
    · rw [edef_mul]; have : (0:ℚ) < 2 ^ (hmax x + 1) := by positivity
      exact mul_pos (by linarith) this
    · rw [edef_mul, ← pow_ratio (hmax x) j]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact MonP.monP _ hIH x hS.hx b r hb hS.hr hWb hWr (by linarith) hru hP

/-- RUN-J closed at every base: `h(a), h(b) ≤ h(r)`. -/
theorem runJ_closed {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hj : n < j)
    (hb : IsFusible b) (hab : |sj x j - b| < 1) (hsum : sj x j + b = sj x n + r)
    (hbJ : x + 1 - 1 / 2 ^ (hmax x + n) ≤ b) : hmax (sj x j) ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hbr := runJ_b_side hS hIH hj hb hsum hbJ
  by_cases hrs : IsSucc r
  · have hne : r ≠ x + 1 - 1 / 2 ^ (hmax x + n) := by
      intro h
      have e := b_eq rfl hsum
      have : (0:ℚ) < 1 / 2 ^ hmax x / 2 ^ j := by positivity
      have : (1:ℚ) / 2 ^ hmax x / 2 ^ j < 1 / 2 ^ hmax x / 2 ^ n :=
        div_lt_div_of_pos_left (by positivity) (by positivity)
          (pow_lt_pow_right₀ (by norm_num) hj)
      rw [pw_add] at h hbJ
      linarith
    exact succ_r_bound hS hIH hrs hne (sj_fus hS.hx j).1 hb hab hsum
  · exact ⟨by have := runJ_a_side hS hrs hj hsum hbJ; omega, hbr⟩

/-! ### Part 4: RUN-low at a base with condition C -/

/-- Condition C : `Y = x - 2H` is fusible with gap `H`, i.e. `h(Y) = h(x) + n - 1`. -/
def CondC (x : ℚ) (n : ℕ) : Prop :=
  IsFusible (x - 2 / 2 ^ (hmax x + n)) ∧ hmax (x - 2 / 2 ^ (hmax x + n)) + 1 = hmax x + n

/-- C holds at every run limit `x = z(Y_0) = Y_0 + 2m(Y_0)` of a limit `Y_0` (LIM, `SE1.lim_full`):
`x - 2H = s^n(Y_0)`. -/
theorem condC_runLimit {Y0 : ℚ} (hY0 : IsFusible Y0) (hpos : 0 < Y0) (hns : ¬ IsSucc Y0) (n : ℕ) :
    CondC (Y0 + 2 * gapOf Y0) n := by
  have hL := SE1.lim_full hY0 hpos hns
  have e : Y0 + 2 * gapOf Y0 - 2 / 2 ^ (hmax (Y0 + 2 * gapOf Y0) + n) = sj Y0 n := by
    rw [hL, pow_add (2:ℚ) (hmax Y0 + 1) n]; unfold sj gapOf; field_simp; ring
  rw [CondC, e, (sj_fus hY0 n).2, hL]
  exact ⟨(sj_fus hY0 n).1, by ring⟩

/-- C holds at `x = 1 = z(0)`: `1 - 2H = 1 - 2^-(n+1)` has height `n + 1`. -/
theorem condC_one (n : ℕ) : CondC 1 n := by
  have e : (1:ℚ) - 2 / 2 ^ (hmax (1:ℚ) + n) = 1 - 1 / 2 ^ (n + 1) := by
    rw [R2.hmax_one_eq, show 2 + n = (n + 1) + 1 by ring, pow_succ (2:ℚ) (n + 1)]; field_simp
  rw [CondC, e, MonP.hmax_one_sub, R2.hmax_one_eq]
  refine ⟨?_, by ring⟩
  have := window (z := 0) (by exact IsFusible.zero) (n + 1)
  simpa using this

theorem sj_zero (Y : ℚ) : sj Y 0 = Y := by unfold sj; norm_num

theorem sj_succ {Y : ℚ} (hY : IsFusible Y) (i : ℕ) : sj Y (i + 1) = sj Y i + gapOf (sj Y i) := by
  unfold gapOf; rw [(sj_fus hY i).2, sj_eq, sj_eq, pow_succ, pow_add, pow_succ]; field_simp; ring

/-- A point of the window of a successor `s(Z)` has base `Z` (the window is one cell). -/
theorem succ_window_base {Z t : ℚ} (hZ : IsFusible Z) (ht : InW (Z + gapOf Z) t) : IsBase t Z := by
  have hh : hmax (Z + gapOf Z) = hmax Z + 1 := hmax_succ hZ
  have hg : gapOf (Z + gapOf Z) = gapOf Z / 2 := by
    unfold gapOf at hh ⊢; rw [hh, pow_succ]; field_simp
  obtain ⟨h1, h2⟩ := ht
  rw [hg] at h1
  refine ⟨hZ, by linarith, fun w hw hwt => ?_⟩
  by_contra hc
  push Not at hc
  exact gap hZ w hw ⟨hc, by unfold gapOf at h2; linarith⟩

/-- `i` successor descents along the run of `Y` (instance "successor `Y`": `E ↦ strip E`):
a point of `W(s^i Y)` below `u` maps to a point of `W(Y)` with height `i` lower and `i` fewer entries. -/
theorem succ_chain {u Y : ℚ} (hIH : IH u) (hY : IsFusible Y) :
    ∀ i : ℕ, ∀ t, IsFusible t → t < u → InW (sj Y i) t →
      ∃ t', IsFusible t' ∧ InW Y t' ∧ t' < u ∧ hmax t = hmax t' + i ∧
        ∀ k, cnt (Edef Y t') k = cnt (Edef (sj Y i) t) k - i
  | 0, t, ht, htu, hW => ⟨t, ht, by rwa [sj_zero] at hW, htu, by simp, fun k => by simp [sj_zero]⟩
  | i + 1, t, ht, htu, hW => by
    have hZ := (sj_fus hY i).1
    rw [sj_succ hY i] at hW ⊢
    set Z := sj Y i with hZdef
    have hB := succ_window_base hZ hW
    obtain ⟨p, hp⟩ := cell_iv hB
    have hsZ : IsFusible (Z + gapOf Z) := (succ_eq hZ).1
    obtain ⟨N, hN, -, -, -, -, -, -, -, -, hc⟩ := cell_lemma hsZ hW hB hp
    have hN0 : N = 0 := by
      have hg := gapOf_pos Z
      have : (N : ℚ) * gapOf Z = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact_mod_cast h
      · linarith
    have hh : hmax (Z + gapOf Z) = hmax Z + 1 := hmax_succ hZ
    have hl : ((hmax (Z + gapOf Z) : ℕ) : ℤ) - hmax Z = 1 := by rw [hh]; push_cast; ring
    obtain ⟨hF, hht⟩ := cell_exact hIH ht htu hp
    obtain ⟨-, -, -, hWt, hlt⟩ := descent_value hp
    obtain ⟨t', h1, h2, h3, h4, h5⟩ := succ_chain hIH hY i _ hF (lt_trans hlt htu) hWt
    refine ⟨t', h1, h2, h3, by omega, fun k => ?_⟩
    rw [h5, hc, hl, hN0, pc_zero, show k + 1 - 1 = k by ring]
    omega

/-- `Pw_runLow` and MON-P, at a base with condition C: the `b` side of a RUN-low split
(`b < T - H`): `h(b) + 1 ≤ h(r)`. Interior or endpoint `r`, any `D`;
`j > n` is not needed (`b < T - H` already forces it). -/
theorem runLow_b_side {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hC : CondC x n)
    (hIH : IH (uOf x n r)) (hb : IsFusible b) (hsum : sj x j + b = sj x n + r)
    (hlow : b < x + 1 - 1 / 2 ^ (hmax x + n)) : hmax b + 1 ≤ hmax r := by
  obtain ⟨hY, hYh⟩ := hC
  have hn := hS.hn
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add] at e
  set K := hmax x with hKdef
  set H : ℚ := 1 / 2 ^ (K + n) with hHdef
  set q : ℚ := 1 / 2 ^ (K + j) with hqdef
  set Y := x - 2 / 2 ^ (K + n) with hYdef
  have hH0 : 0 < H := by positivity
  have hq0 : 0 < q := by positivity
  have hHg := H_le_gap x hn
  have hg := gapOf_pos x
  have hGY : (1:ℚ) / 2 ^ (hmax Y + 1) = H := by rw [hYh]
  have hYx : x = Y + 2 * H := by rw [hYdef, hHdef]; ring
  have hrlo := hS.hrlo
  have hrhi := hS.hrhi
  have hru := r_lt_u hS
  have hY0 := hY.nonneg
  -- b: one window map at frame x, base Y
  have hWb : InW x b := ⟨by linarith, by linarith⟩
  have hBb : IsBase b Y := by
    refine ⟨hY, by linarith, fun w hw hwb => ?_⟩
    by_contra hc
    push Not at hc
    exact gap hY w hw ⟨hc, by rw [hGY]; linarith⟩
  obtain ⟨pb, hpb⟩ := cell_iv hBb
  obtain ⟨Nb, hNb, -, -, -, -, -, -, -, -, hcb⟩ := cell_lemma hS.hx hWb hBb hpb
  have hgY : gapOf Y = H := hGY
  have hNb1 : Nb = 1 := by
    rw [hgY] at hNb
    have : ((Nb : ℚ) - 1) * H = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · have : (Nb : ℚ) = 1 := by linarith
      exact_mod_cast this
    · linarith
  have hlb : ((K : ℕ) : ℤ) - hmax Y = 1 - n := by omega
  obtain ⟨hFb, hhb⟩ := cell_exact hIH hb (by linarith) hpb
  obtain ⟨-, -, -, hWtb, hltb⟩ := descent_value hpb
  -- r: base on the run of Y
  obtain ⟨Zr, hZrF, hZr1, hZrmax⟩ := exists_pred (t := r - 1) (by linarith)
  have hBr : IsBase r Zr := ⟨hZrF, hZr1, hZrmax⟩
  have hsY : Y + H ≤ Zr := by
    apply hZrmax
    · have := (succ_eq hY).1; rwa [hGY] at this
    · linarith
  have hYp : (1:ℚ) / 2 ^ hmax Y = 2 * H := by
    rw [← hGY, pow_succ]; field_simp
  obtain ⟨i, hZi, hZh⟩ := run_char hY hZrF (by linarith) (by rw [hYp]; linarith)
  have hZsj : Zr = sj Y i := by unfold sj; exact hZi
  have hZi' : Zr = Y + (2 - 2 / 2 ^ i) * H := by rw [hZi, ← hGY]; ring
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; norm_num at hZi'; linarith
    · exact h
  have hWr : InW x r := ⟨by linarith, hrhi⟩
  obtain ⟨pr, hpr⟩ := cell_iv hBr
  obtain ⟨Nr, hNr, -, -, -, hEr, -, hX1, -, -, hcr⟩ := cell_lemma hS.hx hWr hBr hpr
  have hgZ : gapOf Zr = H / 2 ^ i := by
    unfold gapOf; rw [hZh, show hmax Y + i + 1 = (hmax Y + 1) + i by ring, pow_add, ← div_div, hGY]
  have hNr1 : Nr = 1 := by
    rw [hgZ, hZi'] at hNr
    have h2i : (0:ℚ) < 2 ^ i := by positivity
    have : ((Nr : ℚ) - 1) * (H / 2 ^ i) = 0 := by
      rw [hYx] at hNr; field_simp at hNr ⊢; linarith
    rcases mul_eq_zero.mp this with h | h
    · have : (Nr : ℚ) = 1 := by linarith
      exact_mod_cast this
    · have : 0 < H / 2 ^ i := by positivity
      linarith
  have hlr : ((K : ℕ) : ℤ) - hmax Zr = 1 - n - i := by rw [hZh]; push_cast; omega
  obtain ⟨hFr, hhr⟩ := cell_exact hIH hS.hr hru hpr
  obtain ⟨-, -, -, hWtr, hltr⟩ := descent_value hpr
  have hWtr2 : InW (sj Y i) (partner Zr (Zr + gapOf Zr) r pr) := by rw [← hZsj]; exact hWtr
  obtain ⟨tr, hFtr, hWtr', htru, hhtr, hctr⟩ := succ_chain hIH hY i _ hFr (by linarith) hWtr2
  -- the word test at Y
  have hρ : Edef x r ≤ 2 ^ (((1:ℤ) - n) + 1 - i) := by
    have hXr : cellRest Zr r ≤ 1 := hX1.trans (by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    rw [hEr, hNr1, hlr, show ((1:ℤ) - n) + 1 - i = (1 - n - i) + 1 by ring, zpow_add_one₀ (by norm_num)]
    have : (0:ℚ) < 2 ^ ((1:ℤ) - n - i) := zpow_pos (by norm_num) _
    push_cast
    nlinarith
  have hρβ : (2:ℚ) ^ ((1:ℤ) - j) < Edef x r := by
    rw [edef_mul, ← pow_ratio K j]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hP : Pw (Edef Y (partner Y (Y + gapOf Y) b pb)) (Edef Y tr) := by
    apply Pw_runLow (s := -(n:ℤ)) hi hρβ hρ (edef_run hsum)
    · intro k
      rw [hcb, hNb1, pc_one, hlb, show k + (1 - (n:ℤ)) - 1 = k + -(n:ℤ) by ring]
    · intro k
      rw [hctr, ← hZsj, hcr, hNr1, pc_one, hlr, show k + (1 - (n:ℤ) - i) - 1 = k + -(n:ℤ) - i by ring]
      omega
  have hmon := MonP.monP _ hIH Y hY _ _ hFb hFtr hWtb hWtr' (by linarith) htru hP
  omega

/-- RUN-low closed at a base with condition C: `h(a), h(b) ≤ h(r)` (a side: L8, or Lemma 3). -/
theorem runLow_closed {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hC : CondC x n)
    (hIH : IH (uOf x n r)) (hj : n < j) (hb : IsFusible b) (hab : |sj x j - b| < 1)
    (hsum : sj x j + b = sj x n + r) (hlow : b < x + 1 - 1 / 2 ^ (hmax x + n)) :
    hmax (sj x j) ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hbr := runLow_b_side hS hC hIH hb hsum hlow
  by_cases hrl : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n)
  · rcases run_a_side hS hrl hj hb hsum with h | h <;> constructor <;> omega
  · push Not at hrl
    exact succ_r_bound hS hIH hrl.1 hrl.2 (sj_fus hS.hx j).1 hb hab hsum

/-! ### Part 5: every split class other than HIGH -/

/-- At a successor base, or a base with condition C, every split with `a < z = x + 2m(x)`
(classes A, CAN, RUN-J, RUN-low) satisfies (4): `h(a), h(b) ≤ h(r)`. -/
theorem nonHigh_closed {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r))
    (hbase : IsSucc x ∨ CondC x n) (ha : IsFusible a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) (hz : a < x + 2 * gapOf x) : hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  rcases split_cases hS ha hab hsum with h | ⟨j, hj1, rfl⟩
  · exact absurd h (not_le.mpr hz)
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · exact classA hS hIH hj1 hjn hb hsum
  · have hbr : b = r := by linarith
    subst hbr
    exact ⟨can_height hS, le_rfl⟩
  · by_cases hJ : x + 1 - 1 / 2 ^ (hmax x + n) ≤ b
    · exact runJ_closed hS hIH hjn hb hab hsum hJ
    · push Not at hJ
      rcases hbase with hxs | hC
      · exact succBase_runLow hS hxs hIH hjn hb hsum hJ
      · exact runLow_closed hS hC hIH hjn hb hab hsum hJ

end FusibleNumber.RunWords
