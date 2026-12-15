module
public import Fusible.SE1Struct

@[expose] public section

/-!
# SuccEntry1 (+; Lemma 2 +)

At frame 1 of a successor base `x = s(y)` (`y = p` in `GapA2.SuccEntry1`), with `G = m(y) = 2e`:
* reflection: `B + C = 3G + H + d` with `B = y + 1 - b`, `C = U - a`, `U = y + 6G`, `d = T - r`;
* `region_bound`: `C/G = Cn/2^L` with `pc Cn ≤ 3` (under `R2w`);
* `entry_count`: subadditivity of `cnt` gives criterion (*), i.e. `P(E_y b, E_y r^(1))`;
* MON-P at `y` (`MonP.monP`) and the exact window map at `r` (`Cell.cell_exact`) give `h(b) ≤ h(r) - 1`.
-/

namespace FusibleNumber.SE1

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell

/-! ### Popcount helpers -/

theorem pc_pos' : ∀ r : ℕ, 0 < r → 1 ≤ pc r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rw [pc_rec r]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have := ih (r / 2) (by omega) (by omega); omega
    · omega

theorem pc_le_of (u v w : ℕ) : pc (2 ^ u + 2 ^ v + 2 ^ w) ≤ 3 := by
  have h1 := pc_add (2 ^ u + 2 ^ v) (2 ^ w)
  have h2 := pc_add (2 ^ u) (2 ^ v)
  rw [pc_pow] at h1 h2
  rw [pc_pow] at h2
  omega

theorem pc_le_two (u v : ℕ) : pc (2 ^ u + 2 ^ v) ≤ 3 := by
  have h2 := pc_add (2 ^ u) (2 ^ v)
  rw [pc_pow, pc_pow] at h2
  omega

theorem pc_le_one (u : ℕ) : pc (2 ^ u) ≤ 3 := by rw [pc_pow]; omega

theorem gap_mono {y z : ℚ} (h : hmax z ≤ hmax y) : gapOf y ≤ gapOf z := by
  unfold gapOf
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem gap_eq' {y z : ℚ} (h : hmax z = hmax y) : gapOf z = gapOf y := by
  unfold gapOf; rw [h]

theorem gap_two {y z : ℚ} (h : hmax z + 1 = hmax y) : gapOf z = 2 * gapOf y := by
  unfold gapOf; rw [← h, pow_succ (2 : ℚ) (hmax z + 1)]; field_simp

theorem gap_two_le {y z : ℚ} (h : hmax z + 1 ≤ hmax y) : 2 * gapOf y ≤ gapOf z := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [gap_pow (y := z) (z := y) (k + 1) (by omega)]
  have h2 : (2 : ℚ) ≤ 2 ^ (k + 1) := by
    have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := k); rw [pow_succ]; linarith
  have := gapOf_pos z
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

theorem gap_four_le {y z : ℚ} (h : hmax z + 2 ≤ hmax y) : 4 * gapOf y ≤ gapOf z := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [gap_pow (y := z) (z := y) (k + 2) (by omega)]
  have h2 : (4 : ℚ) ≤ 2 ^ (k + 2) := by
    have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := k); rw [pow_add]; nlinarith
  have := gapOf_pos z
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-! ### Region bound : `w(U - a) ≤ 3` -/

theorem hmax_half : hmax (1 / 2 : ℚ) = 1 := by
  rw [show (1 / 2 : ℚ) = 1 - 1 / 2 ^ 1 by norm_num, MonP.hmax_one_sub]

theorem region_bound (hR2 : R2w) {y a : ℚ} (hy : IsFusible y) (hpos : 0 < y) (ha : IsFusible a)
    (h1 : y + 2 * gapOf y ≤ a) (h2 : a < y + 5 * gapOf y) (h3 : y = 1 / 2 → a < 11 / 8) :
    ∃ Cn L : ℕ, (y + 6 * gapOf y - a) / gapOf y = (Cn : ℚ) / 2 ^ L ∧ pc Cn ≤ 3 := by
  obtain ⟨hzF, hz0, hzns, hzle, hzeq⟩ := kz hy hpos
  have hG := gapOf_pos y
  rcases (show hmax (y + 2 * gapOf y) = hmax y + 1 ∨ hmax (y + 2 * gapOf y) = hmax y ∨
      hmax (y + 2 * gapOf y) + 1 ≤ hmax y by omega) with hA | hB | hC
  · -- gap of z is G/2
    have hgz : gapOf (y + 2 * gapOf y) = gapOf y / 2 := gap_half hA
    by_cases hlow : a < y + 2 * gapOf y + 4 * gapOf (y + 2 * gapOf y)
    · obtain ⟨i, j, hij, -⟩ := chain_mem hzF hz0 hzns ha h1 hlow
      refine ⟨2 ^ (i + j + 1) + 2 ^ j + 1, i + j, ?_, by simpa using pc_le_of (i + j + 1) j 0⟩
      rw [hij, hgz]; push_cast; field_simp; ring
    · push Not at hlow
      rw [hgz] at hlow
      rcases hzeq hA with hns | h12
      · have hp2F := chain_top_fus hzF hz0 hzns
        have hp2ns := chain_top_ns hzF hz0 hzns
        have e2 : y + 2 * gapOf y + 4 * gapOf (y + 2 * gapOf y) = y + 4 * gapOf y := by
          rw [hgz]; ring
        rw [e2] at hp2F hp2ns
        have hR := hR2 y hy hpos hns
        have hp20 : 0 < y + 4 * gapOf y := by linarith
        rcases (show hmax (y + 4 * gapOf y) = hmax y + 2 ∨ hmax (y + 4 * gapOf y) = hmax y + 1 ∨
            hmax (y + 4 * gapOf y) ≤ hmax y by omega) with k2 | k1 | k0
        · have hg2 : gapOf (y + 4 * gapOf y) = gapOf y / 2 ^ 2 := gap_pow 2 k2
          obtain ⟨i, j, hij, -⟩ := chain_mem hp2F hp20 hp2ns ha (by linarith)
            (by rw [hg2]; linarith)
          refine ⟨2 ^ (i + j + 1) + 2 ^ j + 1, i + j + 1, ?_, by simpa using pc_le_of (i + j + 1) j 0⟩
          rw [hij, hg2]; push_cast; field_simp; ring
        · have hg2 : gapOf (y + 4 * gapOf y) = gapOf y / 2 := gap_half k1
          obtain ⟨j, hj, -⟩ := run_mem hp2F ha (by linarith) (by rw [hg2]; linarith)
          refine ⟨2 ^ j + 1, j, ?_, by simpa using pc_le_two j 0⟩
          rw [hj, hg2]; push_cast; field_simp; ring
        · have hg2 : gapOf y ≤ gapOf (y + 4 * gapOf y) := gap_mono k0
          obtain ⟨j, hj, -⟩ := run_mem hp2F ha (by linarith) (by linarith)
          rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · subst hj0
            refine ⟨2 ^ 1, 0, ?_, pc_le_one 1⟩
            rw [hj]; field_simp; ring
          · exfalso
            have : (1 : ℚ) / 2 ^ j ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (2 : ℚ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj0
              linarith
            have hg2' := gapOf_pos (y + 4 * gapOf y)
            nlinarith
      · exfalso
        have hG4 : gapOf y = 1 / 4 := by rw [h12, gapOf_eq, hmax_half]; norm_num
        have := h3 h12
        rw [hG4, h12] at hlow
        linarith
  · -- gap of z is G
    have hgz : gapOf (y + 2 * gapOf y) = gapOf y := gap_eq' hB
    obtain ⟨i, j, hij, -⟩ := chain_mem hzF hz0 hzns ha h1 (by rw [hgz]; linarith)
    refine ⟨2 ^ (j + 1) + 2 ^ 1, i + j, ?_, pc_le_two _ _⟩
    rw [hij, hgz]; push_cast; field_simp; ring
  · -- gap of z is at least 2G
    have hgz : 2 * gapOf y ≤ gapOf (y + 2 * gapOf y) := gap_two_le hC
    obtain ⟨j, hj, -⟩ := run_mem hzF ha h1 (by linarith)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      refine ⟨2 ^ 2, 0, ?_, pc_le_one 2⟩
      rw [hj]; field_simp; ring
    · have hj2 : (1 : ℚ) / 2 ^ j ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℚ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj0
        linarith
      have hgz2 : gapOf (y + 2 * gapOf y) = 2 * gapOf y := by
        rcases (show hmax (y + 2 * gapOf y) + 1 = hmax y ∨ hmax (y + 2 * gapOf y) + 2 ≤ hmax y by
            omega) with e | e
        · exact gap_two e
        · exfalso
          have h4 : 4 * gapOf y ≤ gapOf (y + 2 * gapOf y) := gap_four_le e
          have := gapOf_pos (y + 2 * gapOf y)
          nlinarith
      refine ⟨2 ^ 2, j, ?_, pc_le_one 2⟩
      rw [hj, hgz2]; push_cast; field_simp; ring

/-! ### Word arithmetic: criterion (*) -/

theorem ceil_pc_add (X Q f : ℚ) (q c : ℕ) (hX : 0 < X) (hQ : Q = q + f) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hc : f = 0 ∨ 1 ≤ c) :
    pc (⌈X + Q⌉ - 1).toNat ≤ pc (⌈X⌉ - 1).toNat + pc q + c := by
  have hA0 : 0 < ⌈X⌉ := Int.ceil_pos.mpr hX
  obtain ⟨A, hA'⟩ : ∃ A : ℕ, ⌈X⌉ - 1 = A := ⟨(⌈X⌉ - 1).toNat, by omega⟩
  have e1 : ⌈X + Q⌉ = ⌈X + f⌉ + q := by
    rw [hQ, show X + ((q : ℚ) + f) = (X + f) + ((q : ℤ) : ℚ) by push_cast; ring, Int.ceil_add_intCast]
  have h2 : ⌈X⌉ ≤ ⌈X + f⌉ := Int.ceil_mono (by linarith)
  have h1 : ⌈X + f⌉ ≤ ⌈X⌉ + 1 := by
    rw [Int.ceil_le]; push_cast; have := Int.le_ceil X; linarith
  have hpq := pc_add A q
  have hpq1 := pc_add (A + q) 1
  rw [pc_one] at hpq1
  rcases eq_or_lt_of_le h2 with h | h
  · rw [e1, ← h, show ⌈X⌉ + (q : ℤ) - 1 = ((A + q : ℕ) : ℤ) by push_cast; omega, hA',
      Int.toNat_natCast, Int.toNat_natCast]
    omega
  · have hf : f ≠ 0 := by rintro rfl; simp at h
    have hc1 : 1 ≤ c := hc.resolve_left hf
    have h' : ⌈X + f⌉ = ⌈X⌉ + 1 := by omega
    rw [e1, h', show ⌈X⌉ + 1 + (q : ℤ) - 1 = ((A + q + 1 : ℕ) : ℤ) by push_cast; omega, hA',
      Int.toNat_natCast, Int.toNat_natCast]
    omega

/-- Adding `C = Cn/2^L` adds at most `w(C)` entries above any threshold . -/
theorem cnt_add_dyadic (X : ℚ) (hX : 0 < X) (Cn L : ℕ) (j : ℤ) :
    cnt (X + Cn / 2 ^ L) j ≤ cnt X j + pc Cn := by
  unfold cnt
  have hX' : 0 < X / 2 ^ j := div_pos hX (zpow_pos (by norm_num) j)
  have e : (X + Cn / 2 ^ L) / 2 ^ j = X / 2 ^ j + Cn * 2 ^ (-(L : ℤ) - j) := by
    rw [add_div, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]; field_simp
  rw [e]
  rcases le_or_gt 0 (-(L : ℤ) - j) with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, -(L : ℤ) - j = t := ⟨_, (Int.toNat_of_nonneg hs).symm⟩
    rw [ht, zpow_natCast]
    have := ceil_pc_add (X / 2 ^ j) ((Cn : ℚ) * 2 ^ t) 0 (Cn * 2 ^ t) 0 hX'
      (by push_cast; ring) le_rfl one_pos (Or.inl rfl)
    have hpc : pc (Cn * 2 ^ t) = pc Cn := by
      have := pc_split t Cn 0 (by positivity); simpa [pc_zero, mul_comm] using this
    omega
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(L : ℤ) - j = -(m : ℤ) := ⟨(-(-(L : ℤ) - j)).toNat, by omega⟩
    rw [hm, zpow_neg, zpow_natCast]
    have hCn : Cn = 2 ^ m * (Cn / 2 ^ m) + Cn % 2 ^ m := (Nat.div_add_mod Cn (2 ^ m)).symm
    have hr : Cn % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hf1 : ((Cn % 2 ^ m : ℕ) : ℚ) / 2 ^ m < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hr
    have := ceil_pc_add (X / 2 ^ j) ((Cn : ℚ) * (2 ^ m)⁻¹) (((Cn % 2 ^ m : ℕ) : ℚ) / 2 ^ m)
      (Cn / 2 ^ m) (pc (Cn % 2 ^ m)) hX'
      (by
        conv_lhs => rw [hCn]
        push_cast; field_simp)
      (by positivity) hf1
      (by
        rcases Nat.eq_zero_or_pos (Cn % 2 ^ m) with h | h
        · left; rw [h]; simp
        · right; exact pc_pos' _ h)
    have hsplit := pc_split m (Cn / 2 ^ m) (Cn % 2 ^ m) hr
    rw [← hCn] at hsplit
    omega

theorem pc_three : pc 3 = 2 := by
  rw [pc_rec 3]; norm_num [pc_one]

/-- Criterion (*) at frame 1: `X + C = 3 + 2^-n + D` with `w(C) ≤ 3` gives `cnt D ≤ cnt X`
wherever `D` has an entry. -/
theorem entry_count {X D : ℚ} (n : ℕ) (hn : 1 ≤ n) (hX : 0 < X) (hD0 : 0 < D) (hD1 : D ≤ 1 / 2 ^ n)
    (Cn L : ℕ) (hC : pc Cn ≤ 3) (hsum : X + Cn / 2 ^ L = 3 + 1 / 2 ^ n + D) (j : ℤ)
    (hj : 1 ≤ cnt D j) : cnt D j ≤ cnt X j := by
  have hjlt : j < -(n : ℤ) := by
    by_contra hc
    push Not at hc
    have : D ≤ 2 ^ j := hD1.trans (by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) hc)
    rw [cnt_small hD0 this] at hj; omega
  have hsub := cnt_add_dyadic X hX Cn L j
  rw [hsum] at hsub
  have hDn : D * 2 ^ n ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hD1; linarith
  have e : (3 : ℚ) + 1 / 2 ^ n + D = (((3 * 2 ^ n + 1 : ℕ) : ℚ) + D * 2 ^ n) * 2 ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]; push_cast; field_simp
  rw [e, cnt_mul_zpow, cnt_nat_add _ (by positivity) hDn] at hsub
  rw [show (j - -(n : ℤ)).toNat = 0 by omega, pow_zero, Nat.div_one] at hsub
  have e2 : cnt (D * 2 ^ n) (j - -(n : ℤ)) = cnt D j := by
    rw [← zpow_natCast, cnt_mul_zpow]; congr 1; ring
  have hpc : pc (3 * 2 ^ n + 1) = 3 := by
    have := pc_split n 3 1 (Nat.one_lt_two_pow (by omega))
    rw [show 2 ^ n * 3 + 1 = 3 * 2 ^ n + 1 by ring, pc_three, pc_one] at this
    exact this
  rw [e2, hpc] at hsub
  omega

/-- `P(X, 2·strip D)` from the count comparison. -/
theorem entry_Pw {X D : ℚ} {p' : ℕ} (hDp1 : 1 / 2 ^ (p' + 1) < D) (hDp2 : D ≤ 1 / 2 ^ p')
    (hcount : ∀ j, 1 ≤ cnt D j → cnt D j ≤ cnt X j) : Pw X (2 * D - 1 / 2 ^ p') := by
  intro i hi
  have e : 2 * D - 1 / 2 ^ p' = (D - 1 / 2 ^ (p' + 1)) * 2 ^ (1 : ℤ) := by
    rw [zpow_one, pow_succ]; field_simp
  rw [e, cnt_mul_zpow, cnt_strip hDp1 hDp2] at hi ⊢
  have := hcount (i - 1) (by omega)
  omega

/-! ### SuccEntry1 -/

/-- `GapA2.SuccEntry1`, from weak R2 (`R2w`) only. -/
theorem succEntry1 (hR2 : R2w) : SuccEntry1 := by
  intro x n r a b p hS hIH hp hp0 hxp hbase hW hbx
  obtain ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS
  have hhx : hmax x = hmax p + 1 := by rw [hxp]; unfold gapOf; exact hmax_succ hp
  have he : gapOf x = gapOf p / 2 := gap_half hhx
  have hG := gapOf_pos p
  have hH : (1 : ℚ) / 2 ^ (hmax x + n) = gapOf p / 2 ^ n := by
    rw [hhx, gapOf_eq, pow_add]; field_simp
  have hn2 : (2 : ℚ) ≤ 2 ^ n := by
    have : (2 : ℚ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    simpa using this
  have hHG : gapOf p / 2 ^ n ≤ gapOf p / 2 := div_le_div_of_nonneg_left hG.le (by norm_num) hn2
  have hH0 : 0 < gapOf p / 2 ^ n := by positivity
  rw [hH] at hrlo hsum hbw
  rw [he] at hsum hza hbx
  -- the window map at `p = base r`
  obtain ⟨p', hp'⟩ := cell_iv hbase
  obtain ⟨hD1, hD2, hE, hWr1, hlt⟩ := descent_value hp'
  have hru : r < uOf x n r := by
    unfold uOf; rw [he, hH]; linarith
  have hbu : b < uOf x n r := by
    unfold uOf; rw [he, hH]; linarith
  obtain ⟨hr1F, hr1h⟩ := cell_exact hIH hr hru hp'
  -- the region bound for `a`
  have hW1 := hW.1
  have hW2 := hW.2
  have hreg1 : p + 2 * gapOf p ≤ a := by linarith
  have hreg2 : a < p + 5 * gapOf p := by linarith
  obtain ⟨Cn, L, hCL, hpc⟩ := region_bound hR2 hp hp0 ha hreg1 hreg2 (by
    intro h12
    have hG4 : gapOf p = 1 / 4 := by rw [h12, gapOf_eq, hmax_half]; norm_num
    linarith)
  -- criterion (*)
  have hD0 : 0 < cellRest p r := lt_trans (by positivity) hD1
  have hDn : cellRest p r ≤ 1 / 2 ^ n := by
    unfold cellRest
    rw [div_le_iff₀ hG]
    have : 1 / 2 ^ n * gapOf p = gapOf p / 2 ^ n := by ring
    rw [this]; linarith
  have hX : 0 < Edef p b := by unfold Edef; exact div_pos (by linarith) hG
  have hsum' : Edef p b + Cn / 2 ^ L = 3 + 1 / 2 ^ n + cellRest p r := by
    have key : (p + 1 - b) + (p + 6 * gapOf p - a) =
        3 * gapOf p + gapOf p / 2 ^ n + (p + gapOf p + 1 - r) := by linarith
    rw [← hCL]; unfold Edef cellRest
    rw [← add_div, key]; field_simp
  have hPw : Pw (Edef p b) (Edef p (partner p (p + gapOf p) r p')) := by
    rw [hE]
    exact entry_Pw hD1 hD2 (entry_count n hn hX hD0 hDn Cn L hpc hsum')
  have hmon := MonP.monP _ hIH p hp b _ hb hr1F hW hWr1 hbu (hlt.trans hru) hPw
  omega

/-- GAP-A2 corner, closed: only weak R2 remains as a hypothesis. -/
theorem gapA2_corner_impossible_R2 (hR2 : R2w) {x r a b : ℚ} {n : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hcorner : a = x + 4 * gapOf x - 1 / 2 ^ hmax r) : False :=
  gapA2_corner_impossible MonP.monStar (succEntry1 hR2) EnxLimit.enxLimitDyadic hS hIH hcorner

end FusibleNumber.SE1
