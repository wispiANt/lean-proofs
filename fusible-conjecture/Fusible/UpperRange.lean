module
public import Fusible.SE1Main
public import Fusible.R2w

@[expose] public section

/-!
# UPPER at frame 0 (Theorem U0; open bottom at frame 0)

Uses Lemma 1 at `p = z`, `G = e`, the entry criterion at `j = 0`, and ("frame zero is
immediate") the closed bottom `b = x + 1 - 2e`.

Notation (`GapA2.High`): `e = m(x)`, `z = x + 2e`, `H = 2^-(h(x)+n)`, `c = z - H`,
HIGH split `a + b = c + r`, `z ≤ a ≤ b ≤ r - H`, `u = c ~ r`. In `e` units
`X = E_x(b)`, `C = (x + 4e - a)/e`, `D = E_x(r)`; reflection gives `X + C = 2 + 2^-(n-1) + D`.

* `u0_region` — Lemma 1 at `p = z`, `G = e`: `C = Cn/2^L` with `pc Cn ≤ 2`, and `C < 2` unless `pc Cn ≤ 1`.
* `cnt_merge` — the compulsory merge: `X, C < 2 < X + C` costs one entry.
* `upperU0` — every HIGH split whose `b` lies in `W(x)` or at its closed bottom has `h(b) ≤ h(r)`
  (MON-P at `x`, `MonP.main`), under the induction hypothesis below `u` only.
-/

namespace FusibleNumber.UpperRange

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1

/-! ### Popcount facts -/

theorem pc_lt_pow : ∀ s n : ℕ, n < 2 ^ s → pc n ≤ s := by
  intro s
  induction s with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [pc_zero]
  | succ s ih =>
    intro n hn
    rw [pc_rec n]
    have h2 : n / 2 < 2 ^ s := by rw [pow_succ] at hn; omega
    have := ih (n / 2) h2
    have : n % 2 ≤ 1 := by omega
    omega

/-- A sum of two numbers below `2^s` reaching `2^s` carries at least once. -/
theorem pc_merge : ∀ s A B : ℕ, A < 2 ^ s → B < 2 ^ s → 2 ^ s ≤ A + B →
    pc (A + B) + 1 ≤ pc A + pc B := by
  intro s
  induction s with
  | zero =>
    intro A B hA hB h
    simp at hA hB h; omega
  | succ s ih =>
    intro A B hA hB h
    rw [pow_succ] at hA hB h
    have hA2 : A / 2 < 2 ^ s := by omega
    have hB2 : B / 2 < 2 ^ s := by omega
    rw [pc_rec A, pc_rec B, pc_rec (A + B)]
    rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one B with hb | hb
    · have e1 : (A + B) / 2 = A / 2 + B / 2 := by omega
      have e2 : (A + B) % 2 = 0 := by omega
      have := ih (A / 2) (B / 2) hA2 hB2 (by omega)
      rw [e1, e2]; omega
    · have e1 : (A + B) / 2 = A / 2 + B / 2 := by omega
      have e2 : (A + B) % 2 = 1 := by omega
      have := ih (A / 2) (B / 2) hA2 hB2 (by omega)
      rw [e1, e2]; omega
    · have e1 : (A + B) / 2 = A / 2 + B / 2 := by omega
      have e2 : (A + B) % 2 = 1 := by omega
      have := ih (A / 2) (B / 2) hA2 hB2 (by omega)
      rw [e1, e2]; omega
    · have e1 : (A + B) / 2 = A / 2 + B / 2 + 1 := by omega
      have e2 : (A + B) % 2 = 0 := by omega
      have h1 := pc_add (A / 2 + B / 2) 1
      have h2 := pc_add (A / 2) (B / 2)
      rw [pc_one] at h1
      rw [e1, e2]; omega

/-- The merge with a possible carry `c ∈ {0,1}` from below the threshold. -/
theorem pc_merge2 (t A Q c : ℕ) (ht : 1 ≤ t) (hA : A < 2 ^ t) (hQ : Q < 2 ^ t) (hc : c ≤ 1)
    (hsum : 2 ^ t ≤ A + Q + c) : pc (A + Q + c) + 1 ≤ pc A + pc Q + c := by
  rcases Nat.lt_or_ge (Q + c) (2 ^ t) with hlt | hge
  · have h1 := pc_merge t A (Q + c) hA hlt (by omega)
    rw [← add_assoc] at h1
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simpa using h1
    · have hc1 : c = 1 := by omega
      subst hc1
      have := pc_add Q 1
      rw [pc_one] at this
      omega
  · have hc1 : c = 1 := by omega
    subst hc1
    have hQ' : Q = 2 ^ t - 1 := by omega
    have hpcQ : pc Q = t := by rw [hQ']; exact pc_pow_sub_one t
    have e : A + Q + 1 = A + 2 ^ t := by omega
    rw [e]
    have := pc_add A (2 ^ t)
    rw [pc_pow] at this
    omega

/-! ### Count arithmetic -/

/-- Splitting `C · 2^s = Q + f` with `Q ∈ ℕ`, `0 ≤ f < 1`, at most `w(C)` bits in total. -/
theorem split_dyadic (Cn L s : ℕ) : ∃ (Q : ℕ) (f : ℚ), (Cn : ℚ) / 2 ^ L * 2 ^ s = Q + f ∧
    0 ≤ f ∧ f < 1 ∧ (f = 0 ∨ pc Q + 1 ≤ pc Cn) ∧ pc Q ≤ pc Cn := by
  rcases le_or_gt L s with hLs | hLs
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hLs
    refine ⟨Cn * 2 ^ t, 0, ?_, le_rfl, one_pos, Or.inl rfl, ?_⟩
    · push_cast; rw [pow_add]; field_simp; ring
    · have := pc_split t Cn 0 (by positivity)
      simp [pc_zero, mul_comm] at this
      rw [this]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hLs
    -- L = s + m + 1
    set M := m + 1 with hM
    have hLM : L = s + M := by omega
    have hCn : Cn = 2 ^ M * (Cn / 2 ^ M) + Cn % 2 ^ M := (Nat.div_add_mod Cn (2 ^ M)).symm
    have hr : Cn % 2 ^ M < 2 ^ M := Nat.mod_lt _ (by positivity)
    have hsplit := pc_split M (Cn / 2 ^ M) (Cn % 2 ^ M) hr
    rw [← hCn] at hsplit
    refine ⟨Cn / 2 ^ M, ((Cn % 2 ^ M : ℕ) : ℚ) / 2 ^ M, ?_, by positivity, ?_, ?_, by omega⟩
    · rw [hLM, pow_add]
      conv_lhs => rw [hCn]
      push_cast; field_simp
    · rw [div_lt_one (by positivity)]; exact_mod_cast hr
    · rcases Nat.eq_zero_or_pos (Cn % 2 ^ M) with h | h
      · left; rw [h]; simp
      · right; have := pc_pos' _ h; omega

/-- COMPULSORY MERGE: `0 < X < 2`, `C = Cn/2^L < 2`, `X + C > 2`: at every threshold
`2^-s ≤ 1` the sum has at least one entry fewer than `cnt X + w(C)`. -/
theorem cnt_merge (X : ℚ) (hX : 0 < X) (hX2 : X < 2) (Cn L : ℕ) (hC2 : (Cn : ℚ) / 2 ^ L < 2)
    (hsum : 2 < X + Cn / 2 ^ L) (s : ℕ) :
    cnt (X + Cn / 2 ^ L) (-(s : ℤ)) + 1 ≤ cnt X (-(s : ℤ)) + pc Cn := by
  rw [cnt_neg, cnt_neg]
  obtain ⟨Q, f, hQf, hf0, hf1, hfc, hpcQ⟩ := split_dyadic Cn L s
  have hp : (0 : ℚ) < 2 ^ s := by positivity
  set Xs := X * 2 ^ s with hXs
  have hXs0 : 0 < Xs := by positivity
  have hXs2 : Xs < 2 ^ (s + 1) := by rw [hXs, pow_succ]; nlinarith
  have hQf2 : (Q : ℚ) + f < 2 ^ (s + 1) := by
    rw [← hQf, pow_succ]; nlinarith
  have hS : (2 : ℚ) ^ (s + 1) < Xs + (Q + f) := by
    rw [← hQf, hXs, pow_succ]; nlinarith
  have e1 : (X + Cn / 2 ^ L) * 2 ^ s = (Xs + f) + ((Q : ℤ) : ℚ) := by
    rw [add_mul, hQf, hXs]; push_cast; ring
  rw [e1, Int.ceil_add_intCast]
  have hA0 : 0 < ⌈Xs⌉ := Int.ceil_pos.mpr hXs0
  obtain ⟨A, hA'⟩ : ∃ A : ℕ, ⌈Xs⌉ - 1 = A := ⟨(⌈Xs⌉ - 1).toNat, by omega⟩
  have h2 : ⌈Xs⌉ ≤ ⌈Xs + f⌉ := Int.ceil_mono (by linarith)
  have h1 : ⌈Xs + f⌉ ≤ ⌈Xs⌉ + 1 := by
    rw [Int.ceil_le]; push_cast; have := Int.le_ceil Xs; linarith
  -- bounds as integers
  have hAt : (A : ℤ) < 2 ^ (s + 1) := by
    have : ⌈Xs⌉ ≤ 2 ^ (s + 1) := by
      rw [Int.ceil_le]; push_cast; exact hXs2.le
    omega
  have hQt : (Q : ℚ) < 2 ^ (s + 1) := by linarith
  have hQt' : Q < 2 ^ (s + 1) := by exact_mod_cast hQt
  have hAt' : A < 2 ^ (s + 1) := by exact_mod_cast hAt
  have hsumI : (2 : ℤ) ^ (s + 1) < ⌈Xs + f⌉ + Q := by
    have : (2 : ℚ) ^ (s + 1) - Q < Xs + f := by linarith
    have h3 : ((2 ^ (s + 1) - Q : ℤ) : ℚ) < Xs + f := by push_cast; exact this
    have := Int.lt_ceil.mpr h3
    omega
  rcases eq_or_lt_of_le h2 with h | h
  · -- no carry
    have hm := pc_merge2 (s + 1) A Q 0 (by omega) hAt' hQt' (by omega) (by
      have : (2 : ℤ) ^ (s + 1) ≤ A + Q := by omega
      exact_mod_cast this)
    rw [← h, show ⌈Xs⌉ + (Q : ℤ) - 1 = ((A + Q + 0 : ℕ) : ℤ) by push_cast; omega, hA',
      Int.toNat_natCast, Int.toNat_natCast]
    omega
  · -- one carry from below, so `f ≠ 0`
    have hf : f ≠ 0 := by rintro rfl; simp at h
    have hpc1 : pc Q + 1 ≤ pc Cn := hfc.resolve_left hf
    have h' : ⌈Xs + f⌉ = ⌈Xs⌉ + 1 := by omega
    have hm := pc_merge2 (s + 1) A Q 1 (by omega) hAt' hQt' le_rfl (by
      have : (2 : ℤ) ^ (s + 1) ≤ A + Q + 1 := by omega
      exact_mod_cast this)
    rw [h', show ⌈Xs⌉ + 1 + (Q : ℤ) - 1 = ((A + Q + 1 : ℕ) : ℤ) by push_cast; omega, hA',
      Int.toNat_natCast, Int.toNat_natCast]
    omega

/-- The word of `2 + 2^-m + D` (`0 < D ≤ 2^-m`) is `1, 2^-m` then that of `D`. -/
theorem cnt_target {D : ℚ} (m : ℕ) (hD0 : 0 < D) (hD1 : D ≤ 1 / 2 ^ m) (i : ℤ) (hi : 1 ≤ cnt D i) :
    i < -(m : ℤ) ∧ cnt (2 + 1 / 2 ^ m + D) i = cnt D i + 2 := by
  have hilt : i < -(m : ℤ) := by
    by_contra hc
    push Not at hc
    have : D ≤ 2 ^ i := hD1.trans (by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) hc)
    rw [cnt_small hD0 this] at hi; omega
  refine ⟨hilt, ?_⟩
  have hDm : D * 2 ^ m ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hD1; linarith
  have e : (2 : ℚ) + 1 / 2 ^ m + D = (((2 * 2 ^ m + 1 : ℕ) : ℚ) + D * 2 ^ m) * 2 ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast]; push_cast; field_simp
  rw [e, cnt_mul_zpow, cnt_nat_add _ (by positivity) hDm]
  rw [show (i - -(m : ℤ)).toNat = 0 by omega, pow_zero, Nat.div_one]
  have e2 : cnt (D * 2 ^ m) (i - -(m : ℤ)) = cnt D i := by
    rw [← zpow_natCast, cnt_mul_zpow]; congr 1; ring
  have hpc : pc (2 * 2 ^ m + 1) = 2 := by
    have := pc_split (m + 1) 1 1 (Nat.one_lt_two_pow (by omega))
    rw [pc_one, show 2 ^ (m + 1) * 1 + 1 = 2 * 2 ^ m + 1 by ring] at this
    exact this
  rw [e2, hpc]; ring

/-- `P(2, D)` for `0 < D ≤ 1`: the closed bottom of a window dominates every target. -/
theorem Pw_two {D : ℚ} (hD1 : D ≤ 1) : Pw 2 D := by
  intro i hi
  have hi0 : i < 0 := by
    by_contra hc
    push Not at hc
    rw [cnt_eq_zero D hD1 i hc] at hi; omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i = -(t : ℤ) := ⟨(-i).toNat, by omega⟩
  subst ht
  rw [show -(t : ℤ) - 1 = -((t + 1 : ℕ) : ℤ) by push_cast; ring, cnt_neg, cnt_neg]
  have hc2 : (⌈(2 : ℚ) * 2 ^ (t + 1)⌉ - 1).toNat = 2 ^ (t + 2) - 1 := by
    rw [show (2 : ℚ) * 2 ^ (t + 1) = (((2 ^ (t + 2) : ℕ) : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_intCast]
    have : 1 ≤ 2 ^ (t + 2) := Nat.one_le_two_pow
    omega
  rw [hc2, pc_pow_sub_one]
  have hp : (0 : ℚ) < 2 ^ t := by positivity
  have hcl : ⌈D * 2 ^ t⌉ ≤ ((2 ^ t : ℕ) : ℤ) := by
    rw [Int.ceil_le]; push_cast; exact mul_le_of_le_one_left hp.le hD1
  have hlt : (⌈D * 2 ^ t⌉ - 1).toNat < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have := pc_lt_pow t _ hlt
  omega

/-! ### Lemma 1 at `p = z`, `G = e` -/

theorem u0_region {x a : ℚ} (hx : IsFusible x) (hpos : 0 < x) (ha : IsFusible a)
    (h1 : x + 2 * gapOf x ≤ a) (h2 : a < x + 4 * gapOf x) :
    ∃ Cn L : ℕ, (x + 4 * gapOf x - a) / gapOf x = (Cn : ℚ) / 2 ^ L ∧ pc Cn ≤ 2 ∧
      (pc Cn ≤ 1 ∨ (Cn : ℚ) / 2 ^ L < 2) := by
  obtain ⟨hzF, hz0, hzns, hzle, -⟩ := kz hx hpos
  have hG := gapOf_pos x
  have hpc2 : pc 2 = 1 := by rw [show (2 : ℕ) = 2 ^ 1 by norm_num, pc_pow]
  rcases (show hmax (x + 2 * gapOf x) = hmax x + 1 ∨ hmax (x + 2 * gapOf x) = hmax x ∨
      hmax (x + 2 * gapOf x) + 1 ≤ hmax x by omega) with hA | hB | hC
  · -- `m(z) = e/2`: the chain of limits above `z`
    have hgz : gapOf (x + 2 * gapOf x) = gapOf x / 2 := gap_half hA
    obtain ⟨i, j, hij, -⟩ := chain_mem hzF hz0 hzns ha h1 (by rw [hgz]; linarith)
    refine ⟨2 ^ j + 1, i + j, ?_, ?_, ?_⟩
    · rw [hij, hgz]; push_cast; rw [pow_add]; field_simp; ring
    · have := pc_add (2 ^ j) 1; rw [pc_pow, pc_one] at this; exact this
    · rcases Nat.eq_zero_or_pos j with hj | hj
      · left; subst hj; rw [show 2 ^ 0 + 1 = 2 by norm_num, hpc2]
      · right
        have h2j : (2 : ℚ) ≤ 2 ^ j := by
          have : (2 : ℚ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
          simpa using this
        have hij2 : (2 : ℚ) ^ j ≤ 2 ^ (i + j) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith
  · -- `m(z) = e`: one run
    have hgz : gapOf (x + 2 * gapOf x) = gapOf x := gap_eq' hB
    obtain ⟨j, hj, -⟩ := run_mem hzF ha h1 (by rw [hgz]; linarith)
    refine ⟨2, j, ?_, by omega, Or.inl (by omega)⟩
    rw [hj, hgz]; push_cast; field_simp; ring
  · -- `m(z) ≥ 2e`: only `a = z`
    have hgz : 2 * gapOf x ≤ gapOf (x + 2 * gapOf x) := gap_two_le hC
    obtain ⟨j, hj, -⟩ := run_mem hzF ha h1 (by linarith)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      refine ⟨2, 0, ?_, by omega, Or.inl (by omega)⟩
      rw [hj]; field_simp; ring
    · exfalso
      have hj2 : (1 : ℚ) / 2 ^ j ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℚ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj0
        linarith
      have hg2 := gapOf_pos (x + 2 * gapOf x)
      nlinarith

/-! ### Theorem U0 with the frame-0 bottom -/

/-- THEOREM U0, every base: a HIGH split whose larger part `b` lies in the
window `W(x)` of the base itself, or at its closed bottom `x + 1 - 2m(x)`, has `h(b) ≤ h(r)`.
Only the induction hypothesis below `u` is assumed. -/
theorem upperU0 {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hbot : x + 1 - 2 * gapOf x ≤ b) : hmax b ≤ hmax r := by
  obtain ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS
  have hG := gapOf_pos x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hH : (1 : ℚ) / 2 ^ (hmax x + (m + 1)) = gapOf x / 2 ^ m := by
    rw [gapOf_eq, show hmax x + (m + 1) = (hmax x + 1) + m by ring, pow_add]; field_simp
  have hHm : gapOf x / 2 ^ m ≤ gapOf x := div_le_self hG.le (one_le_pow₀ (by norm_num))
  have hH0 : 0 < gapOf x / 2 ^ m := by positivity
  have hru : r < uOf x (m + 1) r := by unfold uOf; rw [hH]; linarith
  have hbu : b < uOf x (m + 1) r := by unfold uOf; rw [hH]; linarith
  rw [hH] at hrlo hsum hbw
  have hx0 : 0 < x := by
    by_contra hc
    have hx00 : x = 0 := le_antisymm (not_lt.mp hc) hx.nonneg
    rw [hx00, MonP.gapOf_zero] at hza
    rw [hx00] at hrhi
    linarith
  have hWr : InW x r := ⟨by linarith, hrhi⟩
  have hb1 : b < x + 1 := by linarith
  have hD0 : 0 < Edef x r := div_pos (by linarith) hG
  have hDm : Edef x r ≤ 1 / 2 ^ m := by
    unfold Edef; rw [div_le_iff₀ hG]
    have : 1 / 2 ^ m * gapOf x = gapOf x / 2 ^ m := by ring
    rw [this]; linarith
  have hm1 : (1 : ℚ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hPw : Pw (Edef x b) (Edef x r) := by
    rcases eq_or_lt_of_le hbot with hb2 | hb2
    · have hX : Edef x b = 2 := by unfold Edef; rw [← hb2]; field_simp; ring
      rw [hX]
      exact Pw_two (hDm.trans hm1)
    · have ha4 : a < x + 4 * gapOf x := by linarith
      obtain ⟨Cn, L, hCL, hpcC, hcase⟩ := u0_region hx hx0 ha hza ha4
      have hX0 : 0 < Edef x b := div_pos (by linarith) hG
      have hX2 : Edef x b < 2 := by unfold Edef; rw [div_lt_iff₀ hG]; linarith
      have hsum' : Edef x b + Cn / 2 ^ L = 2 + 1 / 2 ^ m + Edef x r := by
        have key : (x + 1 - b) + (x + 4 * gapOf x - a) =
            2 * gapOf x + gapOf x / 2 ^ m + (x + 1 - r) := by linarith
        rw [← hCL]; unfold Edef
        rw [← add_div, key]; field_simp
      intro i hi
      obtain ⟨hilt, hcnt⟩ := cnt_target m hD0 hDm i (by omega)
      have hmono : cnt (Edef x b) i ≤ cnt (Edef x b) (i - 1) := by
        have := cnt_succ (Edef x b) (i - 1)
        rw [show i - 1 + 1 = i by ring] at this; omega
      rcases hcase with h1 | h1
      · have := cnt_add_dyadic (Edef x b) hX0 Cn L i
        rw [hsum', hcnt] at this; omega
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, i = -(s : ℤ) := ⟨(-i).toNat, by omega⟩
        have h3 : 2 < Edef x b + Cn / 2 ^ L := by
          rw [hsum']; have : (0 : ℚ) < 1 / 2 ^ m := by positivity
          linarith
        have := cnt_merge (Edef x b) hX0 hX2 Cn L h1 h3 s
        rw [← hs, hsum', hcnt] at this; omega
  exact MonP.main hIH x hx b r hb hr hWr hb1 (Or.inr hbot) hbu hru hPw

/-- Frames 0 and 1 together: U0 (with the frame-0 bottom) and, at a successor base `x = s(p)`,
`p > 0`, the successor-only entry at frame 1 (`R2.succEntry1`, `j = 1`). -/
theorem upper_frame01 {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (h : x + 1 - 2 * gapOf x ≤ b ∨ ∃ p, IsFusible p ∧ 0 < p ∧ x = p + gapOf p ∧ IsBase r p ∧
      InW p b ∧ b ≤ x + 1 - 2 * gapOf x) : hmax b ≤ hmax r := by
  rcases h with h | ⟨p, hp, hp0, hxp, hbase, hW, hbx⟩
  · exact upperU0 hS hIH h
  · have := R2.succEntry1 x n r a b p hS hIH hp hp0 hxp hbase hW hbx
    omega

end FusibleNumber.UpperRange
