module
public import Fusible.FASuperset
public import Fusible.GapA2Words

@[expose] public section

namespace FusibleNumber

open FusibleNumber.GapA2  -- cnt, Pw: one owner, GapA2Words

/-- Raising the threshold by one halves the integer part. -/
theorem cc_succ (E : ℚ) (i : ℤ) :
    ⌈E / (2:ℚ) ^ (i + 1)⌉ - 1 = (⌈E / (2:ℚ) ^ i⌉ - 1) / 2 := by
  set x := E / (2:ℚ) ^ i with hx
  have e : E / (2:ℚ) ^ (i + 1) = x / 2 := by
    rw [hx, zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0)]; ring
  rw [e]
  set n := ⌈x⌉ - 1 with hn
  have h1 : (n : ℚ) < x := Int.lt_ceil.mp (by omega)
  have h2 : x ≤ (n : ℚ) + 1 := by
    have := Int.le_ceil x
    have e2 : (n : ℚ) + 1 = (⌈x⌉ : ℚ) := by rw [hn]; push_cast; ring
    rw [e2]; exact this
  have q1 : 2 * (n / 2) ≤ n := by omega
  have q2 : n ≤ 2 * (n / 2) + 1 := by omega
  have r1 : (2 : ℚ) * ((n / 2 : ℤ) : ℚ) ≤ n := by exact_mod_cast q1
  have r2 : (n : ℚ) ≤ 2 * ((n / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast q2
  have : ⌈x / 2⌉ = n / 2 + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    constructor <;> linarith
  omega

theorem cnt_succ (E : ℚ) (i : ℤ) :
    cnt E i = cnt E (i + 1) + (⌈E / (2:ℚ) ^ i⌉ - 1).toNat % 2 := by
  unfold cnt
  rw [cc_succ, pc_rec]
  have : ((⌈E / (2:ℚ) ^ i⌉ - 1) / 2).toNat = (⌈E / (2:ℚ) ^ i⌉ - 1).toNat / 2 := by omega
  rw [this]

theorem cnt_le_add (E : ℚ) (i : ℤ) (t : ℕ) : cnt E i ≤ cnt E (i + t) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := cnt_succ E (i + t)
    have e : i + ((t + 1 : ℕ) : ℤ) = i + t + 1 := by push_cast; ring
    rw [e]
    have : (⌈E / (2:ℚ) ^ (i + t)⌉ - 1).toNat % 2 ≤ 1 := by omega
    omega

theorem cnt_eq_zero (E : ℚ) (hE : E ≤ 1) (y : ℤ) (hy : 0 ≤ y) : cnt E y = 0 := by
  have hp : (1 : ℚ) ≤ 2 ^ y := one_le_zpow₀ (by norm_num) hy
  have h1 : E / (2:ℚ) ^ y ≤ ((1 : ℤ) : ℚ) := by
    rw [div_le_iff₀ (by linarith)]; push_cast; linarith
  have h2 : ⌈E / (2:ℚ) ^ y⌉ ≤ 1 := Int.ceil_le.mpr h1
  have : (⌈E / (2:ℚ) ^ y⌉ - 1).toNat = 0 := by omega
  simp [cnt, this, pc_zero]

/-- Splitting off an integer multiple of `2^M · 2^y` above a low part `L ∈ (0, 2^M · 2^y]`. -/
theorem cnt_split (H M : ℕ) (y : ℤ) (L : ℚ) (hL0 : 0 < L) (hL : L ≤ 2 ^ M * 2 ^ y) :
    cnt (H * (2 ^ M * 2 ^ y) + L) y = pc H + cnt L y := by
  unfold cnt
  have hy : (0:ℚ) < 2 ^ y := zpow_pos (by norm_num) y
  have e : (H * (2 ^ M * 2 ^ y) + L) / 2 ^ y = L / 2 ^ y + ((H * 2 ^ M : ℕ) : ℚ) := by
    push_cast; field_simp; ring
  rw [e, Int.ceil_add_natCast]
  have c0 : 0 < ⌈L / 2 ^ y⌉ := Int.ceil_pos.mpr (div_pos hL0 hy)
  have c1 : ⌈L / 2 ^ y⌉ ≤ ((2 ^ M : ℕ) : ℤ) := by
    rw [Int.ceil_le, div_le_iff₀ hy]; push_cast; linarith
  generalize hc : ⌈L / 2 ^ y⌉ = c at c0 c1 ⊢
  generalize hP : 2 ^ M = P at c1 ⊢
  have : c + ((H * P : ℕ) : ℤ) - 1 = ((P * H + (c - 1).toNat : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [this, Int.toNat_natCast, ← hP]
  apply pc_split
  rw [hP]; omega

theorem cnt_split1 (H : ℕ) (y : ℤ) (hy : y ≤ 0) (L : ℚ) (hL0 : 0 < L) (hL : L ≤ 1) :
    cnt (H + L) y = pc H + cnt L y := by
  have hM : (2:ℚ) ^ ((-y).toNat) * 2 ^ y = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    have : (((-y).toNat : ℕ) : ℤ) + y = 0 := by omega
    rw [this, zpow_zero]
  have := cnt_split H (-y).toNat y L hL0 (by rw [hM]; exact hL)
  rwa [hM, mul_one] at this

theorem cnt_split2 (H : ℕ) (y : ℤ) (hy : y ≤ 1) (L : ℚ) (hL0 : 0 < L) (hL : L ≤ 2) :
    cnt (H * 2 + L) y = pc H + cnt L y := by
  have hM : (2:ℚ) ^ ((1 - y).toNat) * 2 ^ y = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    have : (((1 - y).toNat : ℕ) : ℤ) + y = 1 := by omega
    rw [this, zpow_one]
  have := cnt_split H (1 - y).toNat y L hL0 (by rw [hM]; exact hL)
  rwa [hM] at this

theorem gc_counts (N : ℕ) (hN : 2 ≤ N) (hNe : Even N) (v w : ℚ) (hv : 0 < v) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hP : Pw ((N : ℚ) + v) ((N : ℚ) - 1 + w)) (j : ℕ) (hV : (2:ℚ) ^ (j + 1) - 2 < v) :
    ∀ i : ℤ, j + 2 ≤ cnt w i → cnt w i - j ≤ cnt (v - ((2:ℚ) ^ (j + 1) - 2)) (i + j) := by
  intro i hi
  obtain ⟨n, rfl⟩ := hNe
  -- the threshold lies at or below -(j+2)
  have hi1 : i + j + 2 ≤ 0 := by
    by_contra hc
    rcases le_or_gt 0 i with h0 | h0
    · have := cnt_eq_zero w hw1 i h0; omega
    · have h2 := cnt_le_add w i (-i).toNat
      have e : i + (((-i).toNat : ℕ) : ℤ) = 0 := by omega
      rw [e, cnt_eq_zero w hw1 0 le_rfl] at h2
      have : (-i).toNat ≤ j + 1 := by omega
      omega
  have h2 := cnt_le_add w i (j + 1)
  have e2 : i + ((j + 1 : ℕ) : ℤ) = i + j + 1 := by push_cast; ring
  rw [e2] at h2
  -- expansion of N - 1 + w below 1
  have hR : cnt (((n + n : ℕ) : ℚ) - 1 + w) (i + j + 1) = pc (n + n - 1) + cnt w (i + j + 1) := by
    rw [← cnt_split1 (n + n - 1) (i + j + 1) (by omega) w hw0 hw1]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hP' := hP (i + j + 1) (by rw [hR]; omega)
  rw [hR, show i + j + 1 - 1 = i + j by ring] at hP'
  -- split v = 2 h + L
  have hc1 : 0 < ⌈v / 2⌉ := Int.ceil_pos.mpr (by positivity)
  set h := (⌈v / 2⌉ - 1).toNat with hh
  have hhz : (h : ℤ) = ⌈v / 2⌉ - 1 := by omega
  have hhq : (h : ℚ) = (⌈v / 2⌉ : ℚ) - 1 := by exact_mod_cast hhz
  have l1 := Int.ceil_lt_add_one (v / 2)
  have l2 := Int.le_ceil (v / 2)
  have hL0 : 0 < v - 2 * h := by rw [hhq]; linarith
  have hL2 : v - 2 * h ≤ 2 := by rw [hhq]; linarith
  have hj : 2 ^ j ≤ h + 1 := by
    have hq : ((2 ^ j : ℕ) : ℚ) < ((h + 2 : ℕ) : ℚ) := by
      push_cast
      have : (2:ℚ) ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [hhq]; linarith
    have : 2 ^ j < h + 2 := by exact_mod_cast hq
    omega
  have hX : cnt (((n + n : ℕ) : ℚ) + v) (i + j) = pc (n + h) + cnt (v - 2 * h) (i + j) := by
    rw [← cnt_split2 (n + h) (i + j) (by omega) (v - 2 * h) hL0 hL2]
    congr 1; push_cast; ring
  have hVc : cnt (v - ((2:ℚ) ^ (j + 1) - 2)) (i + j)
      = pc (h + 1 - 2 ^ j) + cnt (v - 2 * h) (i + j) := by
    rw [← cnt_split2 (h + 1 - 2 ^ j) (i + j) (by omega) (v - 2 * h) hL0 hL2]
    congr 1
    rw [Nat.cast_sub hj]; push_cast; ring
  have hn1 : 1 ≤ n := by omega
  have hpc : pc (n + h) ≤ pc (n - 1) + 1 + pc (h + 1 - 2 ^ j) := by
    have e : n + h = (n - 1) + (2 ^ j + (h + 1 - 2 ^ j)) := by omega
    rw [e]
    have a1 := pc_add (n - 1) (2 ^ j + (h + 1 - 2 ^ j))
    have a2 := pc_add (2 ^ j) (h + 1 - 2 ^ j)
    rw [pc_pow] at a2
    omega
  have hN1 : pc (n + n - 1) = pc (n - 1) + 1 := by
    rw [pc_rec]
    have e1 : (n + n - 1) / 2 = n - 1 := by omega
    have e3 : (n + n - 1) % 2 = 1 := by omega
    rw [e1, e3]
  rw [hX] at hP'
  rw [hVc]
  omega

end FusibleNumber
