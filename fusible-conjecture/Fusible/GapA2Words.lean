module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.MulAntidiagonal
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# GAP-A2, part 1: binary-word counts (calculation 1)

Encoding: for a dyadic `E > 0` and `i : ℤ`,
`cnt E i = pc (⌈E / 2^i⌉ - 1)` is the number of entries `≥ 2^i` of the NON-terminating binary
expansion of `E`. The word test `P(X, R)` of is
`Pw X R := ∀ i, 0 < cnt R i → cnt R i + 1 ≤ cnt X (i - 1)`.
-/

namespace FusibleNumber.GapA2

/-- Number of binary 1-digits (same definition as lean/FASuperset.lean). -/
def pc (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

theorem pc_zero : pc 0 = 0 := by simp [pc]

theorem pc_rec (n : ℕ) : pc n = pc (n / 2) + n % 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pc]
  · unfold pc
    rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem pc_one : pc 1 = 1 := by
  rw [pc_rec]; simp [pc_zero]

theorem pc_split (M : ℕ) : ∀ q r : ℕ, r < 2 ^ M → pc (2 ^ M * q + r) = pc q + pc r := by
  induction M with
  | zero =>
    intro q r hr
    have : r = 0 := by simpa using hr
    subst this; simp [pc_zero]
  | succ M ih =>
    intro q r hr
    have e : 2 ^ (M + 1) * q = 2 * (2 ^ M * q) := by ring
    rw [e, pc_rec, pc_rec r]
    have h1 : (2 * (2 ^ M * q) + r) / 2 = 2 ^ M * q + r / 2 := by omega
    have h2 : (2 * (2 ^ M * q) + r) % 2 = r % 2 := by omega
    rw [h1, h2, ih q (r / 2) (by rw [pow_succ] at hr; omega)]
    omega

theorem pc_pow_sub_one (s : ℕ) : pc (2 ^ s - 1) = s := by
  induction s with
  | zero => simp [pc_zero]
  | succ s ih =>
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have e : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by rw [pow_succ]; omega
    rw [e, pc_rec]
    have h1 : (2 * (2 ^ s - 1) + 1) / 2 = 2 ^ s - 1 := by omega
    have h2 : (2 * (2 ^ s - 1) + 1) % 2 = 1 := by omega
    rw [h1, h2, ih]

theorem pc_half_le (n : ℕ) : pc (n / 2) ≤ pc n := by
  rw [pc_rec n]; omega

theorem pc_div_mono (n t : ℕ) : pc (n / 2 ^ (t + 1)) ≤ pc (n / 2 ^ t) := by
  have : n / 2 ^ (t + 1) = n / 2 ^ t / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [this]; exact pc_half_le _

/-- Two distinct powers above a remainder: `pc (2^α + 2^β + r) = 2 + pc r`. -/
theorem pc_two_pow_add (α β r : ℕ) (hab : β < α) (hr : r < 2 ^ β) :
    pc (2 ^ α + 2 ^ β + r) = 2 + pc r := by
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have e : 2 ^ (β + γ + 1) + 2 ^ β + r = 2 ^ β * (2 ^ 1 * 2 ^ γ + 1) + r := by ring
  have hg : pc (2 ^ γ) = 1 := by simpa [pc_one, pc_zero] using pc_split γ 1 0 (by positivity)
  rw [e, pc_split β _ r hr, pc_split 1 _ 1 (by norm_num), hg, pc_one]

/-- Threshold count of the non-terminating expansion. -/
noncomputable def cnt (E : ℚ) (i : ℤ) : ℕ := pc (⌈E / (2 : ℚ) ^ i⌉ - 1).toNat

/-- The word test P(X, R) in count form. -/
def Pw (X R : ℚ) : Prop := ∀ i : ℤ, 0 < cnt R i → cnt R i + 1 ≤ cnt X (i - 1)

theorem cnt_scale (E : ℚ) (L : ℕ) (i : ℤ) : cnt (E / 2 ^ L) i = cnt E (i + L) := by
  unfold cnt
  congr 3
  rw [zpow_add₀ (by norm_num), zpow_natCast, div_div, mul_comm]

theorem Pw_scale {X R : ℚ} (L : ℕ) (h : Pw X R) : Pw (X / 2 ^ L) (R / 2 ^ L) := by
  intro i hi
  rw [cnt_scale] at hi ⊢
  have := h (i + L) hi
  rw [cnt_scale]
  have e : i - 1 + (L : ℤ) = i + L - 1 := by ring
  rw [e]; exact this

theorem cnt_nat_nonneg (N : ℕ) (hN : 1 ≤ N) (s : ℕ) : cnt (N : ℚ) (s : ℤ) = pc ((N - 1) / 2 ^ s) := by
  unfold cnt
  congr 1
  set q := (N - 1) / 2 ^ s with hq
  have hpos : (0 : ℚ) < 2 ^ s := by positivity
  have h1 : q * 2 ^ s ≤ N - 1 := Nat.div_mul_le_self _ _
  have h2 : N - 1 < (q + 1) * 2 ^ s := by
    have := Nat.lt_div_mul_add (a := N - 1) (Nat.two_pow_pos s)
    rw [← hq] at this; nlinarith
  have hc : ⌈(N : ℚ) / (2 : ℚ) ^ (s : ℤ)⌉ = (q : ℤ) + 1 := by
    rw [zpow_natCast, Int.ceil_eq_iff]
    constructor
    · rw [lt_div_iff₀ hpos]
      have : (q : ℚ) * 2 ^ s < N := by
        have : q * 2 ^ s < N := by omega
        exact_mod_cast this
      push_cast; linarith
    · rw [div_le_iff₀ hpos]
      have : (N : ℚ) ≤ (q + 1) * 2 ^ s := by
        have : N ≤ (q + 1) * 2 ^ s := by omega
        exact_mod_cast this
      push_cast; linarith
  rw [hc]; simp

theorem cnt_nat_neg (N : ℕ) (hN : 1 ≤ N) (s : ℕ) : cnt (N : ℚ) (-(s : ℤ)) = pc (N - 1) + s := by
  unfold cnt
  have hc : ⌈(N : ℚ) / (2 : ℚ) ^ (-(s : ℤ))⌉ - 1 = ((2 ^ s * (N - 1) + (2 ^ s - 1) : ℕ) : ℤ) := by
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    have : (N : ℚ) * 2 ^ s = ((N * 2 ^ s : ℕ) : ℚ) := by push_cast; ring
    rw [this, Int.ceil_natCast]
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : N * 2 ^ s = 2 ^ s * (N - 1) + (2 ^ s - 1) + 1 := by
      obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [show 1 + N' - 1 = N' by omega, show (1 + N') * 2 ^ s = 2 ^ s * N' + 2 ^ s by ring]
      omega
    rw [this]; push_cast; ring
  rw [hc, Int.toNat_natCast, pc_split s _ _ (by have := Nat.one_le_two_pow (n := s); omega),
    pc_pow_sub_one]

/-- Calculation 1 in integer form. Unit ω; `D = 4·2^α ω`, `H = 4·2^β ω`, `d = 4 m ω`,
`β < α`, `1 ≤ m ≤ 2^β`; `ε = 2` is `S - τ` (τ = 2ω), `ε = 3` is `S - τ - τ/2`. -/
theorem calc1_nat (α β m ε : ℕ) (hab : β < α) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ β)
    (hε : ε = 2 ∨ ε = 3) :
    Pw ((4 * (2 ^ α + 2 ^ β + m) - ε : ℕ) : ℚ) ((4 * m : ℕ) : ℚ) := by
  obtain ⟨NX, hNX⟩ : ∃ NX, NX = 4 * (2 ^ α + 2 ^ β + m) - ε := ⟨_, rfl⟩
  rw [← hNX]
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ α + 2 ^ β + (m - 1) := ⟨_, rfl⟩
  have hpK : pc K = 2 + pc (m - 1) := hK ▸ pc_two_pow_add α β (m - 1) hab (by omega)
  have hND1 : 1 ≤ 4 * m := by omega
  have hNX1 : 1 ≤ NX := by omega
  -- NX - 1 = 4K + (1 or 0)
  have hNXK : NX - 1 = 4 * K + (3 - ε) := by omega
  have hpNX : pc K ≤ pc (NX - 1) := by
    rw [hNXK]
    have : 4 * K + (3 - ε) = 2 ^ 2 * K + (3 - ε) := by norm_num
    rw [this, pc_split 2 K _ (by omega)]; omega
  have hpND : pc (4 * m - 1) = pc (m - 1) + 2 := by
    have : 4 * m - 1 = 2 ^ 2 * (m - 1) + 3 := by omega
    rw [this, pc_split 2 _ 3 (by norm_num)]
    have : pc 3 = 2 := by rw [pc_rec]; norm_num [pc_rec 1, pc_one, pc_zero]
    omega
  intro i hi
  rcases Int.eq_nat_or_neg i with ⟨s, rfl | rfl⟩
  · rcases s with _ | _ | _ | t
    · -- i = 0
      have e : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      rw [e, cnt_nat_neg _ hNX1]
      have e0 : ((0 : ℕ) : ℤ) = -((0 : ℕ) : ℤ) := by norm_num
      rw [e0, cnt_nat_neg _ hND1]
      omega
    · -- i = 1
      have e : ((0 + 1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := by norm_num
      rw [e, cnt_nat_nonneg _ hNX1, cnt_nat_nonneg _ hND1]
      have : (4 * m - 1) / 2 ^ (0 + 1) = 2 * (m - 1) + 1 := by norm_num; omega
      rw [this, pc_rec (2 * (m - 1) + 1)]
      have h1 : (2 * (m - 1) + 1) / 2 = m - 1 := by omega
      have h2 : (2 * (m - 1) + 1) % 2 = 1 := by omega
      rw [h1, h2]; simp; omega
    · -- i = 2
      have e : ((0 + 1 + 1 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e, cnt_nat_nonneg _ hNX1, cnt_nat_nonneg _ hND1]
      have h1 : (4 * m - 1) / 2 ^ (0 + 1 + 1) = m - 1 := by norm_num; omega
      have h2 : (NX - 1) / 2 ^ 1 = 2 * K := by rw [hNXK]; norm_num; omega
      rw [h1, h2, pc_rec (2 * K)]
      have : 2 * K / 2 = K := by omega
      rw [this]; omega
    · -- i = t + 3
      have e : ((t + 1 + 1 + 1 : ℕ) : ℤ) - 1 = ((t + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [cnt_nat_nonneg _ hND1] at hi
      rw [e, cnt_nat_nonneg _ hNX1, cnt_nat_nonneg _ hND1]
      have h1 : (4 * m - 1) / 2 ^ (t + 1 + 1 + 1) = (m - 1) / 2 ^ (t + 1) := by
        rw [show 2 ^ (t + 1 + 1 + 1) = 4 * 2 ^ (t + 1) by ring, ← Nat.div_div_eq_div_mul,
          show (4 * m - 1) / 4 = m - 1 by omega]
      have h2 : (NX - 1) / 2 ^ (t + 2) = K / 2 ^ t := by
        rw [hNXK, show 2 ^ (t + 2) = 4 * 2 ^ t by ring, ← Nat.div_div_eq_div_mul,
          show (4 * K + (3 - ε)) / 4 = K by omega]
      rw [h1] at hi ⊢
      rw [h2]
      -- the count at 2^(t+1) is positive, so m - 1 ≥ 2^(t+1) and β ≥ t + 2
      have hpos : 0 < (m - 1) / 2 ^ (t + 1) := by
        rcases Nat.eq_zero_or_pos ((m - 1) / 2 ^ (t + 1)) with h | h
        · rw [h, pc_zero] at hi; omega
        · exact h
      have hge : 2 ^ (t + 1) ≤ m - 1 := by
        by_contra hc; push Not at hc
        rw [Nat.div_eq_of_lt hc] at hpos; omega
      have hβ : t + 2 ≤ β := by
        by_contra hc; push Not at hc
        have : 2 ^ β ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨β', rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ β by omega)
      obtain ⟨α', rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ α by omega)
      have hKd : K / 2 ^ t = 2 ^ α' + 2 ^ β' + (m - 1) / 2 ^ t := by
        rw [hK, pow_add, pow_add]
        rw [show 2 ^ t * 2 ^ α' + 2 ^ t * 2 ^ β' + (m - 1) = (m - 1) + (2 ^ α' + 2 ^ β') * 2 ^ t by ring]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]; ring
      rw [hKd, pc_two_pow_add α' β' _ (by omega)]
      · have := pc_div_mono (m - 1) t; omega
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)]
        have : 2 ^ (t + β') = 2 ^ β' * 2 ^ t := by rw [pow_add, mul_comm]
        omega
  · -- i = -s, s ≥ 0
    have e : -((s : ℕ) : ℤ) - 1 = -((s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, cnt_nat_neg _ hNX1, cnt_nat_neg _ hND1]
    omega

end FusibleNumber.GapA2
