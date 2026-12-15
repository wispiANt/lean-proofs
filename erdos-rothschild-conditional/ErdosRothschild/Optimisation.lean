module

public import Mathlib
public import ErdosRothschild.Defs

@[expose] public section

/-!
# The balanced optimisation behind Conjecture 1.14

`C x = x(x-1)/2` on ℤ, the box score `H`, the function `f(k, j, ℓ)` of Conjecture 1.14 (first
parameter `r = k - 1`) and its unique maximiser.
-/

namespace ErdosRothschild.Optimisation

open Finset

theorem C_succ (x : ℤ) : C (x + 1) = C x + x := by
  unfold C
  have : (x + 1) * (x + 1 - 1) = x * (x - 1) + x * 2 := by ring
  rw [this, Int.add_mul_ediv_right _ _ (by norm_num)]

theorem C_zero : C 0 = 0 := by decide
theorem C_one : C 1 = 0 := by decide
theorem C_neg_one : C (-1) = 1 := by decide

/-- The box score `H = 2^(-C(L) - Σ C(bᵢ)) (Σ 2^(-bᵢ))^L`. -/
def H (r L : ℕ) (b : Fin r → ℤ) : ℚ :=
  (2 : ℚ) ^ (-C L - ∑ i, C (b i)) * (∑ i, (2 : ℚ) ^ (-b i)) ^ L

theorem f_le {r j L : ℕ} (h : L ≤ j) :
    f r j L = (2 : ℚ) ^ (-C L) * ((r : ℚ) - ((j : ℚ) - L) / 2) ^ L := by
  unfold f; rw [if_pos h]

theorem f_ge {r j L : ℕ} (h : j ≤ L) :
    f r j L = (2 : ℚ) ^ ((j : ℤ) - C ((L : ℤ) + 1)) * ((r : ℚ) + L - j) ^ L := by
  unfold f
  split_ifs with h'
  · have e : L = j := le_antisymm h' h
    subst e
    rw [C_succ]
    congr 1
    · congr 1; ring
    · ring
  · rfl

theorem f_pos {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) (L : ℕ) : 0 < f r j L := by
  unfold f
  split_ifs with h
  · apply mul_pos (by positivity)
    apply pow_pos
    have : (j : ℚ) ≤ r := by exact_mod_cast hj
    have : (1 : ℚ) ≤ r := by exact_mod_cast hr
    have : (0 : ℚ) ≤ L := by positivity
    linarith
  · apply mul_pos (by positivity)
    apply pow_pos
    have : (j : ℚ) < L := by exact_mod_cast (not_le.mp h)
    have : (0 : ℚ) ≤ r := by positivity
    linarith

/-- The printed value at `j = r` coincides with `j = 0` (same residue class). -/
theorem f_r_eq_f_zero {r L : ℕ} (hL : L ≤ r) : f r r L = f r 0 L := by
  rw [f_le hL, f_ge (Nat.zero_le L), C_succ]
  simp only [Nat.cast_zero, zero_sub, sub_zero]
  rw [neg_add, zpow_add₀ two_ne_zero,
    zpow_neg (2 : ℚ) (L : ℤ), zpow_natCast,
    show (r : ℚ) - ((r : ℚ) - L) / 2 = ((r : ℚ) + L) / 2 by ring, div_pow]
  ring

/-! ## Consecutive ratios -/

/-- `T_L(x) = (x+1)^(L+1) / (2^(L+1) x^L)`. -/
def T (L : ℕ) (x : ℚ) : ℚ := (x + 1) ^ (L + 1) / (2 ^ (L + 1) * x ^ L)

/-- `x_L = 2r - j + L` if `L < j`, else `r - j + L`. -/
def xN (r j L : ℕ) : ℕ := if L < j then 2 * r + L - j else r + L - j

theorem xN_ge {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) (L : ℕ) : 2 ≤ xN r j L := by
  unfold xN; split_ifs <;> omega

theorem f_step {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) (L : ℕ) :
    f r j (L + 1) = f r j L * T L (xN r j L) := by
  unfold T
  by_cases hL : L + 1 ≤ j
  · have hx : ((xN r j L : ℕ) : ℚ) = 2 * r + L - j := by
      unfold xN; rw [if_pos (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hx, f_le hL, f_le (by omega : L ≤ j)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [C_succ, neg_add, zpow_add₀ two_ne_zero,
      zpow_neg (2 : ℚ) (L : ℤ), zpow_natCast]
    have hpos : (0 : ℚ) < 2 * r + L - j := by
      have : (j : ℚ) ≤ r := by exact_mod_cast hj
      have : (1 : ℚ) ≤ r := by exact_mod_cast hr
      have : (0 : ℚ) ≤ L := by positivity
      linarith
    generalize (2 : ℚ) ^ (-C (L : ℤ)) = c
    rw [show (r : ℚ) - ((j : ℚ) - (L + 1)) / 2 = (2 * r + L - j + 1) / 2 by ring,
      show (r : ℚ) - ((j : ℚ) - L) / 2 = (2 * r + L - j) / 2 by ring]
    generalize (2 * r + L - j : ℚ) = x at hpos ⊢
    have hx0 : x ≠ 0 := ne_of_gt hpos
    rw [div_pow, div_pow]
    field_simp
    try ring
  · have hjL : j ≤ L := by omega
    have hx : ((xN r j L : ℕ) : ℚ) = r + L - j := by
      unfold xN; rw [if_neg (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hx, f_ge (by omega : j ≤ L + 1), f_ge hjL]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [C_succ ((L : ℤ) + 1),
      show (j : ℤ) - (C ((L : ℤ) + 1) + ((L : ℤ) + 1)) = ((j : ℤ) - C ((L : ℤ) + 1)) + -((L + 1 : ℕ) : ℤ)
        by push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_neg (2 : ℚ) ((L + 1 : ℕ) : ℤ), zpow_natCast]
    have hpos : (0 : ℚ) < r + L - j := by
      have : (j : ℚ) ≤ L := by exact_mod_cast hjL
      have : (1 : ℚ) ≤ r := by exact_mod_cast hr
      linarith
    generalize (2 : ℚ) ^ ((j : ℤ) - C ((L : ℤ) + 1)) = c
    rw [show (r : ℚ) + (L + 1) - j = (r + L - j) + 1 by ring]
    generalize ((r : ℚ) + L - j) = x at hpos ⊢
    have hx0 : x ≠ 0 := ne_of_gt hpos
    field_simp
    try ring

theorem T_zero_gt {x : ℚ} (hx : 2 ≤ x) : 1 < T 0 x := by
  simp only [T, zero_add, pow_one, pow_zero, mul_one]
  rw [lt_div_iff₀ (by norm_num)]
  linarith

theorem T_one_gt {x : ℚ} (hx : 2 ≤ x) : 1 < T 1 x := by
  unfold T
  rw [lt_div_iff₀ (mul_pos (by positivity) (pow_pos (by linarith) _))]
  ring_nf
  nlinarith

theorem T_ne_one {L x : ℕ} (hL : 1 ≤ L) (hx : 2 ≤ x) : T L (x : ℚ) ≠ 1 := by
  intro h
  unfold T at h
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  rw [div_eq_one_iff_eq (mul_pos (by positivity) (pow_pos hx0 L)).ne'] at h
  have h' : (x + 1) ^ (L + 1) = 2 ^ (L + 1) * x ^ L := by exact_mod_cast h
  have hd : x ∣ (x + 1) ^ (L + 1) := by
    rw [h']; exact Dvd.dvd.mul_left (dvd_pow_self x (by omega)) _
  have hc1 : Nat.Coprime x (x + 1) := by
    first
    | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
    | simp [Nat.Coprime]
  have := Nat.Coprime.eq_one_of_dvd (hc1.pow_right (L + 1)) hd
  omega

/-- Within a branch the ratios decrease strictly. -/
theorem T_dec (L : ℕ) {x : ℚ} (hx : 2 ≤ x) : T (L + 1) (x + 1) < T L x := by
  unfold T
  have hx0 : 0 < x := by linarith
  rw [div_lt_div_iff₀ (mul_pos (by positivity) (pow_pos (by linarith) _))
    (mul_pos (by positivity) (pow_pos hx0 _))]
  have hA : (x * (x + 2)) ^ L ≤ ((x + 1) * (x + 1)) ^ L := by
    apply pow_le_pow_left₀ (by nlinarith); nlinarith
  rw [mul_pow, mul_pow] at hA
  have hB : (x + 2) ^ 2 < 2 * (x + 1) ^ 2 := by nlinarith
  have hP : 0 < (x + 1) ^ L * (x + 1) ^ L := by
    have := pow_pos (by linarith : (0 : ℚ) < x + 1) L; positivity
  have hK : (0 : ℚ) < 2 ^ (L + 1) := by positivity
  have key : (x + 2) ^ 2 * (x ^ L * (x + 2) ^ L) < 2 * (x + 1) ^ 2 * ((x + 1) ^ L * (x + 1) ^ L) :=
    calc (x + 2) ^ 2 * (x ^ L * (x + 2) ^ L) ≤ (x + 2) ^ 2 * ((x + 1) ^ L * (x + 1) ^ L) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ < 2 * (x + 1) ^ 2 * ((x + 1) ^ L * (x + 1) ^ L) := mul_lt_mul_of_pos_right hB hP
  have e1 : (x + 1 + 1) ^ (L + 1 + 1) * (2 ^ (L + 1) * x ^ L)
      = 2 ^ (L + 1) * ((x + 2) ^ 2 * (x ^ L * (x + 2) ^ L)) := by ring
  have e2 : (x + 1) ^ (L + 1) * (2 ^ (L + 1 + 1) * (x + 1) ^ (L + 1))
      = 2 ^ (L + 1) * (2 * (x + 1) ^ 2 * ((x + 1) ^ L * (x + 1) ^ L)) := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left key hK

/-- Bernoulli: `2^(j+1) (r+1)^(j+1) ≤ 2 (2r+1)^(j+1)` when `j < r`. -/
theorem bern {r j : ℕ} (hj : j + 1 ≤ r) :
    (2 : ℚ) ^ (j + 1) * ((r : ℚ) + 1) ^ (j + 1) ≤ 2 * (2 * r + 1) ^ (j + 1) := by
  have hpos : (0 : ℚ) < 2 * r + 2 := by positivity
  have hjr : (j : ℚ) + 1 ≤ r := by exact_mod_cast hj
  have ha : (-2 : ℚ) ≤ -(1 / (2 * r + 2)) := by
    have : 1 / (2 * (r : ℚ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  have hb := one_add_mul_le_pow ha (j + 1)
  have e : (1 : ℚ) + -(1 / (2 * r + 2)) = (2 * r + 1) / (2 * ((r : ℚ) + 1)) := by
    field_simp
    ring
  rw [e, div_pow, mul_pow] at hb
  have hcoef : (1 : ℚ) / 2 ≤ 1 + ((j + 1 : ℕ) : ℚ) * (-(1 / (2 * r + 2))) := by
    push_cast
    rw [show (1 : ℚ) + ((j : ℚ) + 1) * (-(1 / (2 * r + 2))) = (2 * r + 1 - j) / (2 * r + 2) by
      field_simp; ring]
    rw [le_div_iff₀ hpos]; linarith
  have h2 := le_trans hcoef hb
  rw [le_div_iff₀ (by positivity)] at h2
  linarith

/-- At the switch the actual argument `r` gives a smaller ratio than `2r`. -/
theorem T_switch {r j : ℕ} (hj : j + 1 ≤ r) : T j (r : ℚ) ≤ T j (2 * (r : ℚ)) := by
  unfold T
  have hr : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_div_iff₀ (mul_pos (by positivity) (pow_pos hr _))
    (mul_pos (by positivity) (pow_pos (by linarith) _))]
  have hb := bern hj
  rw [mul_pow]
  have hK : (0 : ℚ) ≤ 2 ^ (j + 1) * (r : ℚ) ^ j := by positivity
  have := mul_le_mul_of_nonneg_left hb hK
  have e1 : ((r : ℚ) + 1) ^ (j + 1) * (2 ^ (j + 1) * (2 ^ j * (r : ℚ) ^ j)) * 2
      = 2 ^ (j + 1) * (r : ℚ) ^ j * (2 ^ (j + 1) * ((r : ℚ) + 1) ^ (j + 1)) := by ring
  have e2 : (2 * (r : ℚ) + 1) ^ (j + 1) * (2 ^ (j + 1) * (r : ℚ) ^ j) * 2
      = 2 ^ (j + 1) * (r : ℚ) ^ j * (2 * (2 * r + 1) ^ (j + 1)) := by ring
  nlinarith

/-- A positive sequence whose ratios start above one, never equal one, and once below one stay
below one, has a unique strict maximiser in `[2, r]`. -/
theorem peak_of_ratios (a R : ℕ → ℚ) (r : ℕ) (hr : 2 ≤ r) (hpos : ∀ L, 0 < a L)
    (hstep : ∀ L, L < r → a (L + 1) = a L * R L) (h0 : 1 < R 0) (h1 : 1 < R 1)
    (hne : ∀ L, L < r → R L ≠ 1) (hdec : ∀ L, L + 1 < r → R L < 1 → R (L + 1) < 1) :
    ∃ Ls, 2 ≤ Ls ∧ Ls ≤ r ∧ ∀ L, L ≤ r → L ≠ Ls → a L < a Ls := by
  classical
  have hex : ∃ n, n = r ∨ (n < r ∧ R n < 1) := ⟨r, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ r := Nat.find_min' hex (Or.inl rfl)
  have hbelow : ∀ n, n < Nat.find hex → 1 < R n := by
    intro n hn
    have h := Nat.find_min hex hn
    push_neg at h
    have hnr : n < r := lt_of_lt_of_le hn hle
    rcases lt_or_eq_of_le (h.2 hnr) with h3 | h3
    · exact h3
    · exact absurd h3.symm (hne n hnr)
  have habove : ∀ n, Nat.find hex ≤ n → n < r → R n < 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro hnr
      rcases hspec with h | h
      · omega
      · exact h.2
    | succ m hm ih => intro hnr; exact hdec m hnr (ih (by omega))
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hc
    rcases hspec with h | h
    · omega
    · have : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
      rcases this with e | e <;> rw [e] at h <;> linarith [h.2]
  refine ⟨Nat.find hex, h2, hle, ?_⟩
  intro L hL hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have key : ∀ m, L + 1 ≤ m → m ≤ Nat.find hex → a L < a m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        rw [hstep L (by omega)]
        have := hbelow L hlt
        have := hpos L
        nlinarith
      | succ m hm ih =>
        intro hmL
        rw [hstep m (by omega)]
        have := hbelow m (by omega)
        have := hpos m
        have := ih (by omega)
        nlinarith
    exact key _ (by omega) le_rfl
  · have key : ∀ m, Nat.find hex + 1 ≤ m → m ≤ r → a m < a (Nat.find hex) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro h
        rw [hstep _ (by omega)]
        have := habove _ le_rfl (by omega)
        have := hpos (Nat.find hex)
        nlinarith
      | succ m hm ih =>
        intro h
        rw [hstep m (by omega)]
        have := habove m (by omega) (by omega)
        have := hpos m
        have := ih (by omega)
        nlinarith
    exact key L (by omega) hL

/-- The consecutive ratios of `f` decrease past any ratio below one. -/
theorem ratio_dec {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) (L : ℕ) (hL : L + 1 < r)
    (h : T L (xN r j L) < 1) : T (L + 1) (xN r j (L + 1)) < 1 := by
  refine lt_trans ?_ h
  have hx2 : (2 : ℚ) ≤ (xN r j L : ℚ) := by exact_mod_cast xN_ge hr hj L
  rcases lt_trichotomy (L + 1) j with h1 | h1 | h1
  · have e : xN r j (L + 1) = xN r j L + 1 := by
      unfold xN; rw [if_pos h1, if_pos (by omega)]; omega
    rw [e]; push_cast; exact T_dec L hx2
  · have e1 : xN r j L + 1 = 2 * r := by unfold xN; rw [if_pos (by omega)]; omega
    have e2 : xN r j (L + 1) = r := by unfold xN; rw [if_neg (by omega)]; omega
    have e3 : (2 * (r : ℚ)) = (xN r j L : ℚ) + 1 := by
      have : ((xN r j L + 1 : ℕ) : ℚ) = ((2 * r : ℕ) : ℚ) := by rw [e1]
      push_cast at this; linarith
    rw [e2]
    calc T (L + 1) (r : ℚ) ≤ T (L + 1) (2 * (r : ℚ)) := T_switch (by omega)
      _ = T (L + 1) ((xN r j L : ℚ) + 1) := by rw [e3]
      _ < T L (xN r j L) := T_dec L hx2
  · have e : xN r j (L + 1) = xN r j L + 1 := by
      unfold xN; rw [if_neg (by omega), if_neg (by omega)]; omega
    rw [e]; push_cast; exact T_dec L hx2

/-- **Balanced maximiser for `0 ≤ j < r`.** -/
theorem f_peak_lt {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    ∃ Ls, 2 ≤ Ls ∧ Ls ≤ r ∧ ∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls := by
  have hx : ∀ L, (2 : ℚ) ≤ (xN r j L : ℚ) := fun L => by exact_mod_cast xN_ge hr hj L
  refine peak_of_ratios (f r j) (fun L => T L (xN r j L)) r hr (f_pos (by omega) hj.le)
    (fun L _ => f_step (by omega) hj.le L) (T_zero_gt (hx 0)) (T_one_gt (hx 1)) ?_
    (fun L hL h => ratio_dec hr hj L hL h)
  intro L _
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; exact ne_of_gt (T_zero_gt (hx 0))
  · exact T_ne_one h (xN_ge hr hj L)

/-- **Balanced maximiser for `0 ≤ j ≤ r`**, including the printed `j = r`. -/
theorem f_peak {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) :
    ∃ Ls, 2 ≤ Ls ∧ Ls ≤ r ∧ ∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls := by
  rcases lt_or_eq_of_le hj with h | h
  · exact f_peak_lt hr h
  · subst h
    obtain ⟨Ls, h2, hle, hmax⟩ := f_peak_lt (j := 0) hr (by omega)
    refine ⟨Ls, h2, hle, fun L hL hne => ?_⟩
    rw [f_r_eq_f_zero hL, f_r_eq_f_zero hle]
    exact hmax L hL hne

/-! ## The balanced witness -/

/-- For `j, L ≤ r`, a balanced tuple of length `r` with sum `j - L` and nonzero entries first. -/
def bal (r j L : ℕ) : Fin r → ℤ := fun i =>
  if L ≤ j then (if (i : ℕ) < j - L then 1 else 0) else (if (i : ℕ) < L - j then -1 else 0)

theorem sum_ind {β : Type*} [AddCommMonoid β] (r m : ℕ) (hm : m ≤ r) (a c : β) :
    ∑ i : Fin r, (if (i : ℕ) < m then a else c) = m • a + (r - m) • c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then a else c) r]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add,
    Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i _ => if_neg (by omega : ¬ (m + i < m)))]
  simp

/-- The balanced tuple scores exactly `f`. -/
theorem H_bal {r j L : ℕ} (hj : j ≤ r) (hL : L ≤ r) : H r L (bal r j L) = f r j L := by
  unfold H
  by_cases h : L ≤ j
  · have s1 : ∑ i : Fin r, (2 : ℚ) ^ (-bal r j L i)
        = ∑ i : Fin r, (if (i : ℕ) < j - L then (2 : ℚ) ^ (-(1 : ℤ)) else (2 : ℚ) ^ (-(0 : ℤ))) := by
      apply Finset.sum_congr rfl; intro i _; simp only [bal, if_pos h]; split_ifs <;> rfl
    have s2 : ∑ i : Fin r, C (bal r j L i)
        = ∑ i : Fin r, (if (i : ℕ) < j - L then C 1 else C 0) := by
      apply Finset.sum_congr rfl; intro i _; simp only [bal, if_pos h]; split_ifs <;> rfl
    rw [s1, s2, sum_ind r _ (by omega), sum_ind r _ (by omega), f_le h, C_one, C_zero]
    simp only [smul_zero, add_zero, sub_zero, nsmul_eq_mul, Nat.cast_sub (by omega : j - L ≤ r),
      Nat.cast_sub h]
    congr 1
    rw [zpow_neg, zpow_one, neg_zero, zpow_zero]
    ring
  · have hjL : j ≤ L := by omega
    have s1 : ∑ i : Fin r, (2 : ℚ) ^ (-bal r j L i)
        = ∑ i : Fin r, (if (i : ℕ) < L - j then (2 : ℚ) ^ (-(-1 : ℤ)) else (2 : ℚ) ^ (-(0 : ℤ))) := by
      apply Finset.sum_congr rfl; intro i _; simp only [bal, if_neg h]; split_ifs <;> rfl
    have s2 : ∑ i : Fin r, C (bal r j L i)
        = ∑ i : Fin r, (if (i : ℕ) < L - j then C (-1) else C 0) := by
      apply Finset.sum_congr rfl; intro i _; simp only [bal, if_neg h]; split_ifs <;> rfl
    rw [s1, s2, sum_ind r _ (by omega), sum_ind r _ (by omega), f_ge hjL, C_neg_one, C_zero]
    simp only [smul_zero, add_zero, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : L - j ≤ r),
      Nat.cast_sub hjL, neg_neg, neg_zero, zpow_zero, zpow_one]
    congr 1
    · congr 1
      rw [C_succ]
      push_cast
      ring
    · congr 1
      ring

end ErdosRothschild.Optimisation
