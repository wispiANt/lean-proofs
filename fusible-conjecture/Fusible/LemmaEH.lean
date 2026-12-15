module
public import Fusible.FASuperset

@[expose] public section

namespace FusibleNumber

open FusibleNumber.GapA2  -- pc and its lemmas: one owner, GapA2Words (pc_pow_sub_one = 2^n-1 has n ones)

/-! # Lemma E and Lemma H

For `x < 2` write `d = 2 - x = N / 2^K`. With `ℓ(d) = K - log₂ N`, the set
`D = {d : pc(d) ≤ ℓ(d) + 2}` is `pc N + log₂ N ≤ K + 2`, i.e. `fv N ≤ K + 2` (`fv` from FASuperset;
the condition does not depend on the scale `K`, by `fv_two_mul`).

* `lemmaE`: `F ∩ [0,2) = {2 - d : d ∈ D}` (⊆ is `fa_good`; ⊇ is `e_sup`, induction on the scale).
* `lemmaH`, `lemmaH_pow`, `hmax_zero`: exact heights below 2, with `d = N / 2^K`, `N` odd
  (so the lowest digit is `ν(d) = K`). -/

/-! ## Digit helpers -/

theorem pc_odd_pred {N : ℕ} (hN : N % 2 = 1) : pc (N - 1) + 1 = pc N := by
  rw [pc_rec N, pc_rec (N - 1), hN]
  have h1 : (N - 1) / 2 = N / 2 := by omega
  have h2 : (N - 1) % 2 = 0 := by omega
  rw [h1, h2]

theorem pc_pow_mul (j N : ℕ) : pc (2 ^ j * N) = pc N := by
  have := pc_split j N 0 (by positivity)
  simpa [pc_zero] using this

theorem log_pow_mul (j N : ℕ) (hN : 0 < N) : Nat.log 2 (2 ^ j * N) = j + Nat.log 2 N := by
  have := fv_pow_mul N hN j
  unfold fv at this
  rw [pc_pow_mul] at this
  omega

/-- Subtracting `0 < r ≤ 2^a` from `2^(a+n) N` (`N` odd): the lowest digit `2^(a+n)` of `2^(a+n) N`
is spread over the `n` places below it, plus the digits of `2^a - r`. -/
theorem pc_sub_core (N a n r : ℕ) (hN : N % 2 = 1) (hr0 : 0 < r) (hr : r ≤ 2 ^ a) :
    pc (2 ^ (a + n) * N - r) + 1 = pc N + n + pc (2 ^ a - r) := by
  set Q := N / 2 with hQ
  have hNQ : N = 2 * Q + 1 := by omega
  have hA : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e0 : 2 ^ (a + n) = 2 ^ a * 2 ^ n := pow_add 2 a n
  have e1 : 2 ^ (a + n + 1) = 2 * (2 ^ a * 2 ^ n) := by rw [pow_succ, e0]; ring
  generalize hX : 2 ^ a * 2 ^ n = X at e0 e1
  have hAX : 2 ^ a ≤ X := by rw [← hX]; exact Nat.le_mul_of_pos_right _ hP
  have e2 : 2 ^ a * (2 ^ n - 1) = X - 2 ^ a := by rw [Nat.mul_sub_one, hX]
  have e3 : 2 ^ (a + n) * N = 2 * (X * Q) + X := by rw [e0, hNQ]; ring
  have hsplit := pc_split (a + n + 1) Q (2 ^ a * (2 ^ n - 1) + (2 ^ a - r)) (by rw [e1, e2]; omega)
  have hsplit2 := pc_split a (2 ^ n - 1) (2 ^ a - r) (by omega)
  rw [pc_pow_sub_one] at hsplit2
  have e4 : 2 ^ (a + n + 1) * Q + (2 ^ a * (2 ^ n - 1) + (2 ^ a - r)) = 2 ^ (a + n) * N - r := by
    rw [e1, e2, e3]
    have : 2 * X * Q = 2 * (X * Q) := by ring
    rw [mul_assoc] at this ⊢
    omega
  rw [e4] at hsplit
  have hpN : pc N = pc Q + 1 := by rw [pc_rec N, ← hQ]; omega
  omega

/-! ## Lemma E, ⊇ -/

theorem isFusible_one : IsFusible 1 := by simpa using add_one IsFusible.zero

/-- Every `d = N / 2^K ∈ (0, 2]` with `pc + log₂ ≤ K + 2` gives a fusible `2 - d`. -/
theorem e_sup : ∀ K N : ℕ, 0 < N → N ≤ 2 ^ (K + 1) → fv N ≤ K + 2 →
    IsFusible (2 - (N : ℚ) / 2 ^ K) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro N hN0 hN2 hf
  rcases Nat.lt_or_ge N (2 ^ K) with hlt | hge
  · -- d < 1, so K ≥ 1
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := by
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h; simp at hlt; omega
      · exact ⟨K - 1, by omega⟩
    have hq : (0 : ℚ) < 2 ^ K' := by positivity
    have hq1 : (1 : ℚ) ≤ 2 ^ K' := one_le_pow₀ (by norm_num)
    have hp : (2 : ℚ) ^ (K' + 1) = 2 * 2 ^ K' := by ring
    have hpn : 2 ^ (K' + 1) = 2 * 2 ^ K' := by ring
    rcases Nat.mod_two_eq_zero_or_one N with hev | hod
    · -- N even: the same d at scale K'
      obtain ⟨N', rfl⟩ : ∃ N', N = 2 * N' := ⟨N / 2, by omega⟩
      have hf' : fv N' ≤ K' + 2 := by rw [fv_two_mul N' (by omega)] at hf; omega
      have := ih K' (by omega) N' (by omega) (by rw [hpn] at hlt; omega) hf'
      convert this using 2
      push_cast; rw [hp]; field_simp
    · rcases Nat.lt_or_ge N 3 with h1 | h3
      · -- d = 2^-(K'+1) = (1 + 2^-K' - 1)/2 with a = 1, b = 2 - 2^-K'
        have : N = 1 := by omega
        subst this
        have hb := ih K' (by omega) 1 (by norm_num) Nat.one_le_two_pow (by rw [fv_one]; omega)
        have hu1 : (1 : ℚ) / 2 ^ K' ≤ 1 := by rw [div_le_one hq]; exact hq1
        have hu0 : (0 : ℚ) < 1 / 2 ^ K' := by positivity
        have hab : |1 - (2 - ((1 : ℕ) : ℚ) / 2 ^ K')| < 1 := by
          rw [Nat.cast_one, abs_lt]; constructor <;> linarith
        have hfu := IsFusible.fuse 1 _ isFusible_one hb hab
        convert hfu using 1
        push_cast; rw [hp]; field_simp; ring
      · -- N odd ≥ 3: a = 1 - 2^-K', b = 2 - (N - 1)/2^K'
        have ha : IsFusible (1 - 1 / 2 ^ K') := one_sub
        have hfN1 : fv (N - 1) ≤ K' + 2 := by
          have h1 := pc_odd_pred hod
          have h2 := Nat.log_mono_right (b := 2) (show N - 1 ≤ N by omega)
          unfold fv at hf ⊢; omega
        have hb := ih K' (by omega) (N - 1) (by omega) (by rw [hpn] at hlt ⊢; omega) hfN1
        have hc : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc] at hb
        have hN3 : (3 : ℚ) ≤ N := by exact_mod_cast h3
        have hNq : (N : ℚ) < 2 * 2 ^ K' := by
          have : N < 2 * 2 ^ K' := by rw [hpn] at hlt; exact hlt
          exact_mod_cast this
        have e : (1 - 1 / 2 ^ K') - (2 - ((N : ℚ) - 1) / 2 ^ K') = ((N : ℚ) - 2) / 2 ^ K' - 1 := by
          field_simp; ring
        have i1 : (0 : ℚ) < ((N : ℚ) - 2) / 2 ^ K' := div_pos (by linarith) hq
        have i2 : ((N : ℚ) - 2) / 2 ^ K' < 2 := by rw [div_lt_iff₀ hq]; linarith
        have hab : |(1 - 1 / 2 ^ K') - (2 - ((N : ℚ) - 1) / 2 ^ K')| < 1 := by
          rw [e, abs_lt]; constructor <;> linarith
        have hfu := IsFusible.fuse _ _ ha hb hab
        convert hfu using 1
        rw [hp]; field_simp; ring
  · rcases Nat.lt_or_ge N (2 ^ (K + 1)) with h2 | h2
    · -- 1 ≤ d < 2: pc N ≤ 2
      have hlog : Nat.log 2 N = K := log_eq K N hge (by rw [pow_succ] at h2; omega)
      have sN : pc N = pc 1 + pc (N - 2 ^ K) := by
        have := pc_split K 1 (N - 2 ^ K) (by rw [pow_succ] at h2; omega)
        rw [show 2 ^ K * 1 + (N - 2 ^ K) = N by omega] at this; exact this
      rw [pc_one] at sN
      have hr : pc (N - 2 ^ K) ≤ 1 := by unfold fv at hf; omega
      rcases pc_le_one _ hr with h0 | ⟨i, hi⟩
      · have hN : N = 2 ^ K := by omega
        subst hN
        convert isFusible_one using 1
        push_cast; field_simp; ring
      · have hiK : i < K := by
          by_contra hc
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show K ≤ i by omega)
          rw [pow_succ] at h2; omega
        have hN : N = 2 ^ K + 2 ^ i := by omega
        subst hN
        have e : (2 : ℚ) ^ K = 2 ^ i * 2 ^ (K - i) := by rw [← pow_add]; congr 1; omega
        convert (one_sub (n := K - i)) using 1
        push_cast; rw [e]; field_simp; ring
    · -- d = 2, x = 0
      have hN : N = 2 ^ (K + 1) := by omega
      subst hN
      convert IsFusible.zero using 1
      push_cast; rw [pow_succ]; field_simp; ring

/-! ## Lemma E -/

/-- **Lemma E.** For `x < 2`: `x` is fusible iff `x ≥ 0` and `d = 2 - x = N / 2^K` with
`pc(d) ≤ ℓ(d) + 2`, where `pc(d) = pc N` and `ℓ(d) = K - log₂ N`. -/
theorem lemmaE {x : ℚ} (hx : x < 2) :
    IsFusible x ↔ 0 ≤ x ∧ ∃ K N : ℕ, 0 < N ∧ 2 - x = (N : ℚ) / 2 ^ K ∧
      ((pc N : ℕ) : ℤ) ≤ (K : ℤ) - (Nat.log 2 N : ℤ) + 2 := by
  constructor
  · intro h
    refine ⟨nonneg h, ?_⟩
    obtain ⟨k, hk⟩ := rep_two_sub h hx
    obtain ⟨n, hn0, hn⟩ := hk k le_rfl
    have hrep : 2 - x = (n : ℚ) / 2 ^ k := by rw [hn]; field_simp
    refine ⟨k, n, hn0, hrep, ?_⟩
    have := fa_good h hx k n hn0 hrep
    unfold fv at this; omega
  · rintro ⟨h0, K, N, hN, hrep, hpc⟩
    have hfv : fv N ≤ K + 2 := by unfold fv; omega
    have hN2 : N ≤ 2 ^ (K + 1) := by
      have hq : (0 : ℚ) < 2 ^ K := by positivity
      have e : (N : ℚ) = (2 - x) * 2 ^ K := by rw [hrep]; field_simp
      have : (N : ℚ) ≤ 2 ^ (K + 1) := by rw [e, pow_succ]; nlinarith
      exact_mod_cast this
    have := e_sup K N hN hN2 hfv
    rwa [← hrep, sub_sub_cancel] at this

/-- Lemma E with the numerator form of `D` (`fv N = pc N + log₂ N ≤ K + 2`). -/
theorem lemmaE_fv {x : ℚ} (hx : x < 2) :
    IsFusible x ↔ 0 ≤ x ∧ ∃ K N : ℕ, 0 < N ∧ 2 - x = (N : ℚ) / 2 ^ K ∧ fv N ≤ K + 2 := by
  rw [lemmaE hx]
  constructor
  · rintro ⟨h0, K, N, hN, hr, hp⟩; exact ⟨h0, K, N, hN, hr, by unfold fv; omega⟩
  · rintro ⟨h0, K, N, hN, hr, hp⟩; exact ⟨h0, K, N, hN, hr, by unfold fv at hp; omega⟩

/-! ## Lemma H -/

/-- The height from the successor (ENX 2.12: `s(x) = x + 2^-(h(x)+1)`). -/
theorem hmax_of_succ {x : ℚ} (hx : IsFusible x) (L : ℕ) (hs : IsFusible (x + 1 / 2 ^ L))
    (hgap : ∀ w, IsFusible w → ¬ (x < w ∧ w < x + 1 / 2 ^ L)) : hmax x + 1 = L := by
  have hpos : (0 : ℚ) < 1 / 2 ^ L := by positivity
  have e := succ_unique hx hs (by linarith) hgap
  have e1 : (1 : ℚ) / 2 ^ L = 1 / 2 ^ (hmax x + 1) := by linarith
  rw [one_div, one_div, inv_inj] at e1
  exact ((pow_right_inj₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)).mp e1).symm

/-- No fusible point in `(x, x + 2^-L)` when every numerator in the matching window at every
scale `M ≥ L` has `fv` above `M + 2` (Lemma E, ⊆). -/
theorem gap_of_comb {x : ℚ} (K N L : ℕ) (hKL : K ≤ L) (hrep : 2 - x = (N : ℚ) / 2 ^ K)
    (hd : (1 : ℚ) / 2 ^ L ≤ 2 - x)
    (hcomb : ∀ M N', L ≤ M → 2 ^ (M - K) * N < N' + 2 ^ (M - L) → N' < 2 ^ (M - K) * N →
      M + 3 ≤ fv N') :
    ∀ w, IsFusible w → ¬ (x < w ∧ w < x + 1 / 2 ^ L) := by
  rintro w hw ⟨h1, h2⟩
  have hw2 : w < 2 := by linarith
  obtain ⟨k, hk⟩ := rep_two_sub hw hw2
  obtain ⟨n, hn0, hn⟩ := hk (k + L) (by omega)
  have hf := fa_good hw hw2 (k + L) n hn0 (by rw [hn]; field_simp)
  have hP : (0 : ℚ) < 2 ^ (k + L) := by positivity
  have eK : (2 : ℚ) ^ (k + L) = 2 ^ K * 2 ^ (k + L - K) := by rw [← pow_add]; congr 1; omega
  have eL : (2 : ℚ) ^ (k + L) = 2 ^ L * 2 ^ (k + L - L) := by rw [← pow_add]; congr 1; omega
  have hx' : (2 : ℚ) ^ (k + L - K) * N = (2 - x) * 2 ^ (k + L) := by rw [hrep, eK]; field_simp
  have hL' : (2 : ℚ) ^ (k + L - L) = 1 / 2 ^ L * 2 ^ (k + L) := by rw [eL]; field_simp
  have k1 : (2 - x) * 2 ^ (k + L) < ((2 - w) + 1 / 2 ^ L) * 2 ^ (k + L) :=
    mul_lt_mul_of_pos_right (by linarith) hP
  have k2 : (2 - w) * 2 ^ (k + L) < (2 - x) * 2 ^ (k + L) :=
    mul_lt_mul_of_pos_right (by linarith) hP
  have hA : 2 ^ (k + L - K) * N < n + 2 ^ (k + L - L) := by
    have : (2 : ℚ) ^ (k + L - K) * N < n + 2 ^ (k + L - L) := by
      rw [hx', hn, hL']; linarith
    exact_mod_cast this
  have hB : n < 2 ^ (k + L - K) * N := by
    have : (n : ℚ) < 2 ^ (k + L - K) * N := by rw [hx', hn]; linarith
    exact_mod_cast this
  have := hcomb (k + L) n (by omega) hA hB
  omega

/-- Successor point `x + 2^-L` is fusible when its numerator `2^n N - 1` lies in `D`. -/
theorem succ_of_comb {x : ℚ} (K N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hN2 : N ≤ 2 ^ (K + 1))
    (hrep : 2 - x = (N : ℚ) / 2 ^ K) (hf : fv (2 ^ n * N - 1) ≤ K + n + 2) :
    IsFusible (x + 1 / 2 ^ (K + n)) := by
  have h2n : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1 : 2 ≤ 2 ^ n * N := by
    have := Nat.mul_le_mul h2n hN
    simpa using this
  have hle : 2 ^ n * N - 1 ≤ 2 ^ (K + n + 1) := by
    have : 2 ^ (K + n + 1) = 2 ^ n * 2 ^ (K + 1) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have := Nat.mul_le_mul_left (2 ^ n) hN2
    omega
  have := e_sup (K + n) (2 ^ n * N - 1) (by omega) hle hf
  convert this using 1
  have hx : x = 2 - (N : ℚ) / 2 ^ K := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ n * N), hx, pow_add]; push_cast; field_simp; ring

/-- The window combinatorics: numerators just below `2^c N` (`N` odd, `c = a + n`) carry the
spread-out lowest digit. -/
theorem window_pc (N a n N' : ℕ) (hN : N % 2 = 1)
    (hlo : 2 ^ (a + n) * N < N' + 2 ^ a) (hhi : N' < 2 ^ (a + n) * N) :
    pc N + n + 1 ≤ pc N' + 1 := by
  set r := 2 ^ (a + n) * N - N' with hr
  have hr0 : 0 < r := by omega
  have hra : r < 2 ^ a := by omega
  have := pc_sub_core N a n r hN hr0 hra.le
  have hpos := pc_pos (2 ^ a - r) (by omega)
  rw [show 2 ^ (a + n) * N - r = N' by omega] at this
  omega

/-- **Lemma H, k ≥ 1.** `x ∈ F`, `2 - x = N / 2^K` with `N ≥ 3` odd (so `ν(d) = K`,
`ℓ(d) = K - log₂ N`, `pc(d) = pc N ≥ 2`): `h(x) = ν + ℓ + 2 - pc`, i.e. `h + pc N + log₂ N = 2K + 2`. -/
theorem lemmaH {x : ℚ} (hx : IsFusible x) (K N : ℕ) (hodd : N % 2 = 1) (h3 : 3 ≤ N)
    (hrep : 2 - x = (N : ℚ) / 2 ^ K) : hmax x + pc N + Nat.log 2 N = 2 * K + 2 := by
  have hx2 : x < 2 := by
    have : (0 : ℚ) < (N : ℚ) / 2 ^ K := by positivity
    linarith
  obtain ⟨-, K0, N0, hN0, hrep0, hf0⟩ := (lemmaE_fv hx2).mp hx
  -- fv N ≤ K + 2 (scale change from K0 to K)
  have hfN : fv N ≤ K + 2 := by
    have e : (N : ℚ) / 2 ^ K = N0 / 2 ^ K0 := by rw [← hrep, ← hrep0]
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    have e3 : 2 ^ K0 * N = 2 ^ K * N0 := by
      have : (N : ℚ) * 2 ^ K0 = N0 * 2 ^ K := e
      have h' : N * 2 ^ K0 = N0 * 2 ^ K := by exact_mod_cast this
      rw [mul_comm, h', mul_comm]
    have f1 := fv_pow_mul N (by omega) K0
    have f2 := fv_pow_mul N0 hN0 K
    rw [e3] at f1
    omega
  have hN2 : N ≤ 2 ^ (K + 1) := by
    have h0 := nonneg hx
    have hq : (0 : ℚ) < 2 ^ K := by positivity
    have e : (N : ℚ) = (2 - x) * 2 ^ K := by rw [hrep]; field_simp
    have : (N : ℚ) ≤ 2 ^ (K + 1) := by rw [e, pow_succ]; nlinarith
    exact_mod_cast this
  -- 2^log N ≤ N - 1 (N odd, not a power of 2)
  have hlogpos : 0 < Nat.log 2 N := Nat.log_pos (by norm_num) (by omega)
  have hpl : 2 ^ Nat.log 2 N ≤ N - 1 := by
    have h1 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have h2 : 2 ^ Nat.log 2 N % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 N = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlogpos).symm⟩
      rw [hj, pow_succ]; omega
    omega
  set n := K + 3 - fv N with hn
  have hn1 : 1 ≤ n := by omega
  -- successor point
  have hs : IsFusible (x + 1 / 2 ^ (K + n)) := by
    apply succ_of_comb K N n (by omega) hn1 hN2 hrep
    have hp := pc_sub_core N 0 n 1 hodd (by norm_num) (by norm_num)
    rw [zero_add, pow_zero, Nat.sub_self, pc_zero] at hp
    have hl := Nat.log_mono_right (b := 2) (show 2 ^ n * N - 1 ≤ 2 ^ n * N by omega)
    rw [log_pow_mul n N (by omega)] at hl
    unfold fv at hn ⊢; omega
  -- gap
  have hd : (1 : ℚ) / 2 ^ (K + n) ≤ 2 - x := by
    rw [hrep, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hq : (0 : ℚ) < 2 ^ K := by positivity
    have h3 : (1 : ℚ) ≤ N * 2 ^ n := one_le_mul_of_one_le_of_one_le h2 h1
    calc (1 : ℚ) * 2 ^ K ≤ (N * 2 ^ n) * 2 ^ K := mul_le_mul_of_nonneg_right h3 hq.le
      _ = N * (2 ^ K * 2 ^ n) := by ring
  have hg := gap_of_comb K N (K + n) (by omega) hrep hd (by
    intro M N' hM hlo hhi
    have ec : M - K = (M - (K + n)) + n := by omega
    rw [ec] at hlo hhi
    have hpc := window_pc N (M - (K + n)) n N' hodd hlo hhi
    -- log N' ≥ (M - K) + log N
    have hlog : M - K + Nat.log 2 N ≤ Nat.log 2 N' := by
      apply Nat.le_log_of_pow_le (by norm_num)
      rw [pow_add]
      have ha : 2 ^ (M - (K + n)) ≤ 2 ^ (M - K) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left (2 ^ (M - K)) hpl
      rw [Nat.mul_sub_one] at this
      rw [← ec] at hlo
      omega
    unfold fv at hn ⊢; omega)
  have := hmax_of_succ hx (K + n) hs hg
  unfold fv at hn; omega

/-- Lemma H in the form `h(x) = ν(d) + ℓ(d) + 2 - pc(d)` (`ν = K`, `ℓ = K - log₂ N`). -/
theorem lemmaH_paper {x : ℚ} (hx : IsFusible x) (K N : ℕ) (hodd : N % 2 = 1) (h3 : 3 ≤ N)
    (hrep : 2 - x = (N : ℚ) / 2 ^ K) :
    (hmax x : ℤ) = (K : ℤ) + ((K : ℤ) - Nat.log 2 N) + 2 - pc N := by
  have := lemmaH hx K N hodd h3 hrep
  omega

/-- **Lemma H, k = 0, ℓ ≥ 0.** `h(2 - 2^-K) = 2K + 2`. -/
theorem lemmaH_pow (K : ℕ) : hmax (2 - 1 / 2 ^ K) = 2 * K + 2 := by
  have hx : IsFusible (2 - 1 / 2 ^ K) := by
    have := e_sup K 1 (by norm_num) Nat.one_le_two_pow (by rw [fv_one]; omega)
    simpa using this
  have hrep : 2 - (2 - 1 / 2 ^ K) = ((1 : ℕ) : ℚ) / 2 ^ K := by push_cast; ring
  set n := K + 3 with hn
  have hs : IsFusible ((2 - 1 / 2 ^ K) + 1 / 2 ^ (K + n)) := by
    apply succ_of_comb K 1 n le_rfl (by omega) (by rw [pow_succ]; have := @Nat.one_le_two_pow K; omega) hrep
    rw [mul_one, fv, pc_pow_sub_one]
    have : Nat.log 2 (2 ^ n - 1) < n :=
      Nat.log_lt_of_lt_pow (by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega) (by have := @Nat.one_le_two_pow n; omega)
    omega
  have hd : (1 : ℚ) / 2 ^ (K + n) ≤ 2 - (2 - 1 / 2 ^ K) := by
    rw [sub_sub_cancel, pow_add]
    apply one_div_le_one_div_of_le (by positivity)
    have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hq : (0 : ℚ) < 2 ^ K := by positivity
    nlinarith
  have hg := gap_of_comb K 1 (K + n) (by omega) hrep hd (by
    intro M N' hM hlo hhi
    have ec : M - K = (M - (K + n)) + n := by omega
    rw [ec] at hlo hhi
    have hpc := window_pc 1 (M - (K + n)) n N' (by norm_num) hlo hhi
    rw [pc_one] at hpc
    have hlog : M - K - 1 ≤ Nat.log 2 N' := by
      apply Nat.le_log_of_pow_le (by norm_num)
      have e1 : 2 ^ (M - (K + n) + n) = 2 * 2 ^ (M - K - 1) := by
        rw [← pow_succ']; congr 1; omega
      have ha : 2 ^ (M - (K + n)) ≤ 2 ^ (M - K - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e1] at hlo
      omega
    unfold fv; omega)
  have := hmax_of_succ hx (K + n) hs hg
  omega

-- Lemma H, ℓ = -1 (`h(0) = 0`) is `hmax_zero` in FusBase.lean (one owner).

/-- The coordinate form `h(y) = l₁(2-y) + g(2-y) + 1` for `0 < 2 - y < 2`,
`2 - y = N / 2^K`, `N` odd, with `l₁` (position of the first non-terminating bit) and `g`
(`= s + 1 - w`, `s = K` the last terminating position, `w = pc N`) in closed form. -/
def l1 (K N : ℕ) : ℤ := if N = 1 then (K : ℤ) + 1 else (K : ℤ) - Nat.log 2 N
def gco (K N : ℕ) : ℤ := (K : ℤ) + 1 - pc N

theorem lemmaH_coord {y : ℚ} (hy : IsFusible y) (K N : ℕ) (hodd : N % 2 = 1)
    (hrep : 2 - y = (N : ℚ) / 2 ^ K) : (hmax y : ℤ) = l1 K N + gco K N + 1 := by
  unfold l1 gco
  rcases Nat.lt_or_ge N 3 with h | h
  · have hN : N = 1 := by omega
    subst hN
    have hy' : y = 2 - 1 / 2 ^ K := by push_cast at hrep; linarith
    rw [hy', lemmaH_pow, pc_one]; simp; ring
  · have := lemmaH hy K N hodd h hrep
    rw [if_neg (by omega)]
    omega

end FusibleNumber
