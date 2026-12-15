module
public import Fusible.UpperRange
public import Fusible.LimFacts

@[expose] public section

/-!
# N1 and X1

Exactly one limit departure before `b`'s first entry, at bases `x < 13/8`.

* `lemma2p` — Lemma 2' in units of `H`, with the threshold fix (only thresholds
  with a nonempty target) and the compulsory carry `κ`.
* `entry_upper` — Lemma 2' with a free reference `U` plus MON-P at the entry frame `F`: the
  reference deficit is `F + 1 - ρ = 2^j strip^(j+1)(d)` (as counts: `hcnt`), `ρ = r^(j)`.
* `lemE_split` — Lemma E at `2 - a = P + Q` with disjoint bits: `w(P) + w(Q) ≤ ℓ + 2`.
* `n1_atR`, `n1_atsR`, `n1_one_at1`, `n1_one_at98` — the four bit-bound cases.
* `n1_classify`, `n1_entry_frame` — the classification: `z(R) = L`, `g = 2 e_L`, entry at
  `R` or `s(R)`; `anchor_top` — `R + 8 m(R) ≤ 7/4` for limits `1 < R < 13/8`.
* `n1_upper`, `x1_upper` — N1 and X1 at the entry frame: `h(b) + j ≤ h(r)`.
* `step_cnt_abs`, `n1_head`, `x1_head` — the per-step count of the canonical chain in absolute
  deficits and the one-bit limit heads, from which `hcnt` follows along the chain.
-/

namespace FusibleNumber.UpperN1

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1 FusibleNumber.UpperRange

theorem pc_mul_two_pow (C m : ℕ) : pc (C * 2 ^ m) = pc C := by
  rw [mul_comm]; exact pc_pow_mul m C

/-! ### Lemma 2' with the threshold fix, in units of `H` -/

theorem pc_two_mul_add_one (N : ℕ) : pc (2 * N + 1) = pc N + 1 := by
  rw [pc_rec]
  have e1 : (2 * N + 1) / 2 = N := by omega
  have e2 : (2 * N + 1) % 2 = 1 := by omega
  rw [e1, e2]

/-- LEMMA 2' (only thresholds with a nonempty target). In units of `H`:
`B + C = Θ + 1 + d` with `Θ = 2N > 0`, `0 < d ≤ 1`, target `D = 2^j strip^(j+s)(d)` (as counts),
`w(C) ≤ w(Θ) + 1 + s + κ` where `κ = 1` needs a compulsory carry. Then `P(B, D)`. -/
theorem lemma2p {B d D : ℚ} {N j s κ Cn L : ℕ}
    (hB : 0 < B) (hd0 : 0 < d) (hd1 : d ≤ 1) (hj : 1 ≤ j)
    (hS : B + (Cn : ℚ) / 2 ^ L = 2 * N + 1 + d)
    (hD : ∀ i, cnt D i = cnt d (i - j) - (j + s))
    (hκ : κ = 0 ∨ (κ = 1 ∧ ∃ τ : ℕ, 1 ≤ τ ∧ (2 : ℚ) ^ τ ≤ 2 * N ∧ B < 2 ^ τ ∧
      (Cn : ℚ) / 2 ^ L < 2 ^ τ))
    (hbud : pc Cn ≤ pc N + 1 + s + κ) : Pw B D := by
  intro i hi
  have h1 : j + s + 1 ≤ cnt d (i - j) := by rw [hD] at hi; omega
  have h2 := cnt_le_add d (i - j) (j - 1)
  have e2 : i - (j : ℤ) + ((j - 1 : ℕ) : ℤ) = i - 1 := by push_cast [hj]; ring
  rw [e2] at h2
  have hneg : i - 1 < 0 := by
    by_contra hc
    push Not at hc
    have := cnt_eq_zero d hd1 (i - 1) hc
    omega
  have hScnt : cnt ((2 * N + 1 : ℚ) + d) (i - 1) = pc N + 1 + cnt d (i - 1) := by
    have := cnt_nat_add (2 * N + 1) hd0 hd1 (i - 1)
    push_cast at this
    rw [this, show (i - 1).toNat = 0 by omega, pow_zero, Nat.div_one, pc_two_mul_add_one]
  have hmain : cnt (B + (Cn : ℚ) / 2 ^ L) (i - 1) + κ ≤ cnt B (i - 1) + pc Cn := by
    rcases hκ with h0 | ⟨h1', τ, hτ, hτN, hBτ, hCτ⟩
    · subst h0
      have := cnt_add_dyadic B hB Cn L (i - 1)
      omega
    · subst h1'
      obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
      have hp : (0 : ℚ) < 2 ^ t := by positivity
      have hX0 : 0 < B / 2 ^ t := by positivity
      have hX2 : B / 2 ^ t < 2 := by rw [div_lt_iff₀ hp]; rw [pow_succ] at hBτ; linarith
      have hC2 : (Cn : ℚ) / 2 ^ (L + t) < 2 := by
        rw [pow_add, ← div_div, div_lt_iff₀ hp]; rw [pow_succ] at hCτ; linarith
      have hsum : 2 < B / 2 ^ t + Cn / 2 ^ (L + t) := by
        rw [pow_add, ← div_div, ← add_div, lt_div_iff₀ hp, hS]
        rw [pow_succ] at hτN; linarith
      obtain ⟨s', hs'⟩ : ∃ s' : ℕ, (s' : ℤ) = t - (i - 1) := ⟨(t - (i - 1)).toNat, by omega⟩
      have := cnt_merge (B / 2 ^ t) hX0 hX2 Cn (L + t) hC2 hsum s'
      have e3 : B / 2 ^ t + Cn / 2 ^ (L + t) = (B + Cn / 2 ^ L) / 2 ^ t := by
        rw [pow_add]; field_simp
      rw [e3, cnt_scale, cnt_scale, show -(s' : ℤ) + (t : ℤ) = i - 1 by omega] at this
      omega
  rw [hS, hScnt] at hmain
  rw [hD] at hi ⊢
  omega


/-! ### Lemma E with a split deficit -/

/-- LEMMA E, split form: a fusible `a < 2` with `2 - a = P + Q`, `P = Pn/2^k`, `0 ≤ Q < 2^-k`,
`2 - a ≥ 2^-ℓ`: the two parts have `w(P) + w(Q) ≤ ℓ + 2`. -/
theorem lemE_split {a P Q : ℚ} {Pn k ℓ : ℕ} (ha : IsFusible a) (ha2 : a < 2)
    (hsum : 2 - a = P + Q) (hP : P = (Pn : ℚ) / 2 ^ k) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1 / 2 ^ k)
    (hl : 1 / 2 ^ ℓ ≤ 2 - a) : ∃ Cn L : ℕ, Q = (Cn : ℚ) / 2 ^ L ∧ pc Pn + pc Cn ≤ ℓ + 2 := by
  obtain ⟨-, K, N, hN0, hrep, hpc⟩ := (lemmaE ha2).mp ha
  have hp : (0 : ℚ) < 2 ^ K := by positivity
  have hpk : (0 : ℚ) < 2 ^ k := by positivity
  have hpl : (0 : ℚ) < 2 ^ ℓ := by positivity
  have hKl : K ≤ Nat.log 2 N + ℓ := by
    have h1 : (2 : ℚ) ^ K ≤ N * 2 ^ ℓ := by
      rw [hrep, div_le_div_iff₀ hpl hp] at hl; linarith
    have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2' : (N : ℚ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast h2
    have h3 : (2 : ℚ) ^ K < 2 ^ (Nat.log 2 N + 1 + ℓ) := by
      rw [pow_add]; nlinarith
    have h3' : 2 ^ K < 2 ^ (Nat.log 2 N + 1 + ℓ) := by exact_mod_cast h3
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3'
    omega
  -- the split at scale `2^-(K+k)`
  have hQe : Q * 2 ^ (K + k) = (N : ℚ) * 2 ^ k - Pn * 2 ^ K := by
    have : Q = (N : ℚ) / 2 ^ K - Pn / 2 ^ k := by rw [← hrep, ← hP]; linarith
    rw [this, pow_add]; field_simp
  have hle : Pn * 2 ^ K ≤ N * 2 ^ k := by
    have : (0 : ℚ) ≤ (N : ℚ) * 2 ^ k - Pn * 2 ^ K := by rw [← hQe]; positivity
    exact_mod_cast (sub_nonneg.mp this)
  set Cq := N * 2 ^ k - Pn * 2 ^ K with hCq
  have hCqQ : (Cq : ℚ) = Q * 2 ^ (K + k) := by
    rw [hQe, hCq]; push_cast [hle]; ring
  have hCqlt : Cq < 2 ^ K := by
    have : (Cq : ℚ) < 2 ^ K := by
      rw [hCqQ, pow_add]
      have := mul_lt_mul_of_pos_right hQ1 (mul_pos hp hpk)
      rw [show (1 : ℚ) / 2 ^ k * (2 ^ K * 2 ^ k) = 2 ^ K by field_simp] at this
      linarith
    exact_mod_cast this
  have hNs : 2 ^ k * N = 2 ^ K * Pn + Cq := by rw [hCq, mul_comm (2 ^ k) N, mul_comm (2 ^ K) Pn]; omega
  have hsplit := pc_split K Pn Cq hCqlt
  rw [← hNs, pc_pow_mul] at hsplit
  refine ⟨Cq, K + k, ?_, ?_⟩
  · rw [hCqQ]; field_simp
  · omega


/-! ### The entry criterion at a frame (Lemma 2' + MON-P) -/

theorem high_b_lt_u {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) : b < uOf x n r := by
  obtain ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS
  have := Splits.r_lt_u ⟨hx, hn, hr, hrlo, hrhi⟩
  have : (0 : ℚ) < 1 / 2 ^ (hmax x + n) := by positivity
  linarith

/-- Entry criterion (Lemma 2' with `U` free, the threshold fix; then MON-P at `F`).
A HIGH split whose `b` enters the window of the frame `F` that carries `ρ = r^(j)`, where the
reference deficit is `F + 1 - ρ = 2^j strip^(j+1)(d)` (one limit head bit, `Σk = 1`), `d = x + 1 - r`.
With `C = U - a` and `Θ = U + F - x - z = 2Nθ·H > 0`: if `w(C) ≤ w(Nθ) + 2 + κ` (`κ = 1` only with a
compulsory carry at a power `2^τ H ≤ Θ`), then `h(b) ≤ h(ρ)`. -/
theorem entry_upper {x r a b F ρ U : ℚ} {n j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hF : IsFusible F) (hρ : IsFusible ρ) (hWρ : InW F ρ) (hρu : ρ < uOf x n r) (hWb : InW F b)
    (hj : 1 ≤ j) (hcnt : ∀ i, cnt (F + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1))
    (Nθ : ℕ) (hN : 1 ≤ Nθ) (hθ : U + F - x - (x + 2 * gapOf x) = 2 * Nθ / 2 ^ (hmax x + n))
    (Cn L κ : ℕ) (hC : U - a = (Cn : ℚ) / 2 ^ L)
    (hκ : κ = 0 ∨ (κ = 1 ∧ ∃ τ : ℕ, 1 ≤ τ ∧ (2 : ℚ) ^ τ ≤ 2 * Nθ ∧
      (F + 1 - b) * 2 ^ (hmax x + n) < 2 ^ τ ∧ (U - a) * 2 ^ (hmax x + n) < 2 ^ τ))
    (hbud : pc Cn ≤ pc Nθ + 2 + κ) : hmax b ≤ hmax ρ := by
  have hbu := high_b_lt_u hS
  obtain ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS
  set m := hmax x + n with hm
  have hp : (0 : ℚ) < 2 ^ m := by positivity
  have hPw : Pw ((F + 1 - b) * 2 ^ m) ((F + 1 - ρ) * 2 ^ m) := by
    refine lemma2p (N := Nθ) (j := j) (s := 1) (κ := κ) (Cn := Cn * 2 ^ m) (L := L)
      (d := (x + 1 - r) * 2 ^ m) ?_ ?_ ?_ hj ?_ ?_ ?_ ?_
    · have := hWb.2; positivity
    · have : 0 < x + 1 - r := by linarith
      positivity
    · have : x + 1 - r ≤ 1 / 2 ^ m := by linarith
      calc (x + 1 - r) * 2 ^ m ≤ 1 / 2 ^ m * 2 ^ m := mul_le_mul_of_nonneg_right this hp.le
        _ = 1 := by field_simp
    · have key : (F + 1 - b) + (U - a) =
          (U + F - x - (x + 2 * gapOf x)) + 1 / 2 ^ m + (x + 1 - r) := by linarith
      rw [hθ, hC] at key
      have e : ((Cn * 2 ^ m : ℕ) : ℚ) / 2 ^ L = (Cn : ℚ) / 2 ^ L * 2 ^ m := by push_cast; ring
      rw [e]
      calc (F + 1 - b) * 2 ^ m + (Cn : ℚ) / 2 ^ L * 2 ^ m
          = ((F + 1 - b) + Cn / 2 ^ L) * 2 ^ m := by ring
        _ = (2 * Nθ / 2 ^ m + 1 / 2 ^ m + (x + 1 - r)) * 2 ^ m := by rw [key]
        _ = 2 * Nθ + 1 + (x + 1 - r) * 2 ^ m := by field_simp
    · intro i
      have e1 : (F + 1 - ρ) * (2 : ℚ) ^ m = (F + 1 - ρ) * (2 : ℚ) ^ (m : ℤ) := by rw [zpow_natCast]
      have e2 : (x + 1 - r) * (2 : ℚ) ^ m = (x + 1 - r) * (2 : ℚ) ^ (m : ℤ) := by rw [zpow_natCast]
      rw [e1, e2, cnt_mul_zpow, cnt_mul_zpow, hcnt]
      congr 2; ring
    · rcases hκ with h | ⟨h, τ, hτ, hτN, hBτ, hCτ⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, τ, hτ, hτN, hBτ, ?_⟩
        rw [hC] at hCτ
        have e : ((Cn * 2 ^ m : ℕ) : ℚ) / 2 ^ L = (Cn : ℚ) / 2 ^ L * 2 ^ m := by push_cast; ring
        rwa [e]
    · rw [pc_mul_two_pow]; omega
  have hPw' : Pw (Edef F b) (Edef F ρ) := by
    apply MonP.Pw_unscale ((m : ℤ) - (hmax F + 1 : ℕ))
    have e : ∀ t : ℚ, (2 : ℚ) ^ ((m : ℤ) - (hmax F + 1 : ℕ)) * Edef F t = (F + 1 - t) * 2 ^ m := by
      intro t
      unfold Edef gapOf
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      field_simp
    rw [e, e]
    exact hPw
  exact MonP.monP _ hIH F hF b ρ hb hρ hWb hWρ hbu hρu hPw'


/-! ### N1 setting: `x = s^i(L)`, `L = R + 2g` the run limit of a limit `R` -/

theorem grid_nat {v : ℚ} {k : ℕ} (hv : 0 ≤ v) (z : ℤ) (hz : v * 2 ^ k = z) :
    ∃ Pn : ℕ, v = (Pn : ℚ) / 2 ^ k := by
  have hz0 : 0 ≤ z := by
    have : (0 : ℚ) ≤ z := by rw [← hz]; positivity
    exact_mod_cast this
  refine ⟨z.toNat, ?_⟩
  have : ((z.toNat : ℕ) : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
  rw [this, ← hz]; field_simp

/-- The frame data of `x = s^i(L)`, `L = R + 2g`, `R` a positive limit (LIM). -/
theorem n1_setup {R x : ℚ} {i : ℕ} (hR : IsFusible R) (hR0 : 0 < R) (hRns : ¬ IsSucc R)
    (hx : x = Splits.sj (R + 2 * gapOf R) i) :
    IsFusible (R + 2 * gapOf R) ∧ hmax (R + 2 * gapOf R) = hmax R + 1 ∧ IsFusible x ∧
      hmax x = hmax R + 1 + i ∧ gapOf R = 1 / 2 ^ (hmax R + 1) ∧
      gapOf x = 1 / 2 ^ (hmax R + 2 + i) ∧ x = R + 3 * gapOf R - 2 * gapOf x := by
  have hL := lim_full hR hR0 hRns
  have hLF := (runlim_ns hR).1
  obtain ⟨hxF, hxh⟩ := Splits.sj_fus hLF i
  rw [← hx] at hxF hxh
  rw [hL] at hxh
  refine ⟨hLF, hL, hxF, hxh, rfl, ?_, ?_⟩
  · unfold gapOf; rw [hxh]; ring_nf
  · have e1 : gapOf x = 1 / 2 ^ (hmax R + 2 + i) := by unfold gapOf; rw [hxh]; ring_nf
    rw [e1, hx, Splits.sj_eq, hL]
    unfold gapOf
    field_simp
    ring

/-- `R` lies on the grid `4g = 2^-(h(R)-1)` (ENX 2.17). -/
theorem limit_grid4 {R : ℚ} (hR : IsFusible R) (hR0 : 0 < R) (hRns : ¬ IsSucc R) :
    ∃ (h1 : ℕ) (p : ℤ), hmax R = h1 + 1 ∧ R = p / 2 ^ h1 := by
  obtain ⟨p, hp⟩ := EnxLimit.enxLimitDyadic R hR hR0 hRns
  have h1 := hmax_pos hR hR0
  exact ⟨hmax R - 1, p, by omega, hp⟩

/-- N1, entry at `R` (`R > 1`), first case: `U = R + 8g`, `Θ = 2g + 2e`, and Lemma E at
`2 - a = (2 - R - 8g) + (R + 8g - a)` gives `w(R + 8g - a) ≤ 3`. -/
theorem n1_atR {x r a b R ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hR : IsFusible R) (hR0 : 0 < R) (hRns : ¬ IsSucc R) (hR8 : R + 8 * gapOf R ≤ 7 / 4)
    (hx : x = Splits.sj (R + 2 * gapOf R) i)
    (hρ : IsFusible ρ) (hWρ : InW R ρ) (hρu : ρ < uOf x n r) (hWb : InW R b) (hj : 1 ≤ j)
    (hcnt : ∀ i, cnt (R + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b ≤ hmax ρ := by
  obtain ⟨-, -, -, hxh, hg, he, hxe⟩ := n1_setup hR hR0 hRns hx
  obtain ⟨h1, p, hh1, hp⟩ := limit_grid4 hR hR0 hRns
  have hS' := hS
  obtain ⟨hxF, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set g := gapOf R with hgdef
  set e := gapOf x with hedef
  have hg0 : 0 < g := gapOf_pos R
  have heg : 2 * e ≤ g := by
    rw [he, hg, hh1, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℚ) ^ (h1 + 1 + 1 + 1) ≤ 2 ^ (h1 + 1 + 2 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at this
    linarith
  have hHe : 1 / 2 ^ (hmax x + (n' + 1)) ≤ e := by
    rw [he, hxh]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hH0 : (0 : ℚ) < 1 / 2 ^ (hmax x + (n' + 1)) := by positivity
  have he0 : 0 < e := gapOf_pos x
  have hWb1 := hWb.1
  have hWb2 := hWb.2
  -- the range of `a`
  have ha8 : a < R + 8 * g := by
    have : 2 * gapOf R = 2 * g := rfl
    linarith
  have ha4 : R + 4 * g < a := by linarith
  -- Lemma E at `2 - a`
  have hP : ∃ Pn : ℕ, 2 - R - 8 * g = (Pn : ℚ) / 2 ^ h1 := by
    apply grid_nat (z := 2 ^ (h1 + 1) - p - 2) (by linarith)
    rw [hg, hh1, hp]; push_cast; field_simp; ring
  obtain ⟨Pn, hPn⟩ := hP
  have hPn1 : 1 ≤ Pn := by
    by_contra hc
    have : Pn = 0 := by omega
    rw [this] at hPn; norm_num at hPn; linarith
  obtain ⟨Cn, L, hCL, hpc⟩ := lemE_split (Pn := Pn) (k := h1) (ℓ := 2) ha (by linarith)
    (show 2 - a = (2 - R - 8 * g) + (R + 8 * g - a) by ring) hPn (by linarith)
    (by
      have : 4 * g = 1 / 2 ^ h1 := by
        rw [hg, hh1]; field_simp; ring
      linarith)
    (by norm_num; linarith)
  have hpP := pc_pos' Pn hPn1
  -- `Θ = 2g + 2e = 2 Nθ H`
  refine entry_upper hS hIH hR hρ hWρ hρu hWb hj hcnt (2 ^ (i + n' + 1) + 2 ^ n')
    (le_add_left Nat.one_le_two_pow) ?_ Cn L 0 hCL (Or.inl rfl) ?_
  · rw [hxh, ← hedef, hxe, he, hg, hh1]
    push_cast
    field_simp
    ring
  · have := pc_pos' (2 ^ (i + n' + 1) + 2 ^ n') (by positivity)
    omega



theorem dy_add (A k Cq Lq : ℕ) : ∃ Cn L : ℕ,
    (A : ℚ) / 2 ^ k + (Cq : ℚ) / 2 ^ Lq = (Cn : ℚ) / 2 ^ L ∧ pc Cn ≤ pc A + pc Cq := by
  refine ⟨A * 2 ^ Lq + Cq * 2 ^ k, k + Lq, ?_, ?_⟩
  · push_cast; rw [pow_add]; field_simp
  · have := pc_add (A * 2 ^ Lq) (Cq * 2 ^ k)
    rw [pc_mul_two_pow, pc_mul_two_pow] at this
    exact this

/-- N1, entry at `s(R)` (`R > 1`), second case. For `a ≥ R + 4g`: `U = R + 6g`,
`Θ = g + 2e`, Lemma E at `2 - a = (2 - R - 6g) + (R + 6g - a)`. For `a < R + 4g` (only `x = L`):
`U = R + 5g`, `Θ = 2e`, and Lemma 1 at `p = z(L) = R + 3g` (`u0_region` at `L`, LIM). -/
theorem n1_atsR {x r a b R ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hR : IsFusible R) (hR0 : 0 < R) (hRns : ¬ IsSucc R) (hR8 : R + 8 * gapOf R ≤ 7 / 4)
    (hx : x = Splits.sj (R + 2 * gapOf R) i)
    (hρ : IsFusible ρ) (hWρ : InW (R + gapOf R) ρ) (hρu : ρ < uOf x n r)
    (hWb : InW (R + gapOf R) b) (hj : 1 ≤ j)
    (hcnt : ∀ i, cnt (R + gapOf R + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b ≤ hmax ρ := by
  obtain ⟨hLF, hLh, -, hxh, hg, he, hxe⟩ := n1_setup hR hR0 hRns hx
  obtain ⟨h1, p, hh1, hp⟩ := limit_grid4 hR hR0 hRns
  have hFF : IsFusible (R + gapOf R) := (succ_eq hR).1
  have hFh : hmax (R + gapOf R) = hmax R + 1 := hmax_succ hR
  have hgF : gapOf (R + gapOf R) = gapOf R / 2 := gap_half hFh
  have hgL : gapOf (R + 2 * gapOf R) = gapOf R / 2 := gap_half hLh
  have hS' := hS
  obtain ⟨hxF, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hWb1 := hWb.1
  have hWb2 := hWb.2
  rw [hgF] at hWb1
  set g := gapOf R with hgdef
  set e := gapOf x with hedef
  have hg0 : 0 < g := gapOf_pos R
  have he0 : 0 < e := gapOf_pos x
  have heg : 2 * e ≤ g := by
    rw [he, hg, hh1, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℚ) ^ (h1 + 1 + 1 + 1) ≤ 2 ^ (h1 + 1 + 2 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at this
    linarith
  have hHe : 1 / 2 ^ (hmax x + (n' + 1)) ≤ e := by
    rw [he, hxh]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hH0 : (0 : ℚ) < 1 / 2 ^ (hmax x + (n' + 1)) := by positivity
  have ha6 : a < R + 6 * g := by linarith
  have ha3 : R + 3 * g ≤ a := by linarith
  have hg2 : 2 * g = 1 / 2 ^ (h1 + 1) := by rw [hg, hh1]; field_simp; ring
  rcases lt_or_ge a (R + 4 * g) with hlow | hhigh
  · -- `U = R + 5g`, `Θ = 2e`
    obtain ⟨Cn, L, hCL, hpc, -⟩ := u0_region hLF (by positivity) ha (by rw [hgL]; linarith)
      (by rw [hgL]; linarith)
    rw [hgL] at hCL
    obtain ⟨Cn', L', hC', hpc'⟩ := dy_add 1 (h1 + 2) Cn (L + (h1 + 3))
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt (2 ^ n')
      Nat.one_le_two_pow ?_ Cn' L' 0 (U := R + 5 * g) ?_ (Or.inl rfl) ?_
    · rw [hxh, ← hedef, hxe, he, hg, hh1]
      push_cast
      field_simp
      ring
    · rw [← hC']
      have e3 : R + 2 * g + 4 * (g / 2) - a = g / 2 * (Cn / 2 ^ L) := by
        rw [← hCL]; field_simp
      have e2 : R + 5 * g - a = g + (R + 2 * g + 4 * (g / 2) - a) := by ring
      rw [e2, e3, hg, hh1]
      push_cast
      field_simp
      ring
    · rw [pc_one] at hpc'
      have := pc_pos' (2 ^ n') (by positivity)
      omega
  · -- `U = R + 6g`, `Θ = g + 2e`
    have hθ : R + 6 * g + (R + g) - x - (x + 2 * e) =
        2 * ((2 ^ (i + n') + 2 ^ n' : ℕ) : ℚ) / 2 ^ (hmax x + (n' + 1)) := by
      rw [hxh, hxe, he, hg, hh1]
      push_cast
      field_simp
      ring
    have hNθ : 1 ≤ 2 ^ (i + n') + 2 ^ n' := le_add_left Nat.one_le_two_pow
    have hpN := pc_pos' (2 ^ (i + n') + 2 ^ n') (by positivity)
    rcases eq_or_lt_of_le hhigh with heq | hgt
    · refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ 1 (h1 + 1) 0 ?_ (Or.inl rfl) ?_
      · rw [← heq]; push_cast; rw [← hg2]; ring
      · rw [pc_one]; omega
    · obtain ⟨Pn, hPn⟩ : ∃ Pn : ℕ, 2 - R - 6 * g = (Pn : ℚ) / 2 ^ (h1 + 1) := by
        apply grid_nat (z := 2 ^ (h1 + 2) - 2 * p - 3) (by linarith)
        rw [hg, hh1, hp]; push_cast; field_simp; ring
      obtain ⟨Cn, L, hCL, hpc⟩ := lemE_split (Pn := Pn) (k := h1 + 1) (ℓ := 2) ha (by linarith)
        (show 2 - a = (2 - R - 6 * g) + (R + 6 * g - a) by ring) hPn (by linarith)
        (by rw [← hg2]; linarith) (by norm_num; linarith)
      have hPn1 : 1 ≤ Pn := by
        by_contra hc
        have : Pn = 0 := by omega
        rw [this] at hPn; norm_num at hPn; linarith
      have hpP := pc_pos' Pn hPn1
      refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 0 hCL (Or.inl rfl) ?_
      omega


/-! ### N1 at `R = 1` (`x = s^i(5/4)`): entries at `1` and `9/8`, the last two cases -/

theorem one_setup {x : ℚ} {i : ℕ} (hx : x = Splits.sj (1 + 2 * gapOf 1) i) :
    hmax x = 3 + i ∧ gapOf x = 1 / 2 ^ (4 + i) ∧ x = 11 / 8 - 2 * gapOf x := by
  obtain ⟨-, -, -, hxh, hg, he, hxe⟩ := n1_setup R2.one_fus R2.one_lim.1 R2.one_lim.2 hx
  rw [R2.hmax_one_eq] at hxh hg he
  rw [R2.gapOf_one] at hxe
  refine ⟨by omega, by rw [he], by linarith [hxe]⟩

/-- N1, `R = 1`, entry at `1`: `U = 2`, `Θ = 1/4 + 2e`; Lemma E gives `w(2 - a) ≤ 4`, or `≤ 5` with
the compulsory carry when `2 - a < 1/4` (`κ = 1`). -/
theorem n1_one_at1 {x r a b ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = Splits.sj (1 + 2 * gapOf 1) i)
    (hρ : IsFusible ρ) (hWρ : InW 1 ρ) (hρu : ρ < uOf x n r) (hWb : InW 1 b) (hj : 1 ≤ j)
    (hcnt : ∀ i, cnt (1 + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b ≤ hmax ρ := by
  obtain ⟨hxh, he, hxe⟩ := one_setup hx
  have hS' := hS
  obtain ⟨hxF, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hWb1 := hWb.1
  have hWb2 := hWb.2
  rw [R2.gapOf_one] at hWb1
  set e := gapOf x with hedef
  have he0 : 0 < e := gapOf_pos x
  have he16 : e ≤ 1 / 16 := by
    rw [he]; exact one_div_le_one_div_of_le (by positivity) (by
      have : (2 : ℚ) ^ 4 ≤ 2 ^ (4 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)
  have hHe : 1 / 2 ^ (hmax x + (n' + 1)) ≤ e := by
    rw [he, hxh]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hH0 : (0 : ℚ) < 1 / 2 ^ (hmax x + (n' + 1)) := by positivity
  have ha1 : 3 / 2 < a := by linarith
  have ha2 : a < 15 / 8 := by linarith
  have hθ : 2 + 1 - x - (x + 2 * e) =
      2 * ((2 ^ (i + n' + 1) + 2 ^ n' : ℕ) : ℚ) / 2 ^ (hmax x + (n' + 1)) := by
    rw [hxh, hxe, he]
    push_cast
    field_simp
    ring
  have hNθ : 1 ≤ 2 ^ (i + n' + 1) + 2 ^ n' := le_add_left Nat.one_le_two_pow
  have hpN : pc (2 ^ (i + n' + 1) + 2 ^ n') = 2 := by
    have := pc_two_pow_add (i + n' + 1) n' 0 (by omega) (by positivity)
    simpa [pc_zero] using this
  rcases le_or_gt (1 / 4) (2 - a) with hbig | hsmall
  · obtain ⟨Cn, L, hCL, hpc⟩ := lemE_split (Pn := 0) (k := 0) (ℓ := 2) ha (by linarith)
      (show 2 - a = 0 + (2 - a) by ring) (by simp) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    refine entry_upper hS hIH R2.one_fus hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 0 hCL
      (Or.inl rfl) ?_
    rw [pc_zero] at hpc; omega
  · obtain ⟨Cn, L, hCL, hpc⟩ := lemE_split (Pn := 0) (k := 0) (ℓ := 3) ha (by linarith)
      (show 2 - a = 0 + (2 - a) by ring) (by simp) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    refine entry_upper hS hIH R2.one_fus hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 1 hCL
      (Or.inr ⟨rfl, i + n' + 2, by omega, ?_, ?_, ?_⟩) ?_
    · push_cast
      have : (2 : ℚ) ^ (i + n' + 2) = 2 * 2 ^ (i + n' + 1) := by ring
      have : (0 : ℚ) < 2 ^ n' := by positivity
      linarith
    · rw [hxh, show 3 + i + (n' + 1) = (i + n' + 2) + 2 by ring, pow_add]
      have : (0 : ℚ) < 2 ^ (i + n' + 2) := by positivity
      nlinarith
    · rw [hxh, show 3 + i + (n' + 1) = (i + n' + 2) + 2 by ring, pow_add]
      have : (0 : ℚ) < 2 ^ (i + n' + 2) := by positivity
      nlinarith
    · rw [pc_zero] at hpc; omega

/-- N1, `R = 1`, entry at `9/8 = s(1)`: `U = 17/8`, `Θ = 1/2 + 2e`. Three ranges of `a`
(the bound `a < 13/8` alone is false here): `a < 3/2`, `3/2 ≤ a ≤ 13/8`, and
`13/8 < a < 7/4` with the compulsory carry at `1/2`. -/
theorem n1_one_at98 {x r a b ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = Splits.sj (1 + 2 * gapOf 1) i)
    (hρ : IsFusible ρ) (hWρ : InW (1 + gapOf 1) ρ) (hρu : ρ < uOf x n r)
    (hWb : InW (1 + gapOf 1) b) (hj : 1 ≤ j)
    (hcnt : ∀ i, cnt (1 + gapOf 1 + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b ≤ hmax ρ := by
  obtain ⟨hxh, he, hxe⟩ := one_setup hx
  have hFF : IsFusible (1 + gapOf 1) := (succ_eq R2.one_fus).1
  have hFh : hmax (1 + gapOf 1) = 3 := by
    have h := hmax_succ R2.one_fus
    unfold gapOf; rw [R2.hmax_one_eq] at h ⊢; exact h
  have hgF : gapOf (1 + gapOf 1) = 1 / 16 := by
    rw [show gapOf (1 + gapOf 1) = 1 / 2 ^ (hmax (1 + gapOf 1) + 1) from rfl, hFh]; norm_num
  have hS' := hS
  obtain ⟨hxF, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hWb1 := hWb.1
  have hWb2 := hWb.2
  rw [hgF, R2.gapOf_one] at hWb1
  rw [R2.gapOf_one] at hWb2
  set e := gapOf x with hedef
  have he0 : 0 < e := gapOf_pos x
  have he16 : e ≤ 1 / 16 := by
    rw [he]; exact one_div_le_one_div_of_le (by positivity) (by
      have : (2 : ℚ) ^ 4 ≤ 2 ^ (4 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)
  have hHe : 1 / 2 ^ (hmax x + (n' + 1)) ≤ e := by
    rw [he, hxh]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hH0 : (0 : ℚ) < 1 / 2 ^ (hmax x + (n' + 1)) := by positivity
  have ha1 : 11 / 8 < a := by linarith
  have ha2 : a < 7 / 4 := by linarith
  have hθ : 17 / 8 + (1 + gapOf 1) - x - (x + 2 * e) =
      2 * ((2 ^ (i + n' + 2) + 2 ^ n' : ℕ) : ℚ) / 2 ^ (hmax x + (n' + 1)) := by
    rw [R2.gapOf_one, hxh, hxe, he]
    push_cast
    field_simp
    ring
  have hNθ : 1 ≤ 2 ^ (i + n' + 2) + 2 ^ n' := le_add_left Nat.one_le_two_pow
  have hpN : pc (2 ^ (i + n' + 2) + 2 ^ n') = 2 := by
    have := pc_two_pow_add (i + n' + 2) n' 0 (by omega) (by positivity)
    simpa [pc_zero] using this
  have hp5 : pc 5 = 2 := by decide
  have hp3 : pc 3 = 2 := by decide
  rcases lt_or_ge a (3 / 2) with hA | hA
  · obtain ⟨Cq, Lq, hCq, hpc⟩ := lemE_split (Pn := 1) (k := 1) (ℓ := 1) ha (by linarith)
      (show 2 - a = 1 / 2 + (3 / 2 - a) by ring) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    obtain ⟨Cn, L, hC, hpcC⟩ := dy_add 5 3 Cq Lq
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 0 ?_ (Or.inl rfl) ?_
    · rw [← hC, ← hCq]; push_cast; ring
    · rw [pc_one] at hpc; omega
  rcases le_or_gt a (13 / 8) with hB | hB
  · rcases eq_or_lt_of_le hA with hA' | hA'
    · refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ 5 3 0 ?_ (Or.inl rfl) ?_
      · rw [← hA']; push_cast; norm_num
      · omega
    obtain ⟨Cq, Lq, hCq, hpc⟩ := lemE_split (Pn := 3) (k := 3) (ℓ := 2) ha (by linarith)
      (show 2 - a = 3 / 8 + (13 / 8 - a) by ring) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    obtain ⟨Cn, L, hC, hpcC⟩ := dy_add 1 1 Cq Lq
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 0 ?_ (Or.inl rfl) ?_
    · rw [← hC, ← hCq]; push_cast; ring
    · rw [pc_one] at hpcC; omega
  · obtain ⟨Cq, Lq, hCq, hpc⟩ := lemE_split (Pn := 1) (k := 2) (ℓ := 2) ha (by linarith)
      (show 2 - a = 1 / 4 + (7 / 4 - a) by ring) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    obtain ⟨Cn, L, hC, hpcC⟩ := dy_add 3 3 Cq Lq
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 1 ?_
      (Or.inr ⟨rfl, i + n' + 3, by omega, ?_, ?_, ?_⟩) ?_
    · rw [← hC, ← hCq]; push_cast; ring
    · push_cast
      have : (2 : ℚ) ^ (i + n' + 3) = 2 * 2 ^ (i + n' + 2) := by ring
      have : (0 : ℚ) < 2 ^ n' := by positivity
      linarith
    · rw [R2.gapOf_one, hxh, show 3 + i + (n' + 1) = (i + n' + 3) + 1 by ring, pow_add]
      have : (0 : ℚ) < 2 ^ (i + n' + 3) := by positivity
      nlinarith
    · rw [hxh, show 3 + i + (n' + 1) = (i + n' + 3) + 1 by ring, pow_add]
      have : (0 : ℚ) < 2 ^ (i + n' + 3) := by positivity
      nlinarith
    · rw [pc_one] at hpc; omega

/-! ### X1: the limit step out of `1`, entry at `3/4` (x1-hole Route A) -/

/-- THEOREM X1 (Route A): `x = s^i(1)`, entry at `3/4`: `U = 7/4`, `Θ = 2e`, and Lemma E gives
`w(7/4 - a) ≤ 3` on `5/4 ≤ a < 7/4`. -/
theorem x1_entry {x r a b ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = Splits.sj 1 i)
    (hρ : IsFusible ρ) (hWρ : InW (3 / 4) ρ) (hρu : ρ < uOf x n r) (hWb : InW (3 / 4) b)
    (hj : 1 ≤ j) (hcnt : ∀ i, cnt (3 / 4 + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b ≤ hmax ρ := by
  have hFF : IsFusible (3 / 4 : ℚ) := by
    have := FusibleNumber.one_sub (n := 2); norm_num at this; exact this
  have hFh : hmax (3 / 4 : ℚ) = 2 := by
    have := MonP.hmax_one_sub 2; norm_num at this; exact this
  have hgF : gapOf (3 / 4 : ℚ) = 1 / 8 := by unfold gapOf; rw [hFh]; norm_num
  obtain ⟨hxF, hxh⟩ := Splits.sj_fus R2.one_fus i
  rw [← hx, R2.hmax_one_eq] at hxh
  have he : gapOf x = 1 / 2 ^ (3 + i) := by unfold gapOf; rw [hxh]; ring_nf
  have hxe : x = 5 / 4 - 2 * gapOf x := by
    rw [he, hx, Splits.sj_eq, R2.hmax_one_eq]; field_simp; ring
  have hS' := hS
  obtain ⟨-, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hWb2 := hWb.2
  set e := gapOf x with hedef
  have ha1 : 5 / 4 ≤ a := by linarith
  have ha2 : a < 7 / 4 := by linarith
  have hθ : 7 / 4 + 3 / 4 - x - (x + 2 * e) = 2 * ((2 ^ n' : ℕ) : ℚ) / 2 ^ (hmax x + (n' + 1)) := by
    rw [hxh, hxe, he]
    push_cast
    field_simp
    ring
  have hNθ : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
  have hpN : pc (2 ^ n') = 1 := pc_pow n'
  rcases le_or_gt a (3 / 2) with hA | hA
  · obtain ⟨Cq, Lq, hCq, hpc⟩ := lemE_split (Pn := 1) (k := 1) (ℓ := 1) ha (by linarith)
      (show 2 - a = 1 / 2 + (3 / 2 - a) by ring) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    obtain ⟨Cn, L, hC, hpcC⟩ := dy_add 1 2 Cq Lq
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cn L 0 ?_ (Or.inl rfl) ?_
    · rw [← hC, ← hCq]; push_cast; ring
    · rw [pc_one] at hpc hpcC; omega
  · obtain ⟨Cq, Lq, hCq, hpc⟩ := lemE_split (Pn := 1) (k := 2) (ℓ := 2) ha (by linarith)
      (show 2 - a = 1 / 4 + (7 / 4 - a) by ring) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    refine entry_upper hS hIH hFF hρ hWρ hρu hWb hj hcnt _ hNθ hθ Cq Lq 0 hCq (Or.inl rfl) ?_
    rw [pc_one] at hpc; omega


/-! ### N1 classification: landing on the run of `R` from the limit `L` -/

theorem grid_zero {D : ℚ} {m : ℕ} (hD : EnxLimit.Grid D m) (h0 : 0 ≤ D) (h1 : D < 1 / 2 ^ m) :
    D = 0 := by
  obtain ⟨U, rfl⟩ := hD
  have hp : (0 : ℚ) < 2 ^ m := by positivity
  have hU0 : (0 : ℚ) ≤ U := by
    have := mul_nonneg h0 hp.le; rwa [div_mul_cancel₀ _ hp.ne'] at this
  have hU1 : (U : ℚ) < 1 := by
    rw [div_lt_div_iff₀ hp hp] at h1; nlinarith
  have : U = 0 := by
    have a1 : (0 : ℤ) ≤ U := by exact_mod_cast hU0
    have a2 : U < 1 := by exact_mod_cast hU1
    omega
  simp [this]

/-- Classification. `L` a positive limit, `R` a positive limit whose run limit
`z(R) = R + 2g` lands in `(L - e_L, L]`. Either `g ≤ e_L/4`, or `z(R) = L` and `g = 2 e_L` (LIM). -/
theorem n1_classify {L R : ℚ} (hL : IsFusible L) (hR : IsFusible R) (hR0 : 0 < R)
    (hRns : ¬ IsSucc R) (hlo : L - gapOf L < R + 2 * gapOf R) (hhi : R + 2 * gapOf R ≤ L) :
    4 * gapOf R ≤ gapOf L ∨ (L = R + 2 * gapOf R ∧ gapOf R = 2 * gapOf L) := by
  rcases le_or_gt (hmax L + 2) (hmax R) with h | h
  · exact Or.inl (gap_four_le h)
  · right
    have gL : EnxLimit.Grid L (hmax L + 1) := Splits.gridF hL (by omega)
    have gR : EnxLimit.Grid (R + 2 * gapOf R) (hmax L + 1) := by
      rw [Splits.two_gap]
      exact EnxLimit.gAdd (Splits.gridF hR (by omega)) (EnxLimit.gPow _ _ (by omega))
    have hD := grid_zero (EnxLimit.gSub gL gR) (by linarith)
      (by rw [show (1 : ℚ) / 2 ^ (hmax L + 1) = gapOf L from rfl]; linarith)
    have hLz : L = R + 2 * gapOf R := by linarith
    refine ⟨hLz, ?_⟩
    have hh := lim_full hR hR0 hRns
    rw [← hLz] at hh
    rw [gap_half hh]; ring

/-- The windows of the run points `s^u(R)` of the landing run, and where they lie: in the first case
of `n1_classify` every one of them, and in the second every one with `u ≥ 2`, is inside `W(L)`.
So an upper part `b` that misses `W(L)` can first enter only at `R` or `s(R)`, with `z(R) = L`. -/
theorem n1_entry_frame {L R t : ℚ} {u : ℕ} (hL : IsFusible L) (hR : IsFusible R) (hR0 : 0 < R)
    (hRns : ¬ IsSucc R) (hlo : L - gapOf L < R + 2 * gapOf R) (hhi : R + 2 * gapOf R ≤ L)
    (ht : InW (Splits.sj R u) t) (hnot : ¬ InW L t) :
    u ≤ 1 ∧ L = R + 2 * gapOf R ∧ gapOf R = 2 * gapOf L := by
  have hgu : gapOf (Splits.sj R u) = gapOf R / 2 ^ u := gap_pow u (Splits.sj_fus hR u).2
  have hsj : Splits.sj R u = R + 2 * gapOf R - 2 * (gapOf R / 2 ^ u) := by
    rw [Splits.sj_eq, ← Splits.two_gap]; ring
  obtain ⟨ht1, ht2⟩ := ht
  rw [hgu, hsj] at ht1
  rw [hsj] at ht2
  have hg := gapOf_pos R
  have hgL := gapOf_pos L
  have hpu : (0 : ℚ) < gapOf R / 2 ^ u := by positivity
  have hpu2 : gapOf R / 2 ^ u ≤ gapOf R := div_le_self hg.le (one_le_pow₀ (by norm_num))
  rcases n1_classify hL hR hR0 hRns hlo hhi with h4 | ⟨hLz, hgg⟩
  · exfalso
    apply hnot
    constructor <;> linarith
  · refine ⟨?_, hLz, hgg⟩
    by_contra hu
    apply hnot
    have h4u : gapOf R / 2 ^ u ≤ gapOf R / 4 := by
      apply div_le_div_of_nonneg_left hg.le (by norm_num)
      have : (2 : ℚ) ^ 2 ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    constructor <;> linarith

/-! ### The anchors below `13/8` -/

/-- Every positive limit `1 < R < 13/8` has `R + 8 m(R) ≤ 7/4` (`R = Y_j`, `j ≥ 2`, or `X_t`). -/
theorem anchor_top {R : ℚ} (hR : IsFusible R) (h1 : 1 < R) (hRns : ¬ IsSucc R) (h13 : R < 13 / 8) :
    R + 8 * gapOf R ≤ 7 / 4 := by
  rcases LimFacts.limits_below_thirteen_eighths.mp ⟨hR, by linarith, hRns, h13⟩ with
    ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨-, -, -, hh⟩ := LimFacts.Y_facts k
    unfold gapOf; rw [hh]
    unfold LimFacts.Y at h1 ⊢
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num at h1
    · have : (1 : ℚ) / 2 ^ (k + 1) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (2 : ℚ) ^ 2 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have e : (8 : ℚ) * (1 / 2 ^ (2 + k + 1)) = 2 * (1 / 2 ^ (k + 1)) := by
        rw [show 2 + k + 1 = (k + 1) + 2 by ring, pow_add]; field_simp; norm_num
      linarith
  · obtain ⟨-, -, -, hh⟩ := LimFacts.X_facts k
    unfold gapOf; rw [hh]
    unfold LimFacts.X
    have : (1 : ℚ) / 2 ^ (k + 3) ≤ 1 / 8 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (2 : ℚ) ^ 3 ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : (8 : ℚ) * (1 / 2 ^ (4 + k + 1)) = 2 * (1 / 2 ^ (k + 3)) := by
      rw [show 4 + k + 1 = (k + 3) + 2 by ring, pow_add]; field_simp; norm_num
    linarith

/-! ### N1 and X1, assembled at the entry frame -/

/-- THEOREM N1 (`x < 13/8`): `x = s^i(L)`, `L = z(R)`, `R` a
positive limit below `13/8`, `b` enters at `F = s^u(R)`, `u ≤ 1` (`n1_entry_frame`), and `F` carries
`ρ = r^(j)` with deficit `2^j strip^(j+1)(d)` (exactly one limit head bit) and `h(r) = j + h(ρ)`.
Then `h(b) ≤ h(r) - j`. -/
theorem n1_upper {x r a b R ρ : ℚ} {n i j u : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hR : IsFusible R) (hR0 : 0 < R) (hRns : ¬ IsSucc R) (hR13 : R < 13 / 8)
    (hx : x = Splits.sj (R + 2 * gapOf R) i) (hu : u ≤ 1)
    (hρ : IsFusible ρ) (hWρ : InW (Splits.sj R u) ρ) (hρu : ρ < uOf x n r)
    (hWb : InW (Splits.sj R u) b) (hj : 1 ≤ j) (hrj : hmax r = j + hmax ρ)
    (hcnt : ∀ i, cnt (Splits.sj R u + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b + j ≤ hmax r := by
  have hs1 : Splits.sj R 1 = R + gapOf R := by
    rw [RunWords.sj_succ hR 0, RunWords.sj_zero]
  suffices hmax b ≤ hmax ρ by omega
  rcases (R2.limit_ge_one hR hR0 hRns).lt_or_eq with h1 | h1
  · have h8 := anchor_top hR h1 hRns hR13
    rcases Nat.lt_or_ge u 1 with hu0 | hu1
    · obtain rfl : u = 0 := by omega
      rw [RunWords.sj_zero] at hWρ hWb hcnt
      exact n1_atR hS hIH hR hR0 hRns h8 hx hρ hWρ hρu hWb hj hcnt
    · obtain rfl : u = 1 := by omega
      rw [hs1] at hWρ hWb hcnt
      exact n1_atsR hS hIH hR hR0 hRns h8 hx hρ hWρ hρu hWb hj hcnt
  · subst h1
    rcases Nat.lt_or_ge u 1 with hu0 | hu1
    · obtain rfl : u = 0 := by omega
      rw [RunWords.sj_zero] at hWρ hWb hcnt
      exact n1_one_at1 hS hIH hx hρ hWρ hρu hWb hj hcnt
    · obtain rfl : u = 1 := by omega
      rw [hs1] at hWρ hWb hcnt
      exact n1_one_at98 hS hIH hx hρ hWρ hρu hWb hj hcnt

/-- THEOREM X1: `x = s^i(1)`, the step out of `1` (Lemma C: `Σk = 1`), entry
at `3/4`: `h(b) ≤ h(r) - j`. -/
theorem x1_upper {x r a b ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = Splits.sj 1 i)
    (hρ : IsFusible ρ) (hWρ : InW (3 / 4) ρ) (hρu : ρ < uOf x n r) (hWb : InW (3 / 4) b)
    (hj : 1 ≤ j) (hrj : hmax r = j + hmax ρ)
    (hcnt : ∀ i, cnt (3 / 4 + 1 - ρ) i = cnt (x + 1 - r) (i - j) - (j + 1)) :
    hmax b + j ≤ hmax r := by
  have := x1_entry hS hIH hx hρ hWρ hρu hWb hj hcnt
  omega


/-! ### Bridge to the canonical chain: the per-step count in absolute deficits, and the one-bit heads -/

theorem edef_abs (Y t : ℚ) : Edef Y t = (Y + 1 - t) * (2 : ℚ) ^ ((hmax Y + 1 : ℕ) : ℤ) := by
  unfold Edef gapOf; rw [zpow_natCast]; field_simp

/-- One canonical step (cell lemma) in absolute deficits: the deficit at the next
frame is `2 strip^(1 + w(N))` of the deficit at `Y`, where `Y = s(Z) + N m(Z)` (head `N`). -/
theorem step_cnt_abs {Y t Z : ℚ} {p : ℕ} (hY : IsFusible Y) (ht : InW Y t) (hZ : IsBase t Z)
    (hp : InIv Z (Z + gapOf Z) t p) :
    ∃ N : ℕ, Y = Z + gapOf Z + N * gapOf Z ∧
      ∀ i : ℤ, cnt (Z + 1 - partner Z (Z + gapOf Z) t p) i =
        cnt (Y + 1 - t) (i - 1) - (pc N + 1) := by
  obtain ⟨N, hN, -, -, -, -, -, -, -, -, hc⟩ := cell_lemma hY ht hZ hp
  refine ⟨N, hN, fun i => ?_⟩
  have := hc (i + ((hmax Z + 1 : ℕ) : ℤ))
  rw [edef_abs, edef_abs, cnt_mul_zpow, cnt_mul_zpow] at this
  convert this using 2 <;> push_cast <;> ring_nf

/-- N1's limit head: leaving `L = z(R)` for a run point `Z = s^v(R)` deletes one bit. -/
theorem n1_head {R : ℚ} (hR : IsFusible R) (v : ℕ) :
    R + 2 * gapOf R = Splits.sj R v + gapOf (Splits.sj R v) + 1 * gapOf (Splits.sj R v) := by
  have hgu : gapOf (Splits.sj R v) = gapOf R / 2 ^ v := gap_pow v (Splits.sj_fus hR v).2
  rw [hgu, Splits.sj_eq, ← Splits.two_gap]; field_simp; ring

/-- X1's limit head (Lemma C): leaving `1` for `Z = 1 - 2^-t` (`t ≥ 1`) deletes one bit. -/
theorem x1_head (t : ℕ) :
    (1 : ℚ) = (1 - 1 / 2 ^ t) + gapOf (1 - 1 / 2 ^ t) + 1 * gapOf (1 - 1 / 2 ^ t) := by
  unfold gapOf; rw [MonP.hmax_one_sub]; field_simp; ring

end FusibleNumber.UpperN1
