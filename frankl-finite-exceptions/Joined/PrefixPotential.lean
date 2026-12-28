module

public import Joined.FirstCrossingCounts

@[expose] public section

universe u v w

open Finset
open scoped BigOperators

namespace WindowSlices.Prefix

private theorem bit_mgf {p δ : ℝ} (hp : 0 ≤ p) (hδ : |δ| ≤ 1) :
    p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (δ * (0 - p)) ≤ Real.exp (p * δ ^ 2) := by
  have hz : ‖(δ : ℂ)‖ ≤ 1 := by simpa using hδ
  have he := Complex.norm_exp_sub_one_sub_id_le hz
  have hr : |Real.exp δ - 1 - δ| ≤ δ ^ 2 := by
    rw [← sq_abs δ]
    exact_mod_cast he
  have hbound : Real.exp δ - 1 - δ ≤ δ ^ 2 := (le_abs_self _).trans hr
  calc
    _ = Real.exp (-(δ * p)) * (1 + p * (Real.exp δ - 1)) := by
      rw [show δ * (1 - p) = -(δ * p) + δ by ring, Real.exp_add,
        show δ * (0 - p) = -(δ * p) by ring]
      ring
    _ ≤ Real.exp (-(δ * p)) * Real.exp (p * (Real.exp δ - 1)) :=
      mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (p * (Real.exp δ - 1))) (Real.exp_pos _).le
    _ = Real.exp (p * (Real.exp δ - 1 - δ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbound hp)

private noncomputable def potential (M k r : ℕ) (s sign : ℝ) (y c : ℕ) : ℝ :=
  s * sign * ((M : ℝ) * (c - (k : ℝ) * y / M) / (M - y)) - 54 * s ^ 2 * y / r

private theorem potential_step {M k r y c x : ℕ} (hr : 0 < r) (hy : 2 * (y + 1) ≤ M)
    (hk : (k : ℝ) / M ≤ 6 / r) (hc : c + x = k) (hx : x ≤ M - y)
    {s sign : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hsg : sign = 1 ∨ sign = -1) :
    (x : ℝ) / (M - y) * Real.exp (potential M k r s sign (y + 1) (c + 1)) +
      (1 - (x : ℝ) / (M - y)) * Real.exp (potential M k r s sign (y + 1) c) ≤
        Real.exp (potential M k r s sign y c) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : 2 * ((y : ℝ) + 1) ≤ M := by exact_mod_cast hy
  have hd : 0 < (M : ℝ) - y - 1 := by linarith
  have hd' : 0 < (M : ℝ) - y := by linarith
  have hhc : (c : ℝ) + x = k := by exact_mod_cast hc
  let p : ℝ := (x : ℝ) / (M - y)
  let δ : ℝ := s * sign * M / (M - y - 1)
  have hp0 : 0 ≤ p := div_nonneg (by positivity) hd'.le
  have hp1 : p ≤ 1 := by
    have hxx : (x : ℝ) ≤ (M : ℝ) - y := by
      rw [← Nat.cast_sub (by omega)]
      exact_mod_cast hx
    exact (div_le_one hd').mpr hxx
  have hp : p ≤ 12 / r := by
    calc
      _ ≤ (k : ℝ) / ((M : ℝ) - y) := div_le_div_of_nonneg_right
        (by exact_mod_cast (show x ≤ k by omega)) hd'.le
      _ ≤ (k : ℝ) / ((M : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * ((k : ℝ) / M) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hk (by norm_num : 0 ≤ (2 : ℝ)) using 1; ring
  have hsg' : |sign| = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hδ : |δ| ≤ 2 * s := by
    unfold δ
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hM, abs_of_pos hd, hsg',
      mul_one, div_le_iff₀ hd]
    nlinarith [mul_nonneg hs (show 0 ≤ (M : ℝ) - 2 * (y + 1) by linarith)]
  have hrate : p * δ ^ 2 ≤ 54 * s ^ 2 / r := by
    have hd2 : δ ^ 2 ≤ (2 * s) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ _
    calc
      _ ≤ (12 / r) * (2 * s) ^ 2 := mul_le_mul hp hd2 (sq_nonneg δ) (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ s ^ 2 / (r : ℝ) := by positivity
        linarith only [hh, show (12 / (r : ℝ)) * (2 * s) ^ 2 = 48 * (s ^ 2 / r) by ring,
          show 54 * s ^ 2 / (r : ℝ) = 54 * (s ^ 2 / r) by ring]
  have hchange (b : ℕ) : potential M k r s sign (y + 1) (c + b) =
      potential M k r s sign y c - 54 * s ^ 2 / r + δ * ((b : ℝ) - p) := by
    unfold potential p δ
    have hd'' : (M : ℝ) - (↑y + 1) ≠ 0 := by linarith
    push_cast
    rw [← hhc]
    field_simp [hd.ne', hd'.ne', hd'']
    ring
  have h1 := hchange 1
  have h0 := hchange 0
  simp only [Nat.cast_one] at h1
  simp only [add_zero, Nat.cast_zero] at h0
  change p * Real.exp _ + (1 - p) * Real.exp _ ≤ _
  rw [h1, h0, Real.exp_add, Real.exp_add]
  calc
    _ = Real.exp (potential M k r s sign y c - 54 * s ^ 2 / r) *
        (p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (δ * (0 - p))) := by ring
    _ ≤ Real.exp (potential M k r s sign y c - 54 * s ^ 2 / r) * Real.exp (p * δ ^ 2) :=
      mul_le_mul_of_nonneg_left (bit_mgf hp0 (hδ.trans (by linarith))) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

private theorem potential_crossing {M k r y c : ℕ} {A ζ sign : ℝ} (hr : 0 < r)
    (hy : y < M) (hA : 0 ≤ A) (hζ : 0 < ζ)
    (h : A + ζ * y / r ≤ sign * (c - (k : ℝ) * y / M)) :
    ζ * A / 108 ≤ potential M k r (ζ / 108) sign y c := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hy' : (y : ℝ) < M := by exact_mod_cast hy
  have hden : 0 < (M : ℝ) - y := by linarith
  have hfac : 1 ≤ (M : ℝ) / (M - y) := (le_div_iff₀ hden).mpr (by
    have : (0 : ℝ) ≤ y := by positivity
    linarith)
  have hpos : 0 ≤ sign * (c - (k : ℝ) * y / M) := (by positivity : 0 ≤ A + ζ * y / r).trans h
  have hh : A + ζ * y / r ≤ ((M : ℝ) / (M - y)) * (sign * (c - (k : ℝ) * y / M)) :=
    h.trans (le_mul_of_one_le_left hpos hfac)
  have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ ζ / 108 by positivity)
  have hmargin : ζ / 108 * (A + ζ * y / r) - 54 * (ζ / 108) ^ 2 * y / r =
      ζ * A / 108 + (ζ ^ 2 * y / r) / 216 := by ring
  calc
    _ ≤ ζ / 108 * (A + ζ * y / r) - 54 * (ζ / 108) ^ 2 * y / r := by
      rw [hmargin]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      convert sub_le_sub_right hscaled (54 * (ζ / 108) ^ 2 * y / r) using 1
      unfold potential
      ring

/-- One-sided exponential line crossing on the first half of an urn, with the
constant used in §2.3. The state space is the paper's half-open interval of labels. -/
theorem first_half_crossing {M k r L : ℕ} (hM : 0 < M) (hr : 0 < r) (hk : k ≤ M)
    (hL : 2 * L ≤ M) (hp : (k : ℝ) / M ≤ 6 / r)
    {A ζ sign : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hsg : sign = 1 ∨ sign = -1) :
    let E (y c : ℕ) := y ≤ L ∧ A + ζ * y / r ≤ sign * (c - (k : ℝ) * y / M)
    ((hits M E 0 0 k).card : ℝ) / M.choose k ≤ Real.exp (-(ζ * A / 108)) := by
  dsimp only
  let E (y c : ℕ) := y ≤ L ∧ A + ζ * y / r ≤ sign * (c - (k : ℝ) * y / M)
  let P := potential M k r (ζ / 108) sign
  have hLM : L < M := by omega
  have hh := hits_le (M := M) (k := k) (L := L) (E := E) (P := P) (lam := ζ * A / 108)
    hLM (fun _ _ h hE => h.not_ge hE.1)
    (fun y c h1 _ _ hE => potential_crossing hr (by omega) hA hζ hE.2)
    (fun y c x hy hc hx => potential_step hr (by omega) hp hc hx
      (by positivity) (by linarith) hsg)
    L 0 0 k (by omega) (by omega)
  have hC : (0 : ℝ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  change ((hits M E 0 0 k).card : ℝ) / M.choose k ≤ _
  rw [div_le_iff₀ hC]
  simpa [P, potential, mul_comm] using hh

end WindowSlices.Prefix
