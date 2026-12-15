module

public import Mathlib
public import SquareDifference.Selection

@[expose] public section

/-!
# The weighted cycle budget

From a per-length support bound `#{S ∈ F : |S| = ℓ} ≤ C t^g B^ℓ` (an explicit input) and the
threshold `2(g+1)C(2k)^g ≤ k t`, derive exactly the `hbud` premise of `select_delete` for
`U.card = B^2`, `B = t^(2g)`, `s = B t`, `r = 2 k s`. Pure natural-number arithmetic: no real
division. Main result: `Alweiss.weighted_budget`.
-/

namespace Alweiss

open Finset

/-- One factor: `N (r - i) ≤ r (N - i)` when `r ≤ N`. -/
theorem factor_le (N r i : ℕ) (hr : r ≤ N) : N * (r - i) ≤ r * (N - i) := by
  rcases Nat.le_total i r with h | h
  · have hN : i ≤ N := h.trans hr
    zify [h, hN]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
    exact Nat.zero_le _

/-- Falling factorial comparison: `N^ℓ (r)_ℓ ≤ r^ℓ (N)_ℓ` when `r ≤ N`. -/
theorem pow_mul_descFactorial_le (N r : ℕ) (hr : r ≤ N) (ℓ : ℕ) :
    N ^ ℓ * r.descFactorial ℓ ≤ r ^ ℓ * N.descFactorial ℓ := by
  induction ℓ with
  | zero => simp
  | succ l ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc N ^ l * N * ((r - l) * r.descFactorial l)
        = (N * (r - l)) * (N ^ l * r.descFactorial l) := by ring
      _ ≤ (r * (N - l)) * (r ^ l * N.descFactorial l) :=
          Nat.mul_le_mul (factor_le N r l hr) ih
      _ = r ^ l * r * ((N - l) * N.descFactorial l) := by ring

/-- The inclusion inequality: `N^ℓ · C(N-ℓ, r-ℓ) ≤ r^ℓ · C(N, r)` for `ℓ ≤ r ≤ N`. -/
theorem pow_mul_choose_le (N r ℓ : ℕ) (hℓ : ℓ ≤ r) (hr : r ≤ N) :
    N ^ ℓ * Nat.choose (N - ℓ) (r - ℓ) ≤ r ^ ℓ * Nat.choose N r := by
  have hℓN : ℓ ≤ N := hℓ.trans hr
  -- C(N,r) C(r,ℓ) = C(N,ℓ) C(N-ℓ,r-ℓ), times ℓ!
  have hcm := Nat.choose_mul (n := N) hℓ
  have hD : Nat.choose (N - ℓ) (r - ℓ) * N.descFactorial ℓ =
      Nat.choose N r * r.descFactorial ℓ := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc Nat.choose (N - ℓ) (r - ℓ) * (ℓ.factorial * N.choose ℓ)
        = ℓ.factorial * (N.choose ℓ * Nat.choose (N - ℓ) (r - ℓ)) := by ring
      _ = ℓ.factorial * (N.choose r * r.choose ℓ) := by rw [hcm]
      _ = N.choose r * (ℓ.factorial * r.choose ℓ) := by ring
  have hpos : 0 < N.descFactorial ℓ := Nat.descFactorial_pos.2 hℓN
  have key := pow_mul_descFactorial_le N r hr ℓ
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc N ^ ℓ * Nat.choose (N - ℓ) (r - ℓ) * N.descFactorial ℓ
      = N ^ ℓ * (Nat.choose (N - ℓ) (r - ℓ) * N.descFactorial ℓ) := by ring
    _ = Nat.choose N r * (N ^ ℓ * r.descFactorial ℓ) := by rw [hD]; ring
    _ ≤ Nat.choose N r * (r ^ ℓ * N.descFactorial ℓ) := Nat.mul_le_mul_left _ key
    _ = r ^ ℓ * Nat.choose N r * N.descFactorial ℓ := by ring

/-- Inclusion bound for `ways`: `N^|S| · ways U r S ≤ r^|S| · C(N, r)` with `N = U.card`. -/
theorem pow_mul_ways_le (U S : Finset ℤ) (r : ℕ) (_hSU : S ⊆ U) (hr : r ≤ U.card) :
    U.card ^ S.card * ways U r S ≤ r ^ S.card * Nat.choose U.card r := by
  unfold ways
  split_ifs with h
  · simp
  · exact pow_mul_choose_le U.card r S.card (by omega) hr

/-- Per-layer bound: the supports of size `ℓ` contribute at most `C t^g (2 k t)^ℓ P`. -/
theorem layer_le (U : Finset ℤ) (L : Finset (Finset ℤ)) (k t C B g ℓ : ℕ) (hB : 0 < B)
    (hN : U.card = B ^ 2) (hr : 2 * k * (B * t) ≤ U.card)
    (hLU : ∀ S ∈ L, S ⊆ U) (hLℓ : ∀ S ∈ L, S.card = ℓ) (hL : L.card ≤ C * t ^ g * B ^ ℓ) :
    ∑ S ∈ L, ways U (2 * k * (B * t)) S ≤
      C * t ^ g * (2 * k * t) ^ ℓ * Nat.choose U.card (2 * k * (B * t)) := by
  set P := Nat.choose U.card (2 * k * (B * t))
  have hpos : 0 < B ^ (2 * ℓ) := pow_pos hB _
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hrw : B ^ (2 * ℓ) = U.card ^ ℓ := by rw [hN, ← pow_mul]
  calc B ^ (2 * ℓ) * ∑ S ∈ L, ways U (2 * k * (B * t)) S
      = ∑ S ∈ L, U.card ^ S.card * ways U (2 * k * (B * t)) S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S hS => by rw [hLℓ S hS, hrw]
    _ ≤ ∑ S ∈ L, (2 * k * (B * t)) ^ ℓ * P := by
        refine Finset.sum_le_sum fun S hS => ?_
        have := pow_mul_ways_le U S _ (hLU S hS) hr
        rw [hLℓ S hS] at this ⊢
        exact this
    _ = L.card * ((2 * k * (B * t)) ^ ℓ * P) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (C * t ^ g * B ^ ℓ) * ((2 * k * (B * t)) ^ ℓ * P) := Nat.mul_le_mul_right _ hL
    _ = B ^ (2 * ℓ) * (C * t ^ g * (2 * k * t) ^ ℓ * P) := by
        rw [show 2 * ℓ = ℓ + ℓ by ring, pow_add]
        have : (2 * k * (B * t)) ^ ℓ = B ^ ℓ * (2 * k * t) ^ ℓ := by
          rw [← mul_pow]; congr 1; ring
        rw [this]; ring

/-- `t^g (2 k t)^ℓ ≤ (2k)^g t^(2g)` for `ℓ ≤ g`, `t ≥ 1`, `k ≥ 1`. -/
theorem layer_const_le (k t g ℓ : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hℓ : ℓ ≤ g) :
    t ^ g * (2 * k * t) ^ ℓ ≤ (2 * k) ^ g * t ^ (2 * g) := by
  have h1 : (2 * k) ^ ℓ ≤ (2 * k) ^ g := Nat.pow_le_pow_right (by omega) hℓ
  have h2 : t ^ (g + ℓ) ≤ t ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc t ^ g * (2 * k * t) ^ ℓ = (2 * k) ^ ℓ * t ^ (g + ℓ) := by rw [mul_pow, pow_add]; ring
    _ ≤ (2 * k) ^ g * t ^ (2 * g) := Nat.mul_le_mul h1 h2

/-- Main result: the weighted budget gives exactly the `hbud` premise of `select_delete` (with `B = t^(2g)`, `s = B t`,
`r = 2 k s`, `U.card = B^2`), from the per-length support bound and the threshold. -/
theorem weighted_budget (k g t C B s : ℕ) (U : Finset ℤ) (F : Finset (Finset ℤ))
    (hk : 3 ≤ k) (_hg : 3 ≤ g) (ht : 1 ≤ t) (hB : B = t ^ (2 * g)) (hs : s = B * t)
    (hN : U.card = B ^ 2) (hr : 2 * k * s ≤ U.card)
    (hFU : ∀ S ∈ F, S ⊆ U) (hFcard : ∀ S ∈ F, 3 ≤ S.card ∧ S.card ≤ g)
    (hlayer : ∀ ℓ ∈ Finset.Icc 3 g,
      (F.filter (fun S => S.card = ℓ)).card ≤ C * t ^ g * B ^ ℓ)
    (hthr : 2 * (g + 1) * C * (2 * k) ^ g ≤ k * t) :
    2 * (∑ S ∈ F, ways U (2 * k * s) S) ≤ (k * s) * (U.powersetCard (2 * k * s)).card := by
  classical
  subst hs
  rw [Finset.card_powersetCard]
  set P := Nat.choose U.card (2 * k * (B * t))
  have hBpos : 0 < B := by rw [hB]; exact pow_pos (by omega) _
  -- group by support size
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.Icc 3 g) (g := Finset.card)
    (fun S hS => Finset.mem_Icc.2 (hFcard S hS))]
  have hlay : ∀ ℓ ∈ Finset.Icc 3 g,
      ∑ S ∈ F.filter (fun S => S.card = ℓ), ways U (2 * k * (B * t)) S ≤
        C * (2 * k) ^ g * B * P := by
    intro ℓ hℓ
    have hℓg := (Finset.mem_Icc.1 hℓ).2
    refine (layer_le U _ k t C B g ℓ hBpos hN hr
      (fun S hS => hFU S (Finset.mem_filter.1 hS).1)
      (fun S hS => (Finset.mem_filter.1 hS).2) (hlayer ℓ hℓ)).trans ?_
    have hc := layer_const_le k t g ℓ (by omega) ht hℓg
    rw [← hB] at hc
    calc C * t ^ g * (2 * k * t) ^ ℓ * P = C * (t ^ g * (2 * k * t) ^ ℓ) * P := by ring
      _ ≤ C * ((2 * k) ^ g * B) * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = C * (2 * k) ^ g * B * P := by ring
  have hsum := Finset.sum_le_sum hlay
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hsum
  have hcard : g + 1 - 3 ≤ g + 1 := Nat.sub_le _ _
  calc 2 * ∑ ℓ ∈ Finset.Icc 3 g, ∑ S ∈ F.filter (fun S => S.card = ℓ), ways U (2 * k * (B * t)) S
      ≤ 2 * ((g + 1 - 3) * (C * (2 * k) ^ g * B * P)) := Nat.mul_le_mul_left _ hsum
    _ ≤ 2 * ((g + 1) * (C * (2 * k) ^ g * B * P)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
    _ = (2 * (g + 1) * C * (2 * k) ^ g) * (B * P) := by ring
    _ ≤ (k * t) * (B * P) := Nat.mul_le_mul_right _ hthr
    _ = k * (B * t) * P := by ring

end Alweiss
