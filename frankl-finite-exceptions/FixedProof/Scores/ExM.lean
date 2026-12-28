module

public import FixedProof.Scores.ExL
public import FixedProof.Scores.LatB
public import FixedProof.Scores.L41D

@[expose] public section

/-! # Lemma 45 for shifted feasible families -/

open Finset
open scoped BigOperators Classical

namespace Last

theorem th_num {r z Z B h : ℝ} (hr : 3 ≤ r) (hh : 4 * r * h ≤ 1) (hB : 0 ≤ B) (hz : 0 ≤ z) (hZ0 : 0 < Z) (hZ : 2 * z + 2 * B ≤ Z) (h1 : |(r - 1) * (z / (Z - z)) - 1| ≤ 4 * r * h) :
    |(r - 1) * (z / (Z - (z - B))) - 1| ≤ 4 * r * h + 4 * B / Z ∧ |(r - 1) * (z / (Z - (z + B))) - 1| ≤ 4 * r * h + 4 * B / Z := by
  have p0 : 0 < Z - z := by linarith
  set q := (r - 1) * (z / (Z - z)) with hq
  have q0 : 0 ≤ q := mul_nonneg (by linarith) (by positivity)
  have q2 : q ≤ 2 := by linarith [(abs_le.1 h1).2]
  have key : ∀ w : ℝ, Z / 2 ≤ w → q * (B / w) ≤ 4 * B / Z := by
    intro w hw
    have : B / w ≤ B / (Z / 2) := div_le_div_of_nonneg_left hB (by positivity) hw
    have w0 : 0 < w := by linarith
    calc q * (B / w) ≤ 2 * (B / (Z / 2)) := mul_le_mul q2 this (by positivity) (by norm_num)
      _ = _ := by field_simp; ring
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  constructor
  · have p1 : 0 < Z - (z - B) := by linarith
    have e : (r - 1) * (z / (Z - (z - B))) = q - q * (B / (Z - (z - B))) := by rw [hq]; field_simp; ring
    have k := key (Z - (z - B)) (by linarith)
    have k0 : 0 ≤ q * (B / (Z - (z - B))) := by positivity
    rw [e, abs_le]; constructor <;> linarith [(by positivity : 0 ≤ 4 * B / Z)]
  · have p1 : 0 < Z - (z + B) := by linarith
    have e : (r - 1) * (z / (Z - (z + B))) = q + q * (B / (Z - (z + B))) := by rw [hq]; field_simp; ring
    have k := key (Z - (z + B)) (by linarith)
    have k0 : 0 ≤ q * (B / (Z - (z + B))) := by positivity
    rw [e, abs_le]; constructor <;> linarith [(by positivity : 0 ≤ 4 * B / Z)]

theorem x_num {r D M k W θ δ : ℝ} (hr : 3 ≤ r) (hD : 0 < D) (hM : 0 < M) (k0 : 0 ≤ k) (hk : k ≤ M) (W0 : 0 ≤ W) (hW : W ≤ δ * D ^ 2) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hθ : |θ| ≤ 14 * r * δ) :
    1 / (2 * D ^ 2) * (k * (16 * r ^ 2 * W / (1 / (4 * r) * M) + 8 * θ ^ 2 * D ^ 2 / M)) ≤ (2 ^ 5 * r ^ 2) ^ 2 * δ := by
  have t2 : θ ^ 2 ≤ 196 * r ^ 2 * δ := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hθ 2).trans ?_
    have : δ ^ 2 ≤ δ := by nlinarith
    calc (14 * r * δ) ^ 2 = 196 * r ^ 2 * δ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e : 1 / (2 * D ^ 2) * (k * (16 * r ^ 2 * W / (1 / (4 * r) * M) + 8 * θ ^ 2 * D ^ 2 / M)) = k / M * (32 * r ^ 3 * (W / D ^ 2) + 4 * θ ^ 2) := by
    field_simp; ring
  have w1 : W / D ^ 2 ≤ δ := by rw [div_le_iff₀ (by positivity)]; exact hW
  have k1 : k / M ≤ 1 := by rw [div_le_one hM]; exact hk
  rw [e]
  have x0 : 0 ≤ 32 * r ^ 3 * (W / D ^ 2) + 4 * θ ^ 2 := by positivity
  refine (mul_le_of_le_one_left x0 k1).trans ?_
  have r3 : 3 * (r ^ 3 * δ) ≤ r * (r ^ 3 * δ) := mul_le_mul_of_nonneg_right hr (by positivity)
  have r2 : 9 * (r ^ 2 * δ) ≤ r ^ 2 * (r ^ 2 * δ) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have w2 : 32 * r ^ 3 * (W / D ^ 2) ≤ 32 * r ^ 3 * δ := by gcongr
  nlinarith

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- from the characteristic function to the distances from the integers, on one side -/
theorem side45 {I : Finset (Fin n)} (hI : IsSide n m I) {k : ℕ} (hk0 : 0 < k) {i j : Fin k → Fin n} (hi : ∀ s, i s ∈ I) (hj : ∀ s, j s ∈ I) (inj : Function.Injective i)
    (inj' : Function.Injective j) (dis : ∀ s s', i s ≠ j s') {c : Fin n → ℝ} {D E δ : ℝ} (hr : 3 ≤ (r : ℝ)) (hD : 1 ≤ D) (hc : ∑ x ∈ I, c x = 0) (hq : ∑ x ∈ I, c x ^ 2 ≤ D ^ 2)
    (hM : 32 * D ^ 2 ≤ I.card) (hM' : D ^ 2 ≤ δ * I.card) (hk : (I.card : ℝ) / (16 * r) ≤ k) (E0 : 0 ≤ E)
    (hδ : 1 - E ≤ avg n m fun σ => ∑ A : Finset (Fin k), Sc.wt (1 / (2 * D ^ 2)) A * Real.cos (2 * Real.pi * Sc.dl c i j σ A)) :
    ∑ x ∈ I, Sc.dz (c x) ≤ (288 * r * E + 96 * δ) * D ^ 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have D0 : 0 < D := by linarith
  have D2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have M0 : (0 : ℝ) < I.card := by linarith
  set q := ∑ x ∈ I, c x ^ 2 with hqd
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have key := Sc.lattice hI hi hj inj inj' dis (q := q) (p := 1 / (2 * D ^ 2)) hc rfl (by linarith) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) hδ
  rw [Fintype.card_fin] at key
  refine key.trans ?_
  have kr : (0 : ℝ) < k := by exact_mod_cast hk0
  have a1 : (I.card : ℝ) / k ≤ 16 * r := by
    rw [div_le_iff₀ (by positivity)] at hk ⊢; linarith
  have a2 : (1 + 16 * (1 / (2 * D ^ 2)) * q) / (1 / (2 * D ^ 2)) ≤ 18 * D ^ 2 := by
    have : (1 + 16 * (1 / (2 * D ^ 2)) * q) / (1 / (2 * D ^ 2)) = 2 * D ^ 2 + 16 * q := by field_simp
    rw [this]; linarith
  have a3 : 96 * q ^ 2 / I.card ≤ 96 * δ * D ^ 2 := by
    rw [div_le_iff₀ M0]
    have : q ^ 2 ≤ D ^ 2 * D ^ 2 := by rw [sq]; exact mul_le_mul hq hq q0 (by positivity)
    have := mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ D ^ 2)
    linarith
  have a4 : (I.card : ℝ) / k * ((1 + 16 * (1 / (2 * D ^ 2)) * q) / (1 / (2 * D ^ 2)) * E) ≤ 16 * r * (18 * D ^ 2 * E) := by gcongr
  linarith

theorem floor_bounds {M r : ℝ} (hr : 0 < r) (hM : 16 * r ≤ M) : ((⌊M / (8 * r)⌋₊ : ℕ) : ℝ) ≤ M / (8 * r) ∧ M / (16 * r) ≤ ((⌊M / (8 * r)⌋₊ : ℕ) : ℝ) ∧ 0 < ⌊M / (8 * r)⌋₊ := by
  have M0 : 0 < M := by nlinarith
  have h1 : 2 ≤ M / (8 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 := Nat.lt_floor_add_one (M / (8 * r))
  have e : M / (16 * r) = M / (8 * r) / 2 := by field_simp; ring
  refine ⟨Nat.floor_le (by positivity), by rw [e]; linarith, Nat.floor_pos.2 (by linarith)⟩

end Last
