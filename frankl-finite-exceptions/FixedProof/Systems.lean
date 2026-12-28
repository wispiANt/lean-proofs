module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Curved
open Finset

/-- The nonlinear functions in the distinguished-row system of compose57 §6
satisfy the sum condition of Theorem 57′ on every zero-sum score vector. -/
theorem system_sum {r : ℕ} (hr : 2 ≤ r) {χ : ℝ → ℝ} (hχ : ConvexOn ℝ Set.univ χ)
    (mono : Monotone fun s => s + χ s) (i : Fin r) (x z : Fin r → ℝ)
    (hx : ∑ j, x j = 0) (hz : ∑ j, z j ≤ 0) :
    (∑ j, if j = i then z j + χ (z j - x j)
      else z j - χ (-(r - 1 : ℝ) * (z j - x j)) / (r - 1 : ℝ)) ≤ 0 := by
  classical
  let b : ℝ := r - 1
  let s := z i - x i
  let σ := ∑ j, z j
  let u : Fin r → ℝ := fun j => -b * (z j - x j)
  have b0 : 0 < b := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [b]
    linarith
  let others := (univ : Finset (Fin r)).erase i
  have bcard : (others.card : ℝ) = b := by
    dsimp [others, b]
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have e1 : ∑ j ∈ others, (1 / b : ℝ) = 1 := by
    rw [sum_const, nsmul_eq_mul, bcard]
    field_simp
  have e2 : ∑ j ∈ others, (z j - x j) = σ - s := by
    have h := add_sum_erase (univ : Finset (Fin r)) (fun j => z j - x j) (mem_univ i)
    have hs : (∑ j : Fin r, (z j - x j)) = σ := by
      rw [sum_sub_distrib, hx, sub_zero]
    rw [hs] at h
    change s + ∑ j ∈ others, (z j - x j) = σ at h
    linarith only [h]
  have avg : ∑ j ∈ others, (1 / b : ℝ) • u j = s - σ := by
    simp only [smul_eq_mul, u]
    calc
      _ = ∑ j ∈ others, -(z j - x j) := by
        apply sum_congr rfl
        intro j _
        field_simp
      _ = s - σ := by rw [sum_neg_distrib, e2]; ring
  have jensen := hχ.map_sum_le (t := others) (w := fun _ => 1 / b) (p := u)
    (fun _ _ => by positivity) e1 (fun _ _ => Set.mem_univ _)
  rw [avg] at jensen
  simp only [smul_eq_mul, one_div, inv_mul_eq_div] at jensen
  have hs : s ≤ s - σ := by dsimp [σ]; linarith only [hz]
  have hm := mono hs
  have decomp :
      (∑ j, if j = i then z j + χ (z j - x j)
        else z j - χ (-(r - 1 : ℝ) * (z j - x j)) / (r - 1 : ℝ)) =
        σ + χ s - ∑ j ∈ others, χ (u j) / b := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [if_pos rfl]
    have h : ∑ j ∈ others, z j = σ - z i := by
      have := add_sum_erase (univ : Finset (Fin r)) z (mem_univ i)
      change z i + ∑ j ∈ others, z j = σ at this
      linarith only [this]
    have he : ∀ j ∈ others, j ≠ i := fun j hj => (mem_erase.mp hj).1
    rw [sum_congr rfl (fun j hj => if_neg (he j hj)), sum_sub_distrib, h]
    change z i + χ s + (σ - z i - ∑ j ∈ others, χ (u j) / b) = _
    ring
  rw [decomp]
  linarith only [jensen, hm]

/-- A cap of one quarter enforces the Gaussian weight inequality in
Proposition 63 when the second normalizer lies above one half. -/
theorem gaussian_weight_cap {a E C D κ : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    (hC : 0 < C) (hC1 : C ≤ 1) (hD : 1 / 2 ≤ D) (hκ1 : κ ≤ 1 / 4) :
    κ * (Real.exp (-4 * a * E) / D) ≤ (Real.exp (-a * E) / C) / 2 := by
  have hD0 : 0 < D := by linarith
  have h1 : Real.exp (-4 * a * E) ≤ Real.exp (-a * E) :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonneg ha hE])
  have iD : 1 / D ≤ (2 : ℝ) := (div_le_iff₀ hD0).mpr (by linarith)
  have h2 : Real.exp (-4 * a * E) / D ≤ 2 * Real.exp (-a * E) := by
    rw [div_eq_mul_one_div, mul_comm (2 : ℝ)]
    exact mul_le_mul h1 iD (by positivity) (by positivity)
  have h3 : Real.exp (-a * E) ≤ Real.exp (-a * E) / C :=
    (le_div_iff₀ hC).mpr (mul_le_of_le_one_right (by positivity) hC1)
  calc
    _ ≤ (1 / 4 : ℝ) * (2 * Real.exp (-a * E)) := mul_le_mul hκ1 h2 (by positivity) (by norm_num)
    _ = Real.exp (-a * E) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h3 (by norm_num)

/-- On another row's cone, the coordinate of that row is far from
the conditional centre determined by the fixed row. -/
theorem cross_cone_separation {x y b α : ℝ} (hb : 0 < b) (hy : |y| ≤ α * |x|) :
    (1 - α / b) * |x| ≤ |x + y / b| := by
  have h := abs_add_le (x + y / b) (-(y / b))
  rw [add_neg_cancel_right, abs_neg, abs_div, abs_of_pos hb] at h
  have hy' := div_le_div_of_nonneg_right hy hb.le
  have e : α * |x| / b = α / b * |x| := by ring
  rw [e] at hy'
  linarith only [h, hy']

end Curved
