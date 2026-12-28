module

public import Mathlib.Tactic

@[expose] public section

namespace WindowRanks

/-- The target count, using the exact rational slack 4/1000 in
the ceiling of §22.3(1). -/
def shortTargetCount (r s j : ℕ) : ℕ :=
  (1000 * r * s + 4 * r + (1000 * (j + s) - 1)) / (1000 * (j + s))

/-- The common offset of the h targets, using 3/1000 in the floor. -/
def shortTargetOffset (r s h : ℕ) : ℕ :=
  (1000 * (r - h) * s + 3 * r) / (1000 * h)

set_option maxHeartbeats 900000 in
/-- A small number of target rows, each at offset at most j, use
an excess of between .002r and .003r above the complementary
rows at −s. These inequalities include both integer roundings. -/
theorem upper_tail_target_numbers (r s j : ℕ) (hr : 4000 ≤ r) (hs : 1 ≤ s)
    (hj : 4000 * s ≤ j) :
    let h := shortTargetCount r s j
    let u := shortTargetOffset r s h
    let z := h * u - (r - h) * s
    0 < h ∧ 1000 * h ≤ r ∧ u ≤ j ∧
    2 * r ≤ 1000 * z ∧ 1000 * z ≤ 3 * r ∧
    ((h : ℝ) - 1) * (j : ℝ) ≤ (1004 / 1000) * (r : ℝ) * s := by
  let h := shortTargetCount r s j
  let u := shortTargetOffset r s h
  let z := h * u - (r - h) * s
  let N := 1000 * r * s + 4 * r
  let D := 1000 * (j + s)
  have hD : 0 < D := by dsimp [D]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have h₁ : D ≤ N + (D - 1) := by omega
  have hh : 0 < h := by
    change 0 < (N + (D - 1)) / D
    exact Nat.div_pos h₁ hD
  have hre : N ≤ h * D := by
    have hdiv : (N + (D - 1)) / D < h + 1 := by
      change h < h + 1
      omega
    have hp := (Nat.div_lt_iff_lt_mul hD).mp hdiv
    rw [Nat.add_mul, one_mul] at hp
    omega
  have hlt : (h - 1) * D < N := by
    have hp : h * D ≤ N + (D - 1) := Nat.div_mul_le_self _ _
    have he : h * D = (h - 1) * D + D := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hh]
    omega
  have hN' : N ≤ 1004 * r * s := by
    dsimp [N]
    have h := Nat.mul_le_mul_left (4 * r) hs
    rw [Nat.mul_one] at h
    rw [show 1004 * r * s = 1000 * r * s + (4 * r) * s by ring]
    omega
  have hlow : 4001000 * s ≤ D := by
    dsimp [D]
    omega
  have hsmall : 1000 * h ≤ r := by
    have hh' : h - 1 < h := by omega
    have hhS : 4001000 * (h - 1) * s < 1004 * r * s := by
      calc
        _ = (h - 1) * (4001000 * s) := by ring
        _ ≤ (h - 1) * D := Nat.mul_le_mul_left _ hlow
        _ < N := hlt
        _ ≤ _ := hN'
    have hhS' : 4001000 * (h - 1) < 1004 * r := lt_of_mul_lt_mul_right hhS (Nat.zero_le _)
    omega
  have hhr : h ≤ r := by omega
  have hx : (r - h) * s + h * s = r * s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hhr]
  have hau : 1000 * (r - h) * s + 3 * r ≤ 1000 * h * j := by
    change N ≤ h * (1000 * (j + s)) at hre
    have hN' : N = 1000 * (r * s) + 4 * r := by dsimp [N]; ring
    have hu₁ : h * (1000 * (j + s)) = 1000 * h * j + 1000 * (h * s) := by ring
    rw [hN', hu₁] at hre
    have hu₂ : 1000 * (r - h) * s = 1000 * ((r - h) * s) := by ring
    omega
  have hU : u ≤ j := by
    change (1000 * (r - h) * s + 3 * r) / (1000 * h) ≤ j
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 1000 * h)).mpr
    change 1000 * (r - h) * s + 3 * r < (j + 1) * (1000 * h)
    have he : (j + 1) * (1000 * h) = 1000 * h * j + 1000 * h := by ring
    omega
  have hz₁ : 1000 * h * u ≤ 1000 * (r - h) * s + 3 * r := by
    have ht := Nat.div_mul_le_self (1000 * (r - h) * s + 3 * r) (1000 * h)
    change u * (1000 * h) ≤ _ at ht
    convert ht using 1
    ring
  have hz₂ : 1000 * (r - h) * s + 3 * r < 1000 * h * u + 1000 * h := by
    have ht : (1000 * (r - h) * s + 3 * r) / (1000 * h) < u + 1 := by
      change u < u + 1
      omega
    have hu := (Nat.div_lt_iff_lt_mul (by omega : 0 < 1000 * h)).mp ht
    convert hu using 1
    ring
  have hzlo : 2 * r ≤ 1000 * z := by
    have hrw₁ : 1000 * h * u = 1000 * (h * u) := by ring
    have hrw₂ : 1000 * (r - h) * s = 1000 * ((r - h) * s) := by ring
    rw [hrw₁, hrw₂] at hz₂
    change 2 * r ≤ 1000 * (h * u - (r - h) * s)
    omega
  have hzhi : 1000 * z ≤ 3 * r := by
    have hrw₁ : 1000 * h * u = 1000 * (h * u) := by ring
    have hrw₂ : 1000 * (r - h) * s = 1000 * ((r - h) * s) := by ring
    rw [hrw₁, hrw₂] at hz₁
    change 1000 * (h * u - (r - h) * s) ≤ 3 * r
    omega
  have hcost : 1000 * ((h - 1) * j) ≤ 1004 * r * s := by
    calc
      _ = (h - 1) * (1000 * j) := by ring
      _ ≤ (h - 1) * D := Nat.mul_le_mul_left _ (by dsimp [D]; omega)
      _ ≤ _ := hlt.le.trans hN'
  have hreal : (1000 : ℝ) * (((h - 1 : ℕ) : ℝ) * (j : ℝ)) ≤
      1004 * (r : ℝ) * (s : ℝ) := by exact_mod_cast hcost
  rw [Nat.cast_sub hh, Nat.cast_one] at hreal
  exact ⟨hh, hsmall, hU, hzlo, hzhi, by linarith only [hreal]⟩

end WindowRanks
