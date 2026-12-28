module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Joined.Tree.MarkedGain

@[expose] public section

/-! The effect of a weighted set of designations on a linear score, for weights of any sign
pattern (25.2). -/

open Finset LastTools
open scoped BigOperators

namespace WindowShort

variable {α : Type*} [DecidableEq α]

theorem pair_identity (P : Finset α) (y v : α → ℝ) (hy : ∑ x ∈ P, y x = 0) :
    ∑ x ∈ P, ∑ z ∈ P, (y x - y z) * (v x - v z) = 2 * P.card * ∑ x ∈ P, y x * v x := by
  have h (x z : α) : (y x - y z) * (v x - v z) =
      y x * v x + y z * v z - y x * v z - v x * y z := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  rw [hy]; ring

theorem pair_square (P : Finset α) (y : α → ℝ) :
    ∑ x ∈ P, ∑ z ∈ P, (y x - y z)^2 ≤ 2 * P.card * ∑ x ∈ P, (y x)^2 := by
  have h (x z : α) : (y x - y z)^2 = (y x)^2 + (y z)^2 - 2 * (y x * y z) := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  nlinarith [sq_nonneg (∑ x ∈ P, y x)]

/-- Summed form of (25.2). -/
theorem inclusion_sum (P : Finset α) (y w : α → ℝ) (N : ℕ) (hP : P.Nonempty)
    (hy : ∑ x ∈ P, y x = 0) (hw : ∀ x ∈ P, 0 < w x) {B : ℝ} (hB : ∀ x ∈ P, w x ≤ B)
    (hN : N ≤ P.card) (he : (N : ℝ) * B / (∑ x ∈ P, w x) ≤ 1 / 4) :
    let q := (N : ℝ) / ∑ x ∈ P, w x
    ∑ x ∈ P, y x * wincl P w N {x} ≤ q * ∑ x ∈ P, y x * w x +
      3 * (q * B) * q * (∑ x ∈ P, (y x)^2 + ∑ x ∈ P, (w x - 1)^2) := by
  intro q
  have hW : 0 < ∑ x ∈ P, w x := sum_pos hw hP
  obtain ⟨x₀, hx₀⟩ := hP
  have hB₀ : 0 < B := (hw x₀ hx₀).trans_le (hB x₀ hx₀)
  have hq : 0 ≤ q := by positivity
  have hsq : 0 ≤ ∑ x ∈ P, (y x)^2 + ∑ x ∈ P, (w x - 1)^2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rcases N with _ | k
  · simp [q, wincl, wmean]
  have hc : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr ⟨x₀, hx₀⟩
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at he
  have hpair (x) (hx : x ∈ P) (z) (hz : z ∈ P) :
      (y x - y z) * (wincl P w (k + 1) {x} - wincl P w (k + 1) {z}) ≤
        q * ((y x - y z) * (w x - w z)) +
          3 * (q * B) * q * (((y x - y z)^2 + ((w x - 1) - (w z - 1))^2) / 2) := by
    by_cases hxz : x = z
    · subst hxz; simp
    rw [WindowTree.inclusion_difference P w k hx hz hxz]
    obtain ⟨l, u⟩ := WindowTree.inclusionCoefficient_bounds P w k B hw hB hN hx hz hxz he
    have eq₁ : ((k : ℝ) + 1) * B / ∑ x ∈ P, w x = q * B := by
      dsimp only [q]; rw [hcast]; ring
    have eq₂ (t : ℝ) : t * ((k : ℝ) + 1) / ∑ x ∈ P, w x = t * q := by
      dsimp only [q]; rw [hcast]; ring
    rw [eq₁, eq₂] at l u
    set t := WindowTree.inclusionCoefficient P w k x z
    have hqB : 0 ≤ q * B := by positivity
    have ht : |t - q| ≤ 3 * (q * B) * q := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hqB hq]
    have hs : (y x - y z) * (w x - w z) * (t - q) ≤
        |(y x - y z) * (w x - w z)| * (3 * (q * B) * q) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    have hy₂ : |(y x - y z) * (w x - w z)| ≤
        ((y x - y z)^2 + ((w x - 1) - (w z - 1))^2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y x - y z + (w x - w z)),
        sq_nonneg (y x - y z - (w x - w z))]
    have := mul_le_mul_of_nonneg_right hy₂ (show 0 ≤ 3 * (q * B) * q by positivity)
    linarith
  have hsum := sum_le_sum fun x hx => sum_le_sum fun z hz => hpair x hx z hz
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at hsum
  rw [pair_identity P y _ hy, pair_identity P y w hy] at hsum
  have k₁ := pair_square P y
  have k₂ := pair_square P (fun x => w x - 1)
  have h₃ : 2 * (P.card : ℝ) * ∑ x ∈ P, y x * wincl P w (k + 1) {x} ≤
      2 * (P.card : ℝ) * (q * ∑ x ∈ P, y x * w x +
        3 * (q * B) * q * (∑ x ∈ P, (y x)^2 + ∑ x ∈ P, (w x - 1)^2)) := by
    have hE : 0 ≤ 3 * (q * B) * q := by positivity
    have hn : 0 ≤ (P.card : ℝ) * (∑ x ∈ P, (y x)^2 + ∑ x ∈ P, (w x - 1)^2) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) hE
    have := mul_nonneg hE hn
    linarith
  exact le_of_mul_le_mul_left h₃ (by positivity)

end WindowShort
