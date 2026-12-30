module
public import SignBounds.Walsh
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

def lap (f : Cube n → ℝ) (x : Cube n) := ∑ i, diff i f x

theorem lap_sum {ι : Type} [Fintype ι] (g : ι → Cube n → ℝ) (x : Cube n) :
    lap (fun y => ∑ i, g i y) x = ∑ i, lap (g i) x := by
  unfold lap diff
  rw [Finset.sum_comm (f := fun i j => (g i x - g i (flip j x))/2)]
  simp only [← Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]

theorem lap_pair (i j : Fin n) (b : ℝ) (x : Cube n) :
    lap (fun y => sign (y i) * b * sign (y j)) x =
    2 * (sign (x i) * b * sign (x j) - if i = j then b else 0) := by
  by_cases hij : i = j
  · subst j
    have h (t : Bool) : sign t * b * sign t = b := by cases t <;> simp [sign]
    simp [lap, diff, h]
  · have h (k : Fin n) :
        diff k (fun y => sign (y i) * b * sign (y j)) x =
        (if i = k then sign (x i) * b * sign (x j) else 0) +
        (if j = k then sign (x i) * b * sign (x j) else 0) := by
      have hn (t : Bool) : sign (!t) = -sign t := by cases t <;> simp [sign]
      by_cases hi : i = k
      · subst k
        simp [diff, flip, Ne.symm hij, hn]
      · by_cases hj : j = k
        · subst k
          simp [diff, flip, hij, hn]
        · simp [diff, flip, hi, hj]
    simp [lap, h, Finset.sum_add_distrib, hij, two_mul]

theorem eigen (B : Mat n) (x : Cube n) :
    lap (centered B) x = 2 * centered B x := by
  have h : lap (centered B) x = lap (form B) x := by
    simp [lap, diff, centered]
  rw [h]
  unfold centered form
  simp_rw [lap_sum, lap_pair, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Matrix.trace, Matrix.diag]

theorem pair_diff (f g : Cube n → ℝ) (i : Fin n) :
    ∑ x, diff i f x * diff i g x = ∑ x, f x * diff i g x := by
  have h : ∑ x, f (flip i x) * diff i g x = ∑ x, -(f x * diff i g x) := by
    apply Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i))
    intro x
    simp [diff, flip_twice]; ring
  simp_rw [show ∀ x, diff i f x * diff i g x =
      (f x * diff i g x - f (flip i x) * diff i g x) * (2:ℝ)⁻¹ from
      fun x => by unfold diff; ring]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, h, Finset.sum_neg_distrib]
  ring

theorem energy_upper (B : Mat n) :
    ∑ i, ∑ x, diff i (fun y => max (centered B y) 0) x ^ 2 ≤
      2 * ∑ x, max (centered B x) 0 ^ 2 := by
  let f := fun x => max (centered B x) 0
  have edge (a b : ℝ) :
      ((max a 0 - max b 0)/2)^2 ≤ ((max a 0 - max b 0)/2)*((a-b)/2) := by
    rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
      simp [ha, hb] <;> nlinarith
  calc
    _ ≤ ∑ i, ∑ x, diff i f x * diff i (centered B) x :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => edge _ _
    _ = _ := by
      simp_rw [pair_diff]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, ← lap, eigen]
      unfold f
      rcases le_total (centered B x) 0 with h|h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring

theorem mean_zero (B : Mat n) : ∑ x, centered B x = 0 := by
  have h (i : Fin n) : ∑ x, diff i (centered B) x = 0 := by
    have hh := pair_diff (fun _ => 1) (centered B) i
    simp [diff] at hh ⊢
    exact hh.symm
  have hs : ∑ x, lap (centered B) x = 0 := by
    unfold lap
    rw [Finset.sum_comm]
    simp [h]
  simp_rw [eigen, ← Finset.mul_sum] at hs
  linarith

theorem strict_budget {b m p E W : ℝ}
    (hb : 0 < b) (hc : m^2 ≤ p*b)
    (hl : 4*(b-m^2) ≤ E+2*W) (hp : 2*W ≤ 3/4*E) (hu : E ≤ 2*b) :
    1/8 ≤ p ∧ (p = 1/8 → m^2 = p*b ∧ E = 2*b ∧ 2*W = 3/4*E) := by
  constructor
  · apply le_of_mul_le_mul_right _ hb
    linarith
  · intro he
    subst p
    exact ⟨by linarith, by linarith, by linarith⟩

end QuadraticSigns
