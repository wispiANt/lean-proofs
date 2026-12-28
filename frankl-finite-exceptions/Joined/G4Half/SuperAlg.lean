module

public import Mathlib.Algebra.Order.Chebyshev
public import Joined.G4Half.Half
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The algebra and the calculus on a line for the near-half supersolution
`exp(θ log(η - ∑ u_i) + a ∑ u_i² + β)`. -/

open Real Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

set_option maxHeartbeats 1600000 in
/-- The key inequality. `u i` are scores with sum at most zero, `g i j` their gradients. -/
lemma super_algebra {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] {u : ι → ℝ}
    {g : ι → J → ℝ} (hcard : 2 ≤ Fintype.card ι) {α L θ a η : ℝ}
    (hα : α ^ 2 * (1 - 1 / (Fintype.card ι : ℝ)) = 1)
    (hu : ∑ i, u i ≤ 0) (hη : 0 < η) (hg : ∀ i, ∑ j, g i j ^ 2 ≤ L) (hL : 0 ≤ L)
    (hθ0 : 0 < θ) (hθa : θ ≤ a) (hθ4 : θ ≤ 1 / 4) (ha4 : a ≤ 1 / (4 * (Fintype.card ι : ℝ))) :
    θ * (-(∑ i, u i * ∑ j, g i j ^ 2) / 2) / (η - ∑ i, u i) - 3 * L * a * ∑ i, u i ^ 2 +
      a * ∑ i, u i ^ 2 * ∑ j, g i j ^ 2 - L +
      (∑ k : ι, ∑ j, (-(θ * (∑ i, α * cen k i * g i j) ^ 2 / (η - ∑ i, u i) ^ 2) +
        2 * a * (∑ i, (α * cen k i * g i j) ^ 2) +
        (θ * (-∑ i, α * cen k i * g i j) / (η - ∑ i, u i) +
          2 * a * ∑ i, u i * (α * cen k i * g i j)) ^ 2)) / 2 ≤ 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  have hr2 : (2 : ℝ) ≤ r := by rw [hr]; exact_mod_cast hcard
  set S := ∑ i, u i ^ 2 with hS
  set h := η - ∑ i, u i with hh
  have hh0 : 0 < h := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have ha0 : 0 < a := hθ0.trans_le hθa
  have hcs : ∀ i, ∑ k : ι, (α * cen k i) ^ 2 = 1 := by
    intro i; simp only [mul_pow, ← Finset.mul_sum, sum_cen_sq]; exact hα
  have hcs' : ∀ k, ∑ i : ι, (α * cen k i) ^ 2 = 1 := by
    intro k; rw [← hcs k]; exact Finset.sum_congr rfl fun i _ ↦ by simp [cen, eq_comm]
  have hα1 : 1 ≤ α ^ 2 := by
    have h1 : 0 < 1 / r := by positivity
    nlinarith [sq_nonneg α]
  -- mean gradient
  let m : J → ℝ := fun j ↦ (∑ i, g i j) / r
  have hq : ∀ k j, ∑ i, α * cen k i * g i j = α * (g k j - m j) := by
    intro k j
    simp only [cen, m, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hr]
    ring
  set B := ∑ k, ∑ j, (∑ i, α * cen k i * g i j) ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hBd : ∑ i, ∑ j, (g i j - m j) ^ 2 ≤ B := by
    simp only [hB, hq, mul_pow, ← Finset.mul_sum]
    exact le_mul_of_one_le_left
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hα1
  have hm : ∑ j, m j ^ 2 ≤ L := by
    have h1 : ∀ j, m j ^ 2 ≤ (∑ i, g i j ^ 2) / r := by
      intro j
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ g i j)
      rw [Finset.card_univ, ← hr] at h2
      simp only [m, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun i _ ↦ hg i).trans ?_
    simp [← hr, mul_comm]
  -- drift of `h`
  have hdrift : (-(∑ i, u i * ∑ j, g i j ^ 2) / 2) ≤ L * h / 2 + √(L * S * B) := by
    have e1 : ∑ i, u i * ∑ j, g i j ^ 2 =
        ∑ i, u i * (∑ j, (g i j ^ 2 - m j ^ 2)) + (∑ i, u i) * ∑ j, m j ^ 2 := by
      simp only [Finset.sum_sub_distrib, mul_sub, Finset.sum_mul, sub_add_cancel]
    have h1 : -((∑ i, u i) * ∑ j, m j ^ 2) ≤ L * h := by
      have h2 : -(∑ i, u i) * ∑ j, m j ^ 2 ≤ -(∑ i, u i) * L :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      nlinarith
    have h3 : ∀ i, (∑ j, (g i j ^ 2 - m j ^ 2)) ^ 2 ≤ 4 * L * ∑ j, (g i j - m j) ^ 2 := by
      intro i
      have e2 : ∑ j, (g i j ^ 2 - m j ^ 2) = ∑ j, (g i j + m j) * (g i j - m j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [e2]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      have : ∀ j, (g i j + m j) ^ 2 ≤ 2 * g i j ^ 2 + 2 * m j ^ 2 := fun j ↦ by
        nlinarith [sq_nonneg (g i j - m j)]
      refine (Finset.sum_le_sum fun j _ ↦ this j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hg i]
    have h4 : (∑ i, u i * (∑ j, (g i j ^ 2 - m j ^ 2))) ^ 2 ≤ 4 * (L * S * B) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have h5 : ∑ i, (∑ j, (g i j ^ 2 - m j ^ 2)) ^ 2 ≤ 4 * L * B := by
        refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hBd (by positivity)
      calc S * _ ≤ S * (4 * L * B) := mul_le_mul_of_nonneg_left h5 hS0
        _ = _ := by ring
    have h6 : -(∑ i, u i * (∑ j, (g i j ^ 2 - m j ^ 2))) ≤ 2 * √(L * S * B) := by
      have h7 : √((∑ i, u i * (∑ j, (g i j ^ 2 - m j ^ 2))) ^ 2) ≤ √(4 * (L * S * B)) :=
        sqrt_le_sqrt h4
      rw [sqrt_sq_eq_abs, sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        sqrt_sq (by norm_num)] at h7
      exact (neg_le_abs _).trans h7
    rw [e1]; linarith
  -- the summands
  have hw : ∑ k : ι, ∑ j, (∑ i, u i * (α * cen k i * g i j)) ^ 2 ≤ S * (r * L) := by
    have h1 : ∀ k j, (∑ i, u i * (α * cen k i * g i j)) ^ 2 ≤
        S * ∑ i, (α * cen k i) ^ 2 * g i j ^ 2 := by
      intro k j
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
      simp only [mul_pow, hS]
    refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ h1 k j).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hS0
    calc ∑ k : ι, ∑ j, ∑ i, (α * cen k i) ^ 2 * g i j ^ 2
        = ∑ i, ∑ j, g i j ^ 2 := by
          calc _ = ∑ k : ι, ∑ i, (α * cen k i) ^ 2 * ∑ j, g i j ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_comm]; simp only [Finset.mul_sum]
            _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hcs, one_mul]
      _ ≤ r * L := by
          refine (Finset.sum_le_sum fun i _ ↦ hg i).trans (le_of_eq ?_)
          simp [hr]
  have hv : ∑ k : ι, ∑ j, ∑ i, (α * cen k i * g i j) ^ 2 ≤ r * L := by
    calc _ = ∑ i, ∑ j, g i j ^ 2 := by
          calc _ = ∑ k : ι, ∑ i, (α * cen k i) ^ 2 * ∑ j, g i j ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_pow]
            _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hcs, one_mul]
      _ ≤ r * L := by
          refine (Finset.sum_le_sum fun i _ ↦ hg i).trans (le_of_eq ?_)
          simp [hr]
  have hsum : ∑ k : ι, ∑ j, (-(θ * (∑ i, α * cen k i * g i j) ^ 2 / h ^ 2) +
        2 * a * (∑ i, (α * cen k i * g i j) ^ 2) +
        (θ * (-∑ i, α * cen k i * g i j) / h +
          2 * a * ∑ i, u i * (α * cen k i * g i j)) ^ 2) ≤
      -(θ / 2) * (B / h ^ 2) + 2 * a * (r * L) + 8 * a ^ 2 * (S * (r * L)) := by
    have h1 : ∀ k j, (-(θ * (∑ i, α * cen k i * g i j) ^ 2 / h ^ 2) +
        2 * a * (∑ i, (α * cen k i * g i j) ^ 2) +
        (θ * (-∑ i, α * cen k i * g i j) / h +
          2 * a * ∑ i, u i * (α * cen k i * g i j)) ^ 2) ≤
        -(θ / 2) / h ^ 2 * (∑ i, α * cen k i * g i j) ^ 2 +
        2 * a * (∑ i, (α * cen k i * g i j) ^ 2) +
        8 * a ^ 2 * (∑ i, u i * (α * cen k i * g i j)) ^ 2 := by
      intro k j
      set q := ∑ i, α * cen k i * g i j
      set w := ∑ i, u i * (α * cen k i * g i j)
      have h2 : (θ * (-q) / h + 2 * a * w) ^ 2 ≤ 2 * θ ^ 2 * (q ^ 2 / h ^ 2) + 8 * a ^ 2 * w ^ 2 := by
        have e : 2 * θ ^ 2 * (q ^ 2 / h ^ 2) = 2 * (θ * (-q) / h) ^ 2 := by
          field_simp
        rw [e]; nlinarith [sq_nonneg (θ * (-q) / h - 2 * a * w)]
      have h3 : 0 ≤ q ^ 2 / h ^ 2 := by positivity
      have h4 : 2 * θ ^ 2 * (q ^ 2 / h ^ 2) ≤ θ / 2 * (q ^ 2 / h ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) h3
      have e1 : θ * q ^ 2 / h ^ 2 = θ * (q ^ 2 / h ^ 2) := by ring
      have e2 : -(θ / 2) / h ^ 2 * q ^ 2 = -(θ / 2) * (q ^ 2 / h ^ 2) := by ring
      rw [e1, e2]; linarith
    refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ h1 k j).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 : -(θ / 2) / h ^ 2 * B = -(θ / 2) * (B / h ^ 2) := by ring
    rw [← hB, h5]
    have h6 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * a by positivity)
    have h7 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 8 * a ^ 2 by positivity)
    linarith
  have hu2 : ∑ i, u i ^ 2 * ∑ j, g i j ^ 2 ≤ L * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hg i, sq_nonneg (u i)]
  have hdr2 : θ * (-(∑ i, u i * ∑ j, g i j ^ 2) / 2) / h ≤
      θ * L / 2 + θ / 4 * (B / h ^ 2) + θ * (L * S) := by
    rw [div_le_iff₀ hh0]
    have h1 := mul_le_mul_of_nonneg_left hdrift hθ0.le
    have h2 : √(L * S * B) ≤ B / (4 * h) + L * S * h := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 : L * S * B = 4 * (B / (4 * h)) * (L * S * h) := by field_simp
      have h9 : ∀ x y : ℝ, 4 * x * y ≤ (x + y) ^ 2 := fun x y ↦ by nlinarith [sq_nonneg (x - y)]
      rw [h3]; exact h9 _ _
    have h4 : θ * √(L * S * B) ≤ θ * (B / (4 * h) + L * S * h) :=
      mul_le_mul_of_nonneg_left h2 hθ0.le
    have h5 : (θ * L / 2 + θ / 4 * (B / h ^ 2) + θ * (L * S)) * h =
        θ * (L * h / 2) + θ * (B / (4 * h) + L * S * h) := by field_simp; ring
    rw [h5]; linarith
  have ha2 : 4 * (a * r) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ha4; linarith
  have hLS : 0 ≤ L * S := mul_nonneg hL hS0
  have f1 : a ^ 2 * (S * (r * L)) ≤ a / 4 * (L * S) := by
    have : a ^ 2 * (S * (r * L)) = a * (a * r) * (L * S) := by ring
    have h9 : a * (a * r) ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hLS
  have f2 : a * (r * L) ≤ L / 4 := by
    have : a * (r * L) = a * r * L := by ring
    have h9 : a * r * L ≤ 1 / 4 * L := mul_le_mul_of_nonneg_right (by linarith) hL
    rw [this]; linarith
  have f3 : θ * (L * S) ≤ a * (L * S) := mul_le_mul_of_nonneg_right hθa hLS
  have f4 : a * ∑ i, u i ^ 2 * ∑ j, g i j ^ 2 ≤ a * (L * S) :=
    mul_le_mul_of_nonneg_left hu2 ha0.le
  have f5 : θ * L / 2 ≤ L / 8 := by
    have h9 : θ * L ≤ 1 / 4 * L := mul_le_mul_of_nonneg_right hθ4 hL
    linarith
  have e9 : 3 * L * a * S = 3 * (a * (L * S)) := by ring
  rw [e9]
  linarith

/-- First derivative on a line. -/
lemma line_deriv {ι : Type*} [Fintype ι] {u p : ι → ℝ → ℝ} {θ a η β t : ℝ}
    (hu : ∀ i, HasDerivAt (u i) (p i t) t) (hh : 0 < η - ∑ i, u i t) :
    HasDerivAt (fun t ↦ rexp (θ * log (η - ∑ i, u i t) + a * ∑ i, u i t ^ 2 + β))
      (rexp (θ * log (η - ∑ i, u i t) + a * ∑ i, u i t ^ 2 + β) *
        (θ * (-∑ i, p i t) / (η - ∑ i, u i t) + 2 * a * ∑ i, u i t * p i t)) t := by
  have h1 : HasDerivAt (fun t ↦ ∑ i, u i t) (∑ i, p i t) t := HasDerivAt.fun_sum fun i _ ↦ hu i
  have h2 : HasDerivAt (fun t ↦ ∑ i, u i t ^ 2) (∑ i, 2 * (u i t * p i t)) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((hu i).pow 2).congr_deriv (by simp; ring)
  have h3 := ((((h1.const_sub η).log hh.ne').const_mul θ).add (h2.const_mul a)).add_const β
  refine h3.exp.congr_deriv ?_
  rw [← Finset.mul_sum]
  simp only [Pi.add_apply]
  ring

/-- Second derivative on a line. -/
lemma line_deriv2 {ι : Type*} [Fintype ι] {u p : ι → ℝ → ℝ} {q : ι → ℝ} {θ a η β t : ℝ}
    (hu : ∀ i, HasDerivAt (u i) (p i t) t) (hp : ∀ i, HasDerivAt (p i) (q i) t)
    (hh : 0 < η - ∑ i, u i t) :
    HasDerivAt (fun t ↦ rexp (θ * log (η - ∑ i, u i t) + a * ∑ i, u i t ^ 2 + β) *
        (θ * (-∑ i, p i t) / (η - ∑ i, u i t) + 2 * a * ∑ i, u i t * p i t))
      (rexp (θ * log (η - ∑ i, u i t) + a * ∑ i, u i t ^ 2 + β) *
        (θ * (-∑ i, q i) / (η - ∑ i, u i t) -
          θ * (∑ i, p i t) ^ 2 / (η - ∑ i, u i t) ^ 2 +
          2 * a * ∑ i, (p i t ^ 2 + u i t * q i) +
          (θ * (-∑ i, p i t) / (η - ∑ i, u i t) + 2 * a * ∑ i, u i t * p i t) ^ 2)) t := by
  have h0 := line_deriv (θ := θ) (a := a) (β := β) hu hh
  have h1 : HasDerivAt (fun t ↦ ∑ i, u i t) (∑ i, p i t) t := HasDerivAt.fun_sum fun i _ ↦ hu i
  have h2 : HasDerivAt (fun t ↦ ∑ i, p i t) (∑ i, q i) t := HasDerivAt.fun_sum fun i _ ↦ hp i
  have h3 : HasDerivAt (fun t ↦ ∑ i, u i t * p i t) (∑ i, (p i t ^ 2 + u i t * q i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((hu i).mul (hp i)).congr_deriv (by ring)
  have h4 := (((h2.neg.const_mul θ).div (h1.const_sub η) hh.ne').add (h3.const_mul (2 * a)))
  refine (h0.mul h4).congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply, Pi.neg_apply]
  field_simp
  ring

end HalfBound
