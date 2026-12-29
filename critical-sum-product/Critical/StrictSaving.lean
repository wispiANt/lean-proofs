module
public import Critical.ShortHead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def savingFactor (r : ℕ) (α : ℝ) := 2+6*gapFactor r α

theorem relative_bound (s : Small α ε) (hp : Parameters p) (b : Admissible p 1 P)
    (h : Estimates α ε η p i j P k) (v : 0 < η) (w : 0 < t) (a : t ≤ 1)
    (y : η ≤ t^2/8) (z : (P 0 i ∅-P 0 j ∅)^2+lossF (1-p i) (P k) i j ≤
      2*t^2*(β ε)^2) :
    |P 0 i ∅-P 0 j ∅|+lossV (1-p i) (P k i) ≤ savingFactor r α*t*β ε := by
  have u := s.bp
  have g := gapFactor_pos r s.ha
  have d : |P 0 i ∅-P 0 j ∅| ≤ 2*t*β ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [z,lossF_nonneg hp (P k) i j,sq_nonneg (t*β ε)]
  have l := h.minority s hp b v.le (B := 2*t^2)
    (by linarith only [z,sq_nonneg (P 0 i ∅-P 0 j ∅)])
  have j' : 2*t^2+4*η ≤ 3*t := by nlinarith
  unfold savingFactor
  linarith only [d,l,mul_le_mul_of_nonneg_right j' (mul_pos g u).le]

theorem strict_saving (r : ℕ) (ha : 0 < α) (v : 0 < η) (w : 0 < t) (a : t ≤ 1)
    (y : η ≤ t^2/8) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Admissible p 1 P → Estimates α ε η p i j P k →
      (|P 0 i ∅-P 0 j ∅|+lossV (1-p i) (P k i))*lossV (1-p i) (P k i) ≤
        savingFactor r α*t*(2*gapFactor r α)*
          (lossF (1-p i) (P k) i j+η*emptyLoss (One.rest i j) (P k)) := by
  have G := gapFactor_pos r ha
  have C : 0 < savingFactor r α := by unfold savingFactor; positivity
  filter_upwards [small_eventually ha,head_saving ha v,
    short_head C (show 0 < t^2/8 by positivity) (show 0 < 1/t by positivity)]
    with ε s q f
  intro k p i j P hp e x b h
  have z := q hp e x b h
  have u := s.bp
  have L : 1 ≤ scale ε := by linarith [s.low]
  have E := sq_sqrt (mul_nonneg s.pos.le (show 0 ≤ scale ε by linarith))
  change (β ε)^2 = ε*scale ε at E
  have H := h.cost_bound s hp
  have V := lossV_nonneg hp b k i
  have B (A) : P k i A ∈ Set.Icc (0:ℝ) 1 := ⟨b.cube.1 k i A,b.cube.2 k i A⟩
  have m : η ≤ 1^2/8 := by nlinarith
  rw [mul_assoc (savingFactor r α*t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (mul_pos C w).le)
  rcases lt_or_ge ((k:ℝ)+t^2/8*scale ε) (length (1-p i) ε) with l|l
  · have d := (length_bounds (hp.omit i) x.2 s.pos L).2.1
    have R := relative_bound s hp b h v zero_lt_one le_rfl m
      (by linarith only [z,mul_le_mul_of_nonneg_left d s.pos.le,E,sq_nonneg (β ε),
        mul_le_mul_of_nonneg_right m (sq_nonneg (β ε)),mul_nonneg (Nat.cast_nonneg k) s.pos.le])
    rw [mul_one] at R
    have T := f (hp.omit i).1 x.2 B ((le_add_of_nonneg_left (abs_nonneg _)).trans R) l
    rw [one_div,inv_mul_le_iff₀ w] at T
    linarith only [mul_le_mul_of_nonneg_right R V,
      mul_le_mul_of_nonneg_left T (mul_pos C u).le]
  have R := relative_bound s hp b h v w a y (by
    linarith only [z,mul_le_mul_of_nonneg_left l s.pos.le,
      mul_le_mul_of_nonneg_right y (sq_nonneg (β ε)),congrArg (fun a => t^2*a) E,
      sq_nonneg (t*β ε)])
  have T := lossV_le (hp.omit i) s B
  linarith only [mul_le_mul_of_nonneg_right R V,
    mul_le_mul_of_nonneg_left T (mul_pos (mul_pos C w) u).le]
end Critical.TwoRow
