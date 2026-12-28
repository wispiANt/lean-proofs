module

public import Joined.RankTail
public import Joined.TailExtension

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The strict upper tail as a sum over natural positive offsets. -/
theorem upper_eq_sum_nat_rank_mass {a : Parameters} (b : Split a) (D : Family a.n) (k : ℕ) :
    b.upper D k = ∑ j ∈ Ioc k b.g, b.W j * b.p D j := by
  classical
  have he : Ioc (k : ℤ) (b.g : ℤ) = (Ioc k b.g).image Int.ofNat := by
    ext j
    simp only [mem_Ioc, mem_image]
    constructor
    · rintro ⟨hl, hu⟩
      have hj : 0 ≤ j := (Int.natCast_nonneg _).trans hl.le
      refine ⟨j.toNat, ?_, Int.toNat_of_nonneg hj⟩
      have h := Int.toNat_of_nonneg hj
      exact ⟨by omega, by omega⟩
    · rintro ⟨x, ⟨hl, hu⟩, rfl⟩
      have h₁ : (k : ℤ) < (x : ℤ) := by exact_mod_cast hl
      have h₂ : (x : ℤ) ≤ (b.g : ℤ) := by exact_mod_cast hu
      exact ⟨h₁, h₂⟩
  rw [upper_eq_sum_rank_mass, he]
  exact sum_image (g := Int.ofNat) (fun x _ y _ h => Int.ofNat_inj.mp h)

/-- Beyond J, the sum of the masses is at most the mass at J itself
when each subsequent mass decreases by a factor of at least two. -/
theorem upper_le_endpoint_mass {a : Parameters} (b : Split a) (D : Family a.n)
    (J : ℕ) (hJ : J ≤ b.g)
    (hstep : ∀ j : ℕ, J ≤ j →
      b.W (j + 1 : ℕ) * b.p D (j + 1 : ℕ) ≤ (b.W j * b.p D j) / 2) :
    b.upper D J ≤ b.W J * b.p D J := by
  let w (j : ℕ) := b.W j * b.p D j
  have hsum := geometric_remainder w J hstep (b.g - J) (J + 1) (by omega)
  rw [upper_eq_sum_nat_rank_mass]
  have hI : Ioc J b.g = Ico (J + 1) (b.g + 1) := by ext j; simp
  rw [hI, sum_Ico_eq_sum_range, show b.g + 1 - (J + 1) = b.g - J by omega]
  change ∑ k ∈ range (b.g - J), w (J + 1 + k) ≤ w J
  have hn : 0 ≤ w (J + 1) := by unfold w Split.W Split.p; positivity
  refine hsum.trans ?_
  calc
    _ ≤ 2 * w (J + 1) * 1 := mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ w J := by have h := hstep J le_rfl; dsimp only [w] at h ⊢; linarith

/-- The pointwise estimates in the comparison window sum to a bound
by the lower tail of the rank at its left edge. The endpoint term
charges the geometric remainder once. -/
theorem upper_from_comparison_window {a : Parameters} (b : Split a) (D : Family a.n)
    (shift L J : ℕ) (hr : 2 ≤ a.r) (hL : shift < L) (hLJ : L ≤ J) (hJ : J ≤ b.g)
    (hidx : comparisonIndex a.r shift J ≤ b.K)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hpoint : ∀ j ∈ Icc L J,
      b.W j * b.p D j ≤ factor *
        (b.W (-(comparisonIndex a.r shift j : ℤ)) * b.reject D (comparisonIndex a.r shift j)))
    (hstep : ∀ j : ℕ, J ≤ j →
      b.W (j + 1 : ℕ) * b.p D (j + 1 : ℕ) ≤ (b.W j * b.p D j) / 2) :
    b.upper D (L - 1) ≤ factor * (a.r : ℝ) *
      b.lowerMissing D (comparisonIndex a.r shift L) := by
  classical
  let w (j : ℕ) := b.W j * b.p D j
  let d (l : ℕ) := b.W (-(l : ℤ)) * b.reject D l
  let A := Icc (comparisonIndex a.r shift L) (comparisonIndex a.r shift J)
  let B := Icc (comparisonIndex a.r shift L) b.K
  have hd (l : ℕ) : 0 ≤ d l := by unfold d Split.W Split.reject; positivity
  have hsub : A ⊆ B := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans hidx⟩
  have hsum : (∑ l ∈ A, d l) ≤ ∑ l ∈ B, d l :=
    sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hd l)
  have hwin := tail_sum_window a.r shift L J hr hL w d hf hd hpoint
  have hsplit : b.upper D (L - 1) = (∑ j ∈ Icc L J, w j) + b.upper D J := by
    rw [upper_eq_sum_nat_rank_mass, upper_eq_sum_nat_rank_mass]
    have hsplit' : Ioc (L - 1) b.g = Icc L J ∪ Ioc J b.g := by ext x; simp; omega
    rw [hsplit', sum_union (disjoint_left.mpr (fun x hx hy =>
      (not_lt_of_ge (mem_Icc.mp hx).2) (mem_Ioc.mp hy).1))]
  have hJmem : comparisonIndex a.r shift J ∈ A := by
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), le_rfl⟩
  have hJmass : w J ≤ factor * ∑ l ∈ B, d l :=
    (hpoint J (mem_Icc.mpr ⟨hLJ, le_rfl⟩)).trans
      (mul_le_mul_of_nonneg_left
        ((single_le_sum (fun l _ => hd l) hJmem).trans hsum) hf)
  rw [hsplit, lowerMissing_eq_sum_rank_mass]
  change (∑ j ∈ Icc L J, w j) + b.upper D J ≤ factor * (a.r : ℝ) * ∑ l ∈ B, d l
  have hwindow : (∑ j ∈ Icc L J, w j) ≤ factor * ((a.r - 1 : ℕ) : ℝ) * ∑ l ∈ B, d l :=
    hwin.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hend : b.upper D J ≤ w J := upper_le_endpoint_mass b D J hJ hstep
  rw [Nat.cast_sub (show 1 ≤ a.r by omega)] at hwindow
  push_cast at hwindow
  linarith only [hwindow, hJmass, hend]

end WindowRanks
