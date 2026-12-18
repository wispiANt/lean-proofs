module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

noncomputable section
namespace Krivine

def f (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k =>
    if k % 2 = 1 then
      (∏ j ∈ Finset.range (k / 2), (x + 2 * (j : ℝ)) * (y + 2 * (j : ℝ))) /
        (Nat.factorial k : ℝ)
    else 0

def Inverts (x y : ℝ) (c : PowerSeries ℝ) : Prop :=
  PowerSeries.constantCoeff c = 0 ∧
  PowerSeries.subst c (f x y) = PowerSeries.X ∧
  PowerSeries.subst (f x y) c = PowerSeries.X

def Level (c : PowerSeries ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ HasSum (fun n : ℕ => |PowerSeries.coeff (n+1) c| * r^(n+1)) 1

open PowerSeries

theorem forward (x y : ℝ) : constantCoeff (f x y) = 0 ∧ coeff 1 (f x y) = 1 ∧
    coeff 3 (f x y) = x*y/6 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [f, coeff_mk, Nat.factorial]

theorem unique (x y : ℝ) : ∃! c, Inverts x y c := by
  obtain ⟨h0,h1,_⟩ := forward x y
  have hu : IsUnit (coeff 1 (f x y)) := by rw [h1]; exact isUnit_one
  let p := (f x y).substInvOfIsUnit hu
  have hl := subst_substInvOfIsUnit_left (f x y) h0 hu
  refine ⟨p, ⟨by simp [p], subst_substInvOfIsUnit_right _ h0 hu, hl⟩, ?_⟩
  rintro c ⟨hc,hr,_⟩
  have hs := HasSubst.of_constantCoeff_zero' hc
  calc
    c = subst c (subst (f x y) p) := by rw [hl, subst_X hs]
    _ = p := by rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) hs, hr, X_subst]

theorem truncate {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), coeff j (f x y) * coeff n (c^j)) = coeff n (X : PowerSeries ℝ) := by
  rw [← hc.2.1, coeff_subst' (HasSubst.of_constantCoeff_zero' hc.1)]
  symm
  change _ = ∑ j ∈ Finset.range (n+1), coeff j (f x y) • coeff n (c^j)
  apply finsum_eq_sum_of_support_subset
  intro j hj
  rw [Function.mem_support] at hj
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  have hnj : n < j := by omega
  have hz : coeff n (c^j) = 0 := by
    apply coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast hnj : (n : WithTop ℕ) < j)
      (le_order_pow_of_constantCoeff_eq_zero j hc.1)
  apply hj
  rw [hz, smul_zero]

theorem low {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c) :
    coeff 1 c = 1 ∧ coeff 3 c = -(x*y)/6 := by
  have h1 := truncate hc 1
  have h3 := truncate hc 3
  have hz : coeff 0 c = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hc.1]
  norm_num [Finset.sum_range_succ, f, coeff_mk, Nat.factorial, coeff_X] at h1 h3
  refine ⟨h1, ?_⟩
  have hp : coeff 3 (c^3) = 1 := by
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hz, h1]
  rw [hp, mul_one] at h3
  exact (eq_neg_of_add_eq_zero_left h3).trans (neg_div _ _).symm

theorem zero_case {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (h : x*y = 0) : c = X := by
  have he : f x y = X := by
    ext k
    by_cases h1 : k = 1
    · subst k
      rw [(forward x y).2.1, coeff_X, ite_eq_left rfl]
    rw [f, coeff_mk, coeff_X, ite_eq_right h1]
    split
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < k / 2)) (by simpa using h),
        zero_div]
    · rfl
  have hl := hc.2.1
  rw [he, subst_X (HasSubst.of_constantCoeff_zero' hc.1)] at hl
  exact hl

end Krivine
