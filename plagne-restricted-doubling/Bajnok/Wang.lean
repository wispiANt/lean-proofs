module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
namespace Bajnok.Wang

variable {K : Type*} [Field K] {d : ℕ} {c : Fin d → K}

/-- Exponential sequences with frequencies indexed by the restricted products. -/
def ExpSeq (c : Fin d → K) (F : ℤ → K) :=
  ∃ w : Fin d → K, ∀ i : ℤ, F i = ∑ r, w r * c r ^ i

lemma vanish (inj : Function.Injective c) (nz : ∀ r, c r ≠ 0)
    {F : ℤ → K} (hF : ExpSeq c F) (s : ℤ)
    (h : ∀ i, s ≤ i → i < s + d → F i = 0) : ∀ i, F i = 0 := by
  obtain ⟨w, hw⟩ := hF
  have e : (fun r => w r * c r ^ s) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro i
    rw [← h (s + i.val) (by omega) (by omega), hw]
    apply sum_congr rfl
    intro r _
    rw [zpow_add₀ (nz r), zpow_natCast, mul_assoc]
  have wz (r) : w r = 0 :=
    (mul_eq_zero.mp (congrFun e r)).resolve_right (zpow_ne_zero _ (nz r))
  intro i
  simp [hw,wz]

lemma subtract_shift (nz : ∀ r, c r ≠ 0) {F H : ℤ → K}
    (hf : ExpSeq c F) (hh : ExpSeq c H) (a : K) (t : ℤ) :
    ExpSeq c (fun i => F i - a * H (i+t)) := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨v,hv⟩ := hh
  refine ⟨fun r => w r - a * (v r * c r ^ t), fun i => ?_⟩
  dsimp only
  rw [hw,hv,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [add_comm i t,zpow_add₀ (nz r),sub_mul]
  simp only [mul_assoc]

/-- Wang (2.6), with k = j - 1 and s = 2 - a.  The last nonzero pivot
follows from Vandermonde uniqueness. Cancel the next entry of F to enlarge
its initial zero interval, padding the coefficient list when k exceeds d. -/
theorem span_shifts (inj : Function.Injective c) (nz : ∀ r, c r ≠ 0)
    {H : ℤ → K} (hh : ExpSeq c H) (nontriv : ∃ i, H i ≠ 0) (s : ℤ)
    (zeros : ∀ i, s < i → i < s + d → H i = 0)
    (k : ℕ) {F : ℤ → K} (hf : ExpSeq c F)
    (initial : ∀ i, s ≤ i → i < s + d - k → F i = 0) :
    ∃ w : ℕ → K, ∀ i, F i = ∑ t ∈ range k, w t * H (i + t + 1) := by
  have pivot : H (s+d) ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := nontriv
    apply hi
    apply vanish inj nz hh (s+1) _ i
    intro j hj hj'
    rcases lt_or_eq_of_le (show j ≤ s+d by omega) with l | rfl
    · exact zeros _ (by omega) l
    exact h
  induction k generalizing F with
  | zero =>
    refine ⟨0, fun i => ?_⟩
    simpa using vanish inj nz hf s (by simpa using initial) i
  | succ k ih =>
    let a := F (s+d-k-1) / H (s+d)
    have small : ∀ i, s ≤ i → i < s+d-k →
        F i - a * H (i + (k+1 : ℤ)) = 0 := by
      intro i hi hi'
      by_cases e : i = s+d-k-1
      · rw [show i + (k+1 : ℤ) = s+d by omega, e]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ pivot).symm
      rw [initial i hi (by omega),zeros _ (by omega) (by omega),mul_zero,sub_zero]
    obtain ⟨w,hw⟩ := ih (subtract_shift nz hf hh a (k+1)) small
    refine ⟨fun t => if t = k then a else w t, fun i => ?_⟩
    rw [sum_range_succ]
    simp only [↓reduceIte]
    have eq := hw i
    rw [← add_assoc] at eq
    rw [sub_eq_iff_eq_add.mp eq]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [ite_eq_right (ne_of_lt (mem_range.mp ht))]

end Bajnok.Wang
#print axioms Bajnok.Wang.span_shifts
