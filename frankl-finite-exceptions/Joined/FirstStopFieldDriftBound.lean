module

public import Joined.CutoffFieldTelescoping

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The weighted central-field replacement has the square of the clip
width as its cost. The two terms are the average drift across the
path to rank zero and the conditional drift at the single adjacent step. -/
theorem expected_stopped_field_difference_of_drift {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (T : Ω → ℤ) (F : ℤ → Ω → ℝ) (M : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hT : ∀ a, T a ∈ Icc (-(M : ℤ)) M)
    (hAdjacent : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      |∑ x, w x*((if i ≤ T x then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0))*
        (F i x - F (i-1) x)| ≤ D)
    (hCentral : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      |∑ x, w x*((if i ≤ T x then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0))*
        (F i x-F 0 x)| ≤ (M : ℝ)*D) :
    |∑ x, w x*(T x : ℝ)*(F (T x) x-F 0 x)| ≤ 4*(M : ℝ)^2*D := by
  classical
  let E (i : ℤ) (x : Ω) := w x*((if i ≤ T x then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0))
  have H := expected_stopped_field_error w T F (fun _ => 2*(M : ℝ)*D)
    (-(M : ℤ)) M (by omega) (by omega) hT
  refine (H (fun i hi => ?_)).trans ?_
  · change |∑ x, E i x*((i : ℝ)*(F i x-F 0 x)-((i-1 : ℤ) : ℝ)*(F (i-1) x-F 0 x))| ≤ _
    have hPoint (x : Ω) :
        (i : ℝ)*(F i x-F 0 x)-((i-1 : ℤ) : ℝ)*(F (i-1) x-F 0 x) =
          (F i x-F 0 x)+((i-1 : ℤ) : ℝ)*(F i x-F (i-1) x) := by
      push_cast
      ring
    simp only [hPoint,mul_add,sum_add_distrib,mul_left_comm (E i _),← mul_sum]
    have hi' := mem_Ioc.mp hi
    have hI : |((i-1 : ℤ) : ℝ)| ≤ (M : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast (abs_le.mpr ⟨by omega,by omega⟩ : |i-1| ≤ (M : ℤ))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hStep : |∑ x, E i x*(F i x-F (i-1) x)| ≤ D := hAdjacent i hi
    have hC : |∑ x, E i x*(F i x-F 0 x)| ≤ (M : ℝ)*D := hCentral i hi
    linarith only [hC,mul_le_mul hI hStep (abs_nonneg _) (Nat.cast_nonneg M)]
  · simp only [sum_const,nsmul_eq_mul,Int.card_Ioc]
    have h : (((M : ℤ)- -(M : ℤ)).toNat : ℝ) = 2*(M : ℝ) := by
      exact_mod_cast (by omega : ((M : ℤ)- -(M : ℤ)).toNat = 2*M)
    rw [h]
    ring_nf
    exact le_rfl

end WindowRanks
