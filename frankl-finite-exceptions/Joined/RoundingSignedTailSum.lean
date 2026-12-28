module

public import Joined.RoundingPolynomialTailSum

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The positive and nonpositive ranks each cost one tail sum;
the bound holds for any subset of a symmetric finite clip. -/
theorem rounding_signed_tail_sum (S C : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (N : ℕ) (J : Finset ℤ) (hJ : J ⊆ Icc (-(N : ℤ)) (N : ℤ))
    (a : ℤ → ℝ) (hA : ∀ z ∈ J, a z ∈ Set.Icc 0 1)
    (hTail : ∀ z ∈ J, S ≤ |(z : ℝ)| → a z ≤ C*(S/|(z : ℝ)|)^2) :
    (∑ z ∈ J, a z) ≤ 4*(1+2*C)*S := by
  classical
  let b (z : ℤ) := if z ∈ J then a z else 0
  have hb (z : ℤ) : b z ∈ Set.Icc 0 1 := by
    by_cases hz : z ∈ J
    · simpa only [b,if_pos hz] using hA z hz
    · simp [b,hz]
  have hbt (z : ℤ) (hz : S ≤ |(z : ℝ)|) : b z ≤ C*(S/|(z : ℝ)|)^2 := by
    by_cases he : z ∈ J
    · simpa only [b,if_pos he] using hTail z he hz
    · simp only [b,if_neg he]
      positivity
  have hSum : (∑ z ∈ J, a z) = ∑ z ∈ Icc (-(N : ℤ)) (N : ℤ), b z := by
    rw [← sum_subset hJ (fun z _ hz => if_neg hz)]
    exact sum_congr rfl (fun z hz => (if_pos hz).symm)
  let A := Icc (-(N : ℤ)) 0
  let B := Ioc (0 : ℤ) (N : ℤ)
  have hUnion : A ∪ B = Icc (-(N : ℤ)) (N : ℤ) := by
    ext z
    simp only [A,B,mem_union,mem_Icc,mem_Ioc]
    omega
  have hDis : Disjoint A B := disjoint_left.mpr (fun z hA' hB' =>
    (not_lt_of_ge (mem_Icc.mp hA').2) (mem_Ioc.mp hB').1)
  have hA' : (∑ z ∈ A, b z) = ∑ j ∈ range (N+1), b (-(j : ℤ)) := by
    refine sum_nbij' (fun z => (-z).toNat) (fun j => -(j : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have hh := mem_Icc.mp hz
      exact mem_range.mpr (by omega)
    · intro j hj
      have hh := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro z hz
      have hh := mem_Icc.mp hz
      omega
    · intro j _
      omega
    · intro z hz
      have hh := mem_Icc.mp hz
      rw [show -(((-z).toNat : ℕ) : ℤ) = z by omega]
  have hB' : (∑ z ∈ B, b z) = ∑ j ∈ range N, b ((j : ℤ)+1) := by
    refine sum_nbij' (fun z => (z-1).toNat) (fun j => (j : ℤ)+1) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have hh := mem_Ioc.mp hz
      exact mem_range.mpr (by omega)
    · intro j hj
      have hh := mem_range.mp hj
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro z hz
      have hh := mem_Ioc.mp hz
      omega
    · intro j _
      omega
    · intro z hz
      have hh := mem_Ioc.mp hz
      rw [show (((z-1).toNat : ℕ) : ℤ)+1 = z by omega]
  rw [hSum,← hUnion,sum_union hDis,hA',hB']
  have hL := rounding_quadratic_tail_sum S C hS hC (N+1)
    (fun j => b (-(j : ℤ))) (fun _ => hb _) (fun j hj => by
      simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
        using hbt (-(j : ℤ)) (by simpa using hj))
  have hR := rounding_quadratic_tail_sum S C hS hC N
    (fun j => b ((j : ℤ)+1)) (fun _ => hb _) (fun j hj => by
      have hPos : 0 < (j : ℝ)+1 := by positivity
      have hJ₀ : 0 < (j : ℝ) := zero_lt_one.trans_le (hS.trans hj)
      have H : S ≤ |(((j : ℤ)+1 : ℤ) : ℝ)| := by
        push_cast
        rw [abs_of_pos hPos]
        linarith
      refine (hbt _ H).trans ?_
      push_cast
      rw [abs_of_pos hPos]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (zero_le_one.trans hS) hJ₀ (by linarith)) 2) hC)
  linarith only [hL,hR]

end WindowRanks
