module

public import TreeSwitchZero.OrderNineteenBounds
public import TreeSwitchZero.OrderNineteenFactors
public import TreeSwitchZero.BatchCoverage
public import TreeSwitchZero.EnumerationSlice

@[expose] public section


/-! At order nineteen there is no admissible characteristic polynomial.
The two matching estimates at 1000 fall strictly between consecutive
multiples of the simultaneous divisor there. -/
namespace TreeSwitchZero.Enumeration
open Classification Visibility Finset Nineteen
open scoped Classical

private def D : ℤ := 999985000091999702000548999424000324999914000008000

theorem not_nineteen (t : Shape) (ho : order t = 19) : ¬ Passes 19 (model t) := by
  intro hp
  have div := passes_product hp 1000 univ
    (fun i _ => (show ∀ j, Needed 19 j by unfold Needed; decide +kernel) i)
  have product : (∏ i, value (coeffs i) 1000) = D := by decide +kernel
  rw [product] at div
  obtain ⟨k,hk⟩ := div
  have eq : (score (1000 : ℚ) t).1 = (D : ℚ) * (k : ℚ) := by
    have h := congrArg Prod.fst (score_map (Int.castRingHom ℚ) 1000 t)
    simpa [hk] using h.symm
  have b := bounds t ho.le
  rw [ho,eq] at b
  have l : (999996 : ℚ) < k := by
    have h := b.lo
    norm_num [edges,eps,D] at h
    linarith only [h]
  have u : (k : ℚ) < 999997 := by
    have h := b.hi
    norm_num [edges,left,pairs,eps,D] at h
    linarith only [h]
  have l' : 999996 < k := by exact_mod_cast l
  have u' : k < 999997 := by exact_mod_cast u
  omega

theorem order19 : OrderCheck 19 := by
  intro t ht _ hp
  exact (not_nineteen t (generate_spec (List.mem_filter.mp ht).1).1 hp).elim

end TreeSwitchZero.Enumeration
