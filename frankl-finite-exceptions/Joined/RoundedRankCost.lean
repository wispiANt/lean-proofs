module

public import Joined.ArtificialRankRounding

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- Charging every lost rank to its rounded pool rank gives the
per-row reduction in the first step of §31.3. -/
theorem rounded_rank_cost (b : ℤ) (hb : 0 < b) (Z I : Finset ℤ)
    (p f : ℤ → ℝ)
    (hmap : ∀ z ∈ Z, (z+b-1)/b ∈ I)
    (hbound : ∀ z ∈ Z, p z ≤ f ((z+b-1)/b))
    (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ z ∈ Z, p z)/(b : ℝ) ≤ ∑ i ∈ I, f i := by
  let g (z : ℤ) := (z+b-1)/b
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply (div_le_iff₀ hb').2
  calc
    _ ≤ ∑ z ∈ Z, f (g z) := sum_le_sum hbound
    _ = ∑ i ∈ I, ∑ z ∈ Z with g z = i, f i :=
      (sum_fiberwise_of_maps_to' hmap f).symm
    _ ≤ ∑ i ∈ I, (b:ℝ) * f i := by
      apply sum_le_sum
      intro i hi
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf i hi)
      have h := artificial_rank_rounding_fiber b i hb Z
      have hh : ((Z.filter fun z => g z = i).card : ℝ) ≤ (b.toNat : ℝ) := by
        exact_mod_cast h
      exact hh.trans_eq (by exact_mod_cast Int.toNat_of_nonneg hb.le)
    _ = _ := by rw [← mul_sum, mul_comm]

end
end Window.Pairs
