module

public import SingleTest
public import EntropyRoot

@[expose] public section

open Set
noncomputable section
namespace TwoColours
namespace Entropy
variable {r : ℕ} (C : Clock r)

/-- Price for the hand estimate. It vanishes on the right branch
where the provisional assignment is already integral. -/
def clockRate (p : ℝ) :=
  if p < C.h p then rate (r-1) p (C.τ p) else 0

lemma clockRate_nn (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ clockRate C p := by
  have ht := C.budget p hp
  have hn : 0 ≤ scale (r-1) p := mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)
  have hf := mul_nonneg hn (sub_nonneg.mpr ht.2)
  unfold clockRate
  split
  · exact div_nonneg (mul_nonneg ht.1.le hn) (zero_le_one.trans (root_spec hf).1)
  · exact le_rfl

lemma clock_ceiling (hr : 2 ≤ r) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (ha : p < C.h p) :
    Ceiling (r-1) (p/(1-p)) (1-C.τ p) (clockRate C p/C.τ p) := by
  rw [clockRate,ite_eq_left ha]
  exact rate_ceiling (by omega) hp (C.budget _ hp)

end Entropy
end TwoColours
