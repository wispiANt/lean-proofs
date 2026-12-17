module
public import YoungCube.Lattice
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped ENNReal
namespace YoungCube

/-- Every admissible lattice constant dominates the tensor power of the
least scalar constant after taking the square root. -/
theorem lower {d : ℕ} {p q C : ℝ≥0∞} {K : ℝ} (hd : 0 < d) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hK : 1 ≤ K) (hmin : ∀ k : ℝ, Scalar p q k → K ≤ k) (h : Bound d p q C) :
    ENNReal.ofReal (Real.sqrt K) ^ d ≤ C := by
  by_cases ht : C = ⊤
  · rw [ht]
    exact le_top
  let k := (C.toReal ^ 2) ^ ((d : ℝ)⁻¹)
  have hk : 0 ≤ k := by unfold k; positivity
  have hpow : k ^ d = C.toReal ^ 2 := Real.rpow_inv_natCast_pow (sq_nonneg _) hd.ne'
  have hs : Scalar p q k := by
    intro a b c e ha hb hc he
    have hpair (r : ℝ≥0∞) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        0 ≤ pairSq r x y := by
      unfold pairSq
      split <;> positivity
    apply (pow_le_pow_iff_left₀ (by unfold outSq; positivity)
      (mul_nonneg hk (mul_nonneg (hpair p a b ha hb) (hpair q c e hc he))) hd.ne').mp
    rw [mul_pow, hpow]
    exact bound_test hd hp hq h ht a b c e ha hb hc he
  have hK0 := zero_le_one.trans hK
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ENNReal.ofReal_le_iff_le_toReal ht]
  apply (pow_le_pow_iff_left₀ (by positivity) ENNReal.toReal_nonneg two_ne_zero).mp
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hK0, ← hpow]
  exact pow_le_pow_left₀ hK0 (hmin k hs) d

end YoungCube
