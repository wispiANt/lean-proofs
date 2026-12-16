module

public import Gram.Bounds
public import Gram.Transfer

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
variable {d n m : ℕ}

def channel (A : Fin n → Mat d) (X : Mat d) :=
  (n : ℝ)⁻¹ • ∑ i, (A i)ᴴ * X * A i

lemma iid_succ (A : Fin n → Mat d) (m : ℕ) : iid A (m+1) = channel A (iid A m) := by
  simp only [iid, channel, gramSum, ite_true, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, smul_smul, pow_succ, _root_.mul_inv_rev]

lemma channel_mono (A : Fin n → Mat d) : Monotone (channel A) := by
  intro X Y h
  exact smul_le_smul_of_nonneg_left (sum_le_sum fun i _ =>
    star_left_conjugate_le_conjugate h (A i)) (by positivity : 0 ≤ (n : ℝ)⁻¹)

/-- Iterate a one-step estimate on diagonal forms constant on levels.
The comparison only needs the one-step inequality for nonnegative f. -/
lemma level_norm (A : Fin n → Mat d) (level : Fin d → Fin (m+1))
    (U : Mat (m+1)) (hu : ∀ i j, 0 ≤ U i j)
    (step : ∀ f : Fin (m+1) → ℝ, (∀ i, 0 ≤ f i) →
      channel A (diagonal (f ∘ level)) ≤ diagonal ((U *ᵥ f) ∘ level))
    (l : ℕ) {B : ℝ} (hb : 0 ≤ B) (rows : ∀ i, (∑ j, (U^l) i j) ≤ B) :
    ‖iid A l‖ ≤ B := by
  let g (k : ℕ) := (U^k) *ᵥ (fun _ => (1 : ℝ))
  have gstep (k : ℕ) : g (k+1) = U *ᵥ g k := by simp [g, pow_succ', mulVec_mulVec]
  have nn (k : ℕ) (i : Fin (m+1)) : 0 ≤ g k i := by
    induction k generalizing i with
    | zero => simp [g]
    | succ k ih =>
      rw [gstep, mulVec_apply, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hu i j) (ih j)
  have cmp (k : ℕ) : iid A k ≤ diagonal (g k ∘ level) := by
    induction k with
    | zero => simp [g, iid, gramSum, Function.comp_def]
    | succ k ih =>
      rw [iid_succ, gstep]
      exact (channel_mono A ih).trans (step _ (nn k))
  have hi : 0 ≤ iid A l := smul_nonneg (by positivity) (sum_nonneg _ _ _ _)
  apply (norm_iff hi hb).mpr
  refine (cmp l).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    ← sub_nonneg, Matrix.diagonal_sub, nonneg_iff_posSemidef, posSemidef_diagonal_iff]
  intro i
  simpa [g, Matrix.mulVec_apply, dotProduct, sub_nonneg] using rows (level i)

end Gram
