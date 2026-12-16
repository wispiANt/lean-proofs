module

public import Gram.Collect
public import Gram.Iteration

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram

lemma diagonal_form {d : ℕ} (x f : Fin d → ℝ) :
    star x ⬝ᵥ diagonal f *ᵥ x = ∑ z, f z * (x z)^2 := by
  unfold dotProduct
  apply sum_congr rfl
  intro z _
  simp [mulVec_diagonal, sq, mul_left_comm]

lemma channel_le {n d : ℕ} (hn : 0 < n) (A : Fin n → Mat d) (f g : Fin d → ℝ)
    (h : ∀ x : Fin d → ℝ, (∑ i, ∑ z, f z * ((A i *ᵥ x) z)^2) ≤
      n * ∑ z, g z * (x z)^2) :
    channel A (diagonal f) ≤ diagonal g := by
  rw [← sub_nonneg, nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian channel
    simp [transpose_sum, Matrix.mul_assoc]
  intro x
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, diagonal_form, channel,
    smul_mulVec, sum_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sum,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)]
  refine le_trans (le_of_eq ?_) (h x)
  apply sum_congr rfl
  intro i _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, diagonal_form]

def rate (m n : ℕ) := min ((n:ℝ)^(1/3 : ℝ)) (√((n:ℝ)/(n-m+1 : ℕ)))

namespace Strings.Unsigned
open Transfer Transfer.Unsigned
variable {n m h : ℕ}

lemma step_bound (hn : m ≤ n) (hn0 : 0 < n) (f : Fin (m+1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    channel (A n m h) (diagonal (f ∘ idx m ∘ depth)) ≤
      diagonal ((U n m h *ᵥ f) ∘ idx m ∘ depth) :=
  channel_le hn0 _ _ _ (forms hn f hf)

theorem upper (hm : 2 ≤ m) (hn : m ≤ n) (hn' : 1024 ≤ √n) :
    let h := ⌈√n⌉₊
    ‖iid (A n m h) m‖ ≤ exp ((36100+tail)*rate m n) * gain n m h m := by
  intro h
  have hh : 1024 ≤ h := by exact_mod_cast (hn'.trans (Nat.le_ceil (√n)))
  have hp : 0 < gain n m h m := gain_pos hn
  have he (i j : Fin (m+1)) : 0 ≤ U n m h i j :=
    div_nonneg (mul_nonneg ((rates hn hh).entry zero_le_one i j)
      (gain_pos (by omega)).le) (gain_pos (by omega)).le
  apply level_norm (A n m h) (idx m ∘ depth) _ he (step_bound hn (by omega)) m (by positivity)
  intro i
  exact (div_le_iff₀ hp).mp (sharp_rows hn hm hn' i)

end Strings.Unsigned
end Gram
