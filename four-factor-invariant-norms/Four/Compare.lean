module

public import Four.LargeEquality
public import Four.SmallEquality
public import Four.CertFinite

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} {A : Fin n → Mat d K}
set_option maxHeartbeats 1200000

section
variable [NeZero n]
def Cutoffs (n : ℕ) [NeZero n] (d : Type*) [Fintype d] [DecidableEq d] :=
  n ≤ 7 → Small.Goal (Fin n × d) n Small.T ∧ Small.Sharp (Fin n × d) n Small.T

theorem fourier_of_cutoffs (hn : 4 ≤ n) (h : Cutoffs n d) (p : Cyclic n) : FourierGoal p d := by
  by_cases hu : n ≤ 7
  · exact Small.fourier_of_goal hn hu (h hu).1 p
  · exact Path.fourier (by omega) p

theorem cutoff_comparison (hn : 4 ≤ n) (h : Cutoffs n d)
    (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := by
  have g : ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k ∧
      (ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k) := by
    by_cases hu : n ≤ 7
    · exact Small.compare_iff hn hu (h hu).1 (h hu).2 ha hk
    · exact Path.compare_iff (by omega) ha hk
  have e : F₄ A = rate n • scaled A := (smul_inv_smul₀ (Recht.rate_pos hn).ne' _).symm
  rw [singular_eq (fourthHerm ha),e,singular_scale (scaledHerm ha) (Recht.rate_pos hn).le,
    mul_le_mul_iff_right₀ (Recht.rate_pos hn),mul_right_inj' (Recht.rate_pos hn).ne']
  exact g
end

theorem large_norm (hn : 8 ≤ n) (ha : ∀ i, 0 ≤ A i) (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := cyclic_exists n
  exact norm_of_fourier (by omega) (Path.fourier hn p) ha N hN

theorem large_comparison (hn : 8 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := by
  let : NeZero n := ⟨by omega⟩
  exact cutoff_comparison (by omega) (fun hu => by omega) ha hk

end
end UI4
