module

public import Four.Conclude
public import Four.CertIdentity4
public import Four.CertIdentity5
public import Four.CertIdentity6
public import Four.CertIdentity7

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} {A : Fin n → Mat d K}

open Small.Cert.Fast in
theorem cutoffs [NeZero n] (hn : 4 ≤ n) : Cutoffs n d :=
  cutoffs_of_cancel hn (cancel4 _) (cancel5 _) (cancel6 _) (cancel7 _)

/-- Signed rectangular Fourier trace inequality, with all four small cases discharged. -/
theorem fourier [NeZero n] (hn : 4 ≤ n) (p : Cyclic n) : FourierGoal p d :=
  fourier_of_cutoffs hn (cutoffs hn) p

/-- Weak majorization at product length four. -/
theorem four_factor_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := cyclic_exists n
  exact singular_of_fourier hn (fourier hn p) ha k

/-- Equality at a fixed rank is equivalent to common action on a maximizing subspace. -/
theorem four_factor_eq_iff (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k := by
  let : NeZero n := ⟨by omega⟩
  exact (cutoff_comparison hn (cutoffs hn) ha hk).2

/-- Sampling without replacement versus independent sampling for every
unitarily invariant seminorm over real or complex matrices. -/
theorem four_factor_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := cyclic_exists n
  exact norm_of_fourier hn (fourier hn p) ha N hN

end
end UI4
