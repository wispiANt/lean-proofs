module

public import Four.Compare
public import Four.CertSound
public import Four.Witness
public import Four.Positive4
public import Four.Positive5
public import Four.Positive6
public import Four.Positive7

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} {A : Fin n → Mat d K}
set_option maxHeartbeats 1200000
open Small.Cert Small.Cert.Fast in
theorem cutoffs_of_cancel [NeZero n] (hn : 4 ≤ n)
    (h4 : Cancel (Fin n × d) A4 d4 bs4)
    (h5 : Cancel (Fin n × d) A5 d5 bs5)
    (h6 : Cancel (Fin n × d) A6 d6 bs6)
    (h7 : Cancel (Fin n × d) A7 d7 bs7) : Cutoffs n d := by
  intro hu
  have e : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact Small.Cert.Fast.sound A4 valid4 hn (by decide) pos4 _ h4 enough4
  · exact Small.Cert.Fast.sound A5 valid5 hn (by decide) pos5 _ h5 enough5
  · exact Small.Cert.Fast.sound A6 valid6 hn (by decide) pos6 _ h6 enough6
  · exact Small.Cert.Fast.sound A7 valid7 hn (by decide) pos7 _ h7 enough7

theorem singular_of_fourier [NeZero n] {p : Cyclic n} (hn : 4 ≤ n)
    (h : FourierGoal p d) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k := by
  have e : F₄ A = rate n • scaled A := (smul_inv_smul₀ (Recht.rate_pos hn).ne' _).symm
  rw [singular_eq (fourthHerm ha),e,singular_scale (scaledHerm ha) (Recht.rate_pos hn).le]
  exact mul_le_mul_of_nonneg_left (ky_of_complex (trace_of_fourier hn h) ha k) (Recht.rate_pos hn).le

end
end UI4
