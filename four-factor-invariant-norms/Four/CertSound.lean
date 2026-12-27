module

public import Four.CertSharp
public import Four.CertFast

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert.Fast
noncomputable section
variable {n r : ℕ} [NeZero n]

/-- The orbit identity, without prescribing an evaluation order or normalizer. -/
def Cancel (m : Type*) [Fintype m] [DecidableEq m] (A : Autos n r) (d : ℤ) (bs : List Block) :=
  ∀ s : Fin n → Slot m ℂ 1,
    (d:ℝ) * A.avg s (target n) = 20 * A.avg s (combine A bs)

theorem sound (A : Autos n r) [NeZero r] (h : A.Valid) (hn : 4 ≤ n)
    {bs : List Block} {d : ℤ} (hd : 0 < d) (hg : bs.all Block.ok = true)
    (m : Type*) [Fintype m] [DecidableEq m] (cancel : Cancel m A d bs)
    (wit : enough A bs) : Goal m n T ∧ Sharp m n T := by
  have eq (s : Fin n → Slot m ℂ 1) := cancel s
  simp only [A.target_identity _ h hn,← mul_assoc] at eq
  constructor
  · intro s
    have e := (combine_nn A s h hg).1
    have p : 0 < ((d:ℝ) * r) * denom n :=
      mul_pos (mul_pos (by exact_mod_cast hd) (by exact_mod_cast NeZero.pos r)) (den_pos hn)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ p
    rw [eq]; exact mul_nonneg (by norm_num) e
  · intro s e i j ne
    have a := eq s
    rw [e,sub_self,mul_zero] at a
    have z : A.avg s (combine A bs) = 0 := (mul_eq_zero.mp a.symm).resolve_left (by norm_num)
    obtain ⟨v,b,g⟩ := wit i j ne
    have hv := supports_zero A s h hg z v
    have hb := supports_zero A s h hg z b
    have hh := supports_zero A s h hg z g
    simp only [localPoly,eval_b,eval_h,eval_u,eval_v,Autos.index_val] at hv hb hh
    exact ⟨conjTranspose_mul_self_eq_zero.mp (by rw [Slot.adjv]; exact hv),
      by rw [Slot.X,Matrix.add_mul,hb,hh,add_zero]⟩

end
end UI4.Small.Cert.Fast
