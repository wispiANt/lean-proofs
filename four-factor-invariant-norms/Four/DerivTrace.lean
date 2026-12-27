module

public import Four.DerivBound

@[expose] public section

open Finset Matrix Zhang Recht Recht.Two
open Recht.Three (form)
open scoped MatrixOrder ComplexOrder
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

lemma tri_eq (p : Cyclic n) (hn : 4 ≤ n) (X Y Z : M) :
    multiplier E X Y Z =
    trilinear (fun i => p.twist i X) (fun i => p.twist i Y) (fun i => p.twist i Z) := by
  rw [p.expansion]
  simp only [Fintype.sum_prod_type,p.factorization hn,trilinear,coefficient,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [sum_comm]
  rfl

def theta (P X Y Z : M) := tr (P * multiplier E X Y Z)

def derivativeScore (P X B : M) :=
  tr (P * multiplier E X X X * B) + 2 * theta P X X B + theta P X B X

lemma projection_score (p : Cyclic n) (hn : 4 ≤ n) (X B : M)
    {P : M} (hp : Proj P) :
    score (fun i => p.twist i X) (fun i => p.twist i B) P = derivativeScore P X B := by
  have t (A : M) : tr (P*A*P) = tr (P*A) := by
    rw [cyc _ P,← Matrix.mul_assoc,hp.sq]
  rw [score,← tri_eq p hn,← tri_eq p hn,← tri_eq p hn,p.twist_zero]
  simp only [form,hp.adj,derivativeScore,theta,← Matrix.mul_assoc,t]
  rw [cyc _ P,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.sq]

theorem trace_bound (p : Cyclic n) (hn : 8 ≤ n) {X B P : M}
    (hx : 0 ≤ X) (hu : X ≤ 1) (hl : -X ≤ B) (hr : B ≤ X) (hp : Proj P) (hv : X*P = P) :
    derivativeScore P X B ≤ 4 * tr P ∧
    (derivativeScore P X B = 4 * tr P → ∀ i, i ≠ 0 → p.twist i X * P = 0) := by
  have l (i : Fin n) : -p.twist i X ≤ p.twist i B := by
    apply neg_le_iff_add_nonneg.mpr
    simpa only [p.twist_eq,Matrix.mul_add,Matrix.add_mul] using
      p.twist_nonneg i (neg_le_iff_add_nonneg.mp hl)
  have r (i : Fin n) : p.twist i B ≤ p.twist i X := by
    apply sub_nonneg.mp
    simpa only [p.twist_eq,Matrix.mul_sub,Matrix.sub_mul] using
      p.twist_nonneg i (sub_nonneg.mpr hr)
  have a := derivative_bound hn (fun i => p.twist_nonneg i hx)
    (fun i => p.twist_le_one i hu) l r (v := P) (by rw [p.twist_zero,hv])
  rw [projection_score p (by omega) X B hp,form,hp.adj,Matrix.mul_one,hp.sq] at a
  exact a
