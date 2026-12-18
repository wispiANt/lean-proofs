module

public import Nikiforov.CloneMatrix

@[expose] public section
noncomputable section
open Matrix Unitary
namespace Nikiforov.Cloning
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

def basis {A : M} (h : A.IsHermitian) : M := h.eigenvectorUnitary

theorem orth {A : M} (h : A.IsHermitian) :
    basis h * (basis h)ᵀ = 1 ∧ (basis h)ᵀ * basis h = 1 := by
  have e : (basis h)ᵀ = star (basis h) := by ext; simp
  rw [e]
  exact ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩

theorem diag {A : M} (h : A.IsHermitian) :
    (basis h)ᵀ * A * basis h = diagonal h.eigenvalues := by
  conv_lhs => enter [1,2]; rw [h.spectral_theorem, conjStarAlgAut_apply]
  have e : star (basis h) = (basis h)ᵀ := by ext; simp
  change (basis h)ᵀ * (basis h * _ * star (basis h)) * basis h = _
  rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (orth h).2, Matrix.one_mul,
    Matrix.mul_assoc, (orth h).2, Matrix.mul_one]
  rfl

private theorem bridge (L U A B V : M) (hu : U*Uᵀ = 1) :
    Lᵀ*A*U * (Uᵀ*B*V) = Lᵀ*(A*B)*V := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᵀ,
    hu, Matrix.mul_one, Matrix.mul_assoc Lᵀ A B]

set_option maxHeartbeats 1000000 in
theorem support {A B C D : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C*Cᵀ = 1+D) (he : Cᵀ*A*C = B) (hs : Dᵀ = D)
    (hz : D*A*D = 0) (hne : A*D*A ≠ 0) {g : ℝ} (hg : 1 ≤ g) :
    tangent ha.eigenvalues ((basis ha)ᵀ * D * basis ha) g <
      ∑ j, |hb.eigenvalues j|^(g+2) := by
  let P := basis ha
  let Q := basis hb
  have hp : P*Pᵀ = 1 := (orth ha).1
  have hq : Q*Qᵀ = 1 := (orth hb).1
  have hp' : Pᵀ*P = 1 := (orth ha).2
  have ht : (Pᵀ*C*Q)ᵀ = Qᵀ*Cᵀ*P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hX : Pᵀ*A*P = diagonal ha.eigenvalues := diag ha
  have hY : Qᵀ*B*Q = diagonal hb.eigenvalues := diag hb
  refine diagonal_support (R := Pᵀ*C*Q) ?_ ?_ ?_ ?_ ?_ hg
  · rw [ht,bridge _ _ _ _ _ hq, hc, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,hp']
  · rw [ht,← hX, bridge _ _ _ _ _ hp, bridge _ _ _ _ _ hp,he,hY]
  · rw [transpose_mul,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]
  · rw [← hX,bridge _ _ _ _ _ hp,bridge _ _ _ _ _ hp,hz,Matrix.mul_zero,Matrix.zero_mul]
  · rw [← hX,bridge _ _ _ _ _ hp,bridge _ _ _ _ _ hp]
    intro hh
    apply hne
    have H := congrArg (fun Z => P*Z*Pᵀ) hh
    change P*(Pᵀ*(A*D*A)*P)*Pᵀ = P*0*Pᵀ at H
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul, Matrix.mul_assoc, hp,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at H

end Nikiforov.Cloning
