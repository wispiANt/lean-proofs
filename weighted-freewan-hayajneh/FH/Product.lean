module

public import FH.Power

@[expose] public section

noncomputable section
namespace FH
open Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 800000
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {k : ℕ}

/-- Only full column rank is needed. A singular coefficient has zero determinant. -/
theorem polar (R : Matrix m (Fin k) ℂ) (h : Function.Injective R.mulVec) :
    ∃ (F : Matrix m (Fin k) ℂ) (S : Sq (Fin k)), Iso F ∧ S.det ≠ 0 ∧ F * S = R := by
  let G : PD (Fin k) := ⟨_,PosDef.conjTranspose_mul_self R h⟩
  refine ⟨R * G.pow (-(1/2)), G.pow (1/2), ?_,
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (G.unit _)), ?_⟩
  · unfold Iso
    rw [conjTranspose_mul,PD.herm,Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ]
    change G.pow _ * (G.val * G.pow _) = 1
    conv => lhs; rhs; lhs; rw [← G.pow_one]
    rw [PD.plus,PD.plus,show -(1/2:ℝ)+(1+ -(1/2)) = 0 by ring,PD.pow_zero]
  · rw [Matrix.mul_assoc,PD.plus,neg_add_cancel,PD.pow_zero,Matrix.mul_one]

theorem Bound.mul {X : Matrix m n ℂ} {Y : Matrix n p ℂ} {a b : ℝ}
    (h : Bound k X a) (g : Bound k Y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bound k (X * Y) (a*b) := by
  intro U V u v
  rw [← Matrix.mul_assoc Uᴴ,Matrix.mul_assoc]
  by_cases z : ((Uᴴ * X) * (Y * V)).det = 0
  · rw [z,norm_zero]; exact mul_nonneg ha hb
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr z))
  obtain ⟨F,S,f,_,e⟩ := polar (Y * V) (by
    intro x y eq
    apply inj
    rw [← mulVec_mulVec,eq,mulVec_mulVec])
  have t : Fᴴ * Y * V = S := by
    rw [Matrix.mul_assoc,← e,← Matrix.mul_assoc,show Fᴴ * F = 1 from f,Matrix.one_mul]
  rw [← e,← Matrix.mul_assoc,det_mul,norm_mul]
  have r := g F V f v
  rw [t] at r
  exact mul_le_mul (h U F u f) r (norm_nonneg _) ha

theorem Bound.eigen {X : Sq m} {a : ℝ} (h : Bound k X a)
    (R : Matrix m (Fin k) ℂ) (inj : Function.Injective R.mulVec)
    (D : Sq (Fin k)) (e : X * R = R * D) : ‖D.det‖ ≤ a := by
  obtain ⟨F,S,f,s,rfl⟩ := polar R inj
  have q : (Fᴴ * X * F) * S = S * D := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Fᴴ * F = 1 from f,Matrix.one_mul]
  have l := congrArg Matrix.det q
  rw [det_mul,det_mul,mul_comm S.det] at l
  rw [← mul_right_cancel₀ s l]
  exact h F F f f
end FH
