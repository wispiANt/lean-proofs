module

public import Four.Expansion

@[expose] public section

open Matrix Finset Zhang Recht
open scoped MatrixOrder ComplexOrder
namespace UI4.Cyclic
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
variable (p : Cyclic n)
local notation "M" => Mat (Fin n × d) ℂ

def unitaryPhase (a : Fin n) : unitaryGroup (Fin n × d) ℂ :=
  ⟨diagonal (fun i => p.w a i.1), by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose,diagonal_conjTranspose,
      diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    exact p.unit a i.1⟩

theorem twist_eq (a : Fin n) (X : M) :
    p.twist a X = (p.unitaryPhase a).val * X * (p.unitaryPhase a).valᴴ := by
  ext i j
  simp only [unitaryPhase,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    twist,of_apply,p.sub,Pi.star_apply]
  ring

lemma twist_nonneg (a : Fin n) {X : M} (h : 0 ≤ X) : 0 ≤ p.twist a X := by
  rw [p.twist_eq]
  exact (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

lemma twist_le_one (a : Fin n) {X : M} (h : X ≤ 1) : p.twist a X ≤ 1 := by
  have e : (p.unitaryPhase a (d := d)).val * (p.unitaryPhase a).valᴴ = 1 :=
    (p.unitaryPhase a).property.2
  rw [p.twist_eq]
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,e] using
    ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same (p.unitaryPhase a).val).nonneg

omit [Fintype d] [DecidableEq d] in
lemma twist_zero (X : M) : p.twist 0 X = X := by
  ext i j
  simp only [twist,of_apply,p.symm 0,p.zero,one_mul]

/-- Summing out the middle frequency forces the middle labels to coincide. -/
theorem sum_weight (a c : Fin n) : ∑ b, p.weight (a,b,c) = 0 := by
  simp only [weight,coeff,← Finset.smul_sum,← mul_sum]
  rw [sum_comm]
  suffices (∑ x : Triple n, ∑ b, mask x * star (p.wave (a,b,c) x)) = 0 by
    rw [this,mul_zero,smul_zero]
  refine sum_eq_zero fun x _ => ?_
  by_cases h : x.2.1 = 0
  · simp [mask,h]
  have e := p.ortho 0 x.2.1
  simp only [p.zero,one_mul,ite_eq_right (Ne.symm h)] at e
  simp only [wave,star_mul,← mul_sum,← sum_mul,e,zero_mul,mul_zero]

end
end UI4.Cyclic
