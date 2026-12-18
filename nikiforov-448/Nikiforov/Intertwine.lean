module

public import Nikiforov.TraceSupport
public import Nikiforov.Indicators

public section
open Matrix Finset
open Nikiforov.Cloning Nikiforov.Balanced
open scoped Classical
namespace Nikiforov.Completion
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem lift_mul {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (f g : ℝ → ℝ) :
    lift ha f * lift ha g = lift ha (fun x => f x * g x) := by
  rw [lift,lift,lift,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (basis ha)ᵀ,
    (orth ha).2, Matrix.mul_one,Matrix.mul_assoc (basis ha), diagonal_mul_diagonal]
  rfl

theorem intertwine {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (U : Matrix ι κ ℝ) {ρ : ℝ} (h : A*U = U*(ρ • B)) (f : ℝ → ℝ) :
    lift ha f * U = U * lift hb (fun t => f (ρ*t)) := by
  let P := basis ha
  let Q := basis hb
  let R := Pᵀ*U*Q
  have hp : P * Pᵀ = 1 := (orth ha).1
  have hq : Q * Qᵀ = 1 := (orth hb).1
  have he : diagonal ha.eigenvalues * R = R * (ρ • diagonal hb.eigenvalues) := by
    have hx : Pᵀ*A*P = diagonal ha.eigenvalues := Cloning.diag ha
    have hy : Qᵀ*B*Q = diagonal hb.eigenvalues := Cloning.diag hb
    unfold R
    rw [← hx,← hy,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ P Pᵀ,hp,
      Matrix.mul_one, Matrix.mul_assoc Pᵀ A U,h, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.mul_assoc (Pᵀ*U*Q), ← Matrix.mul_assoc (Pᵀ*U*Q), Matrix.mul_assoc _ Q Qᵀ,hq,
      Matrix.mul_one]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have hF : diagonal (f ∘ ha.eigenvalues)*R =
      R*diagonal ((fun t => f (ρ*t)) ∘ hb.eigenvalues) := by
    ext i j
    have hij := congrArg (fun M => M i j) he
    simp only [diagonal_mul, Matrix.mul_smul, Matrix.smul_apply, mul_diagonal, smul_eq_mul] at hij
    simp only [diagonal_mul,mul_diagonal,Function.comp_apply]
    by_cases hz : R i j = 0
    · simp [hz]
    have hx : ha.eigenvalues i = ρ * hb.eigenvalues j := by
      apply mul_right_cancel₀ hz
      rw [hij]; ring
    rw [hx,mul_comm]
  have H := congrArg (fun W => P*W*Qᵀ) hF
  unfold R at H
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Q Qᵀ, hq, Matrix.mul_one] at H
  unfold lift
  change P * _ * Pᵀ * U = U * (Q * _ * Qᵀ)
  rw [hp] at H
  simpa only [Matrix.one_mul,Matrix.mul_assoc] using H

variable {n r : ℕ} (c : Fin n → Fin r)
theorem cross_eq :
    cross c = reduced (sizes c) * (indicator c)ᵀ := by
  ext a j
  rw [Matrix.mul_apply, sum_eq_single (c j)]
  · have h := size_pos c j
    by_cases he : a = c j
    · subst a
      simp [cross, indicator,reduced,vecMulVec_apply,← pow_two, Real.sq_sqrt h.le]
    simp [cross,indicator,reduced,vecMulVec_apply,he,(Real.sqrt_pos.mpr h).ne']
  · intro b _ hb
    simp [indicator,Ne.symm hb]
  · simp

theorem lift_compress {ρ : ℝ} {z : Fin r → ℝ} (hs : reduced (sizes c) = ρ • reduced z)
    (f : ℝ → ℝ) :
    lift ((complete c).isHermitian_adjMatrix ℝ) (fun x => f x * x) =
      indicator c * lift (symmetric z) (fun t => f (ρ*t)*(ρ*t)) * (indicator c)ᵀ := by
  let T := (complete c).adjMatrix ℝ
  let h := (complete c).isHermitian_adjMatrix ℝ
  have he : T * indicator c = indicator c * (ρ • reduced z) := by
    unfold T
    rw [factor, Matrix.mul_assoc, reverse_factor, hs]
  have hT : lift h (fun x => f x*x) = lift h f * T := by
    simpa only [lift_id,id_eq] using (lift_mul h f id).symm
  rw [hT]
  have h₁ : T = indicator c * (ρ • reduced z * (indicator c)ᵀ) := by
    unfold T
    rw [factor,cross_eq,hs]
  rw [h₁,← Matrix.mul_assoc,intertwine h (symmetric z) _ he f,← Matrix.mul_assoc,
    Matrix.mul_assoc (indicator c)]
  have h₂ : lift (symmetric z) (fun t => f (ρ*t)) * (ρ • reduced z) =
      lift (symmetric z) (fun t => f (ρ*t)*(ρ*t)) := by
    rw [Matrix.mul_smul]
    conv_lhs => enter [2,2]; rw [← lift_id (symmetric z)]
    rw [lift_mul,lift,lift,← Matrix.smul_mul,← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2
    ext i
    simp [mul_left_comm,diagonal_apply]
  rw [h₂]


theorem scaled {ρ : ℝ} (hr : 0 < ρ) {z : Fin r → ℝ} (hs : ∀ i, sizes c i = ρ*z i)
    : reduced (sizes c) = ρ • reduced z := by
  ext i j
  simp only [reduced,Matrix.sub_apply,vecMulVec_apply,Function.comp_apply,diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,hs,Real.sqrt_mul hr.le]
  rw [show ∀ x y w : ℝ, x*y*(x*w) = x^2*(y*w) by intros; ring, Real.sq_sqrt hr.le]
  split <;> ring

theorem entry_formula {ρ : ℝ} (hr : 0 < ρ) {z : Fin r → ℝ} (hs : ∀ i, sizes c i = ρ*z i)
    (hz : ∀ i, 0 < z i) (f k : ℝ → ℝ) (L : ℝ) (hf : ∀ t, f (ρ*t) * (ρ*t) = (ρ*L)*k t)
    (i j : Fin n) :
    lift ((complete c).isHermitian_adjMatrix ℝ) (fun x => f x * x) i j =
      L * (lift (symmetric z) k (c i) (c j) / (Real.sqrt (z (c i))*Real.sqrt (z (c j)))) := by
  have h := lift_compress c (scaled c hr hs) f
  have he : lift (symmetric z) (fun t => f (ρ*t)*(ρ*t)) = (ρ*L) • lift (symmetric z) k := by
    rw [lift,lift,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
    congr 2
    ext a b
    simp [diagonal_apply,hf]
  rw [h,he,Matrix.mul_apply,sum_eq_single (c j)]
  · rw [Matrix.mul_apply,sum_eq_single (c i)]
    · simp only [indicator,transpose_apply,of_apply,ite_true,Matrix.smul_apply,
        smul_eq_mul,hs,Real.sqrt_mul hr.le]
      have hi := hz (c i)
      have hj := hz (c j)
      field_simp
      rw [Real.sq_sqrt hr.le]
    · intro a _ ha
      simp [indicator,Ne.symm ha]
    · simp
  · intro a _ ha
    simp [indicator,Ne.symm ha]
  · simp

end Nikiforov.Completion
