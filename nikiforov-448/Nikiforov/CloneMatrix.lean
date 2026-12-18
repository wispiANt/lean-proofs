module

public import Nikiforov.CloneScalar

public section
open Matrix
namespace Nikiforov.Cloning
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
variable {x y : ι → ℝ} {R H : Matrix ι ι ℝ}

theorem diagonal_support (hm : R * Rᵀ = 1 + H)
    (hy : Rᵀ * diagonal x * R = diagonal y)
    (hs : Hᵀ = H) (hz : H * diagonal x * H = 0)
    (hne : diagonal x * H * diagonal x ≠ 0)
    {g : ℝ} (hg : 1 ≤ g) :
    tangent x H g < ∑ j, |y j|^(g+2) := by
  let X := diagonal x
  let Y := diagonal y
  let L := X * R - R * Y
  change H * X * H = 0 at hz
  change Rᵀ * X * R = Y at hy
  have hL : L = -(H*X*R) := by
    unfold L
    rw [← hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, Matrix.add_mul, Matrix.one_mul,
      Matrix.add_mul, sub_add_cancel_left]
  have h₁ : R * Y * Rᵀ = X + H*X + X*H := by
    rw [← hy, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hm, Matrix.mul_assoc _ R Rᵀ, hm,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hz, add_zero]
  have h₂ : Lᵀ * X * L = 0 := by
    rw [hL, transpose_neg, transpose_mul, transpose_mul, hs, neg_mul, neg_mul_neg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X H, ← Matrix.mul_assoc H, ← Matrix.mul_assoc H, hz]
    simp
  have hentry (i j : ι) : L i j = (x i-y j)*R i j := by
    simp [L,X,Y,diagonal_mul,mul_diagonal]
    ring
  have hne' : X*L ≠ 0 := by
    intro he
    have hr : L * Rᵀ = -(H*X) := by
      rw [hL, neg_mul, Matrix.mul_assoc _ R Rᵀ, hm, Matrix.mul_add, Matrix.mul_one, hz, add_zero]
    apply hne
    have hh := congrArg (fun Z => Z*Rᵀ) he
    change X*L*Rᵀ = (0:M)*Rᵀ at hh
    rw [Matrix.mul_assoc, hr, mul_neg, zero_mul, neg_eq_zero, ← Matrix.mul_assoc] at hh
    exact hh
  have hw : ∃ i j, x i * (x i - y j) * R i j ≠ 0 := by
    by_contra! h
    apply hne'
    ext i j
    simp [X,diagonal_mul,hentry,← mul_assoc,h]
  refine supporting hg ?_ hw
  constructor
  · intro i
    have e := congrArg (fun A : M => A i i) hm
    simpa [Matrix.mul_apply,sq] using e
  · intro i
    have e := congrArg (fun A : M => A i i) h₁
    simp only [X,Y,Matrix.mul_apply, transpose_apply, diagonal_apply] at e
    simp [mul_ite] at e
    rw [← show ∑ j, R i j * y j * R i j = ∑ j, y j * R i j^2 from
      Finset.sum_congr rfl fun j _ => by ring]
    linarith
  · intro j
    have e := congrArg (fun A : M => A j j) hy
    simp [Matrix.mul_apply, X, Y, diagonal_apply, mul_ite] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro j
    have e := congrArg (fun A : M => A j j) h₂
    simp [Matrix.mul_apply,X,diagonal_apply,mul_ite,hentry] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => by ring

end Nikiforov.Cloning
