module

public import Four.Bridge
public import UI4.Majorant

@[expose] public section

open Matrix Finset Zhang Recht
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
local notation "M" => Mat d K

def combine (v : Fin n → ℝ) (X : Fin n → M) := ∑ a, v a • X a

def quad (r : Fin n → Fin n → ℝ) (X : Fin n → M) (Y : M) :=
  ∑ a, ∑ c, r a c • (X a * Y * X c)

lemma quad_rank (v : Fin n → ℝ) (X : Fin n → M) (Y : M) :
    quad (fun a c => v a * v c) X Y = combine v X * Y * combine v X := by
  unfold combine quad
  rw [Matrix.sum_mul,Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact sum_congr rfl fun c _ => by rw [mul_comm]

lemma combine_herm (v : Fin n → ℝ) {X : Fin n → M} (h : ∀ a, 0 ≤ X a) :
    (combine v X)ᴴ = combine v X := by
  simp only [combine,conjTranspose_sum,conjTranspose_smul,star_trivial,herm (h _)]

lemma quad_pos {r : Mat (Fin n) ℝ} (hr : r.PosSemidef)
    {X : Fin n → M} (h : ∀ a, 0 ≤ X a) {Y : M} (hy : 0 ≤ Y) :
    0 ≤ quad r X Y := by
  let B := CFC.sqrt r
  have e : Bᴴ * B = r := by
    unfold B
    rw [herm (CFC.sqrt_nonneg _),CFC.sqrt_mul_sqrt_self _ hr.nonneg]
  rw [← e]
  have f : quad (Bᴴ * B) X Y = ∑ i, quad (fun a c => B i a * B i c) X Y := by
    simp only [quad,mul_apply,conjTranspose_apply,star_trivial,Finset.sum_smul]
    conv_rhs =>
      rw [sum_comm]
      arg 2; ext a
      rw [sum_comm]
  rw [f]
  refine sum_nonneg fun i _ => ?_
  rw [quad_rank]
  simpa only [combine_herm _ h] using
    (hy.posSemidef.conjTranspose_mul_mul_same (combine (B i) X)).nonneg

def trilinear (X Y Z : Fin n → M) :=
  ∑ b, ∑ a, ∑ c, coefficient a b c • (X a * Y b * Z c)

lemma middle_compl (hn : 4 ≤ n) (X Y Z : Fin n → M) :
    trilinear X (fun i => 1 - Y i) Z = -trilinear X Y Z := by
  simp only [trilinear,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,smul_sub,sum_sub_distrib]
  conv_lhs =>
    lhs
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  simp only [← Finset.sum_smul,cancellation hn,zero_smul,sum_const_zero,zero_sub]

def cost (X : Fin n → M) :=
  ((n-1 : ℝ)⁻¹) • ∑ b ∈ univ.erase (0 : Fin n), combine (direction b) X * combine (direction b) X

lemma lower_cost (hn : 4 ≤ n) {X Y : Fin n → M} (hx : ∀ a, 0 ≤ X a)
    (hy : ∀ b, 0 ≤ Y b) (hu : ∀ b, Y b ≤ 1) :
    -cost X ≤ trilinear X Y X := by
  let F := fun b => quad (fun a c => coefficient a b c) X (Y b)
  let W := fun b => combine (direction b) X
  have h (b : Fin n) :
      signWeight b • (W b * Y b * W b) ≤ F b := by
    have g := quad_pos (remainder_psd hn b) hx (hy b)
    change 0 ≤ quad (fun a c => remainder a b c) X (Y b) at g
    unfold W F
    rw [← quad_rank]
    simp only [quad,coefficient,add_smul,sum_add_distrib,Finset.smul_sum,smul_smul,mul_assoc]
    apply le_add_of_nonneg_right
    simpa only [quad,mul_assoc] using g
  have z : 0 ≤ F 0 := by
    apply le_trans _ (h 0)
    rw [signWeight,ite_eq_left rfl,one_smul]
    simpa only [W,combine_herm _ hx] using
      ((hy 0).posSemidef.conjTranspose_mul_mul_same (W 0)).nonneg
  have t (b : Fin n) (hb : b ∈ univ.erase (0 : Fin n)) :
      -((n-1 : ℝ)⁻¹ • (W b * W b)) ≤ F b := by
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have g : 0 ≤ (n-1 : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    apply le_trans _ (h b)
    rw [signWeight,ite_eq_right (mem_erase.mp hb).1,neg_div,one_div,neg_smul,neg_le_neg_iff]
    apply sub_nonneg.mp
    rw [← smul_sub]
    apply scalePos g
    simpa only [W,combine_herm _ hx,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] using
      ((sub_nonneg.mpr (hu b)).posSemidef.conjTranspose_mul_mul_same (W b)).nonneg
  change -cost X ≤ ∑ b, F b
  rw [← sum_erase_add _ F (mem_univ 0)]
  apply le_add_of_le_of_nonneg _ z
  simpa only [cost,W,Finset.smul_sum,sum_neg_distrib] using sum_le_sum t

theorem cost_bounds (hn : 4 ≤ n) {X : Fin n → M} (hx : ∀ a, 0 ≤ X a)
    (hu : ∀ a, X a ≤ 1) : -cost X ≤ cubicForm X ∧ cubicForm X ≤ cost X := by
  have h := lower_cost hn hx (fun a => sub_nonneg.mpr (hu a))
    (fun a => sub_le_self _ (hx a))
  rw [middle_compl hn,neg_le_neg_iff] at h
  exact ⟨lower_cost hn hx hx hu,h⟩

end
end UI4
