module

public import Four.SmallGoal

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1400000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {P Q E X Z R : Mat d ℂ}

/-- Choose the best signs within the support. The zero eigenspace is omitted.
This ensures the total trace fits inside the rank even when k is much larger. -/
lemma signed_support (h : Z.IsHermitian) (r : Proj R) (rz : R*Z = Z)
    (p : Proj P) (q : Proj Q) :
    ∃ J L : Mat d ℂ, Proj J ∧ Proj L ∧ J*L = 0 ∧ J+L ≤ R ∧
      tr ((P-Q)*Z) ≤ tr ((J-L)*Z) := by
  let A := univ.filter fun i => 0 < h.eigenvalues i
  let B := univ.filter fun i => h.eigenvalues i < 0
  let J := cut h A
  let L := cut h B
  have a := cut_proj h A
  have b := cut_proj h B
  have o : J*L = 0 := cut_orth h A B (disjoint_left.mpr fun _ u v =>
    (mem_filter.mp u).2.not_gt (mem_filter.mp v).2)
  have support (I : Finset d) (hi : ∀ i ∈ I, h.eigenvalues i ≠ 0) :
      R * cut h I = cut h I := by
    let G := spec h.eigenvectorUnitary (fun i => (h.eigenvalues i)⁻¹)
    have e : Z * cut h I * G = cut h I := by
      conv_lhs => lhs; lhs; rw [spectral h]
      unfold cut G
      rw [spec_mul,spec_mul]
      congr 1
      funext i
      by_cases u : i ∈ I
      · simp [u,hi i u]
      · simp [u]
    conv_lhs => rhs; rw [← e]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rz,e]
  have x : R * (J+L) = J+L := by
    rw [Matrix.mul_add]
    exact congrArg₂ (·+·) (support A (fun _ i => (mem_filter.mp i).2.ne'))
      (support B (fun _ i => (mem_filter.mp i).2.ne))
  have y := ((a.join b o).compl.pos.posSemidef.conjTranspose_mul_mul_same R).nonneg
  have x' : (J+L)*R = J+L := by
    rw [← r.adj,← show (J+L)ᴴ = J+L from (a.join b o).adj,← conjTranspose_mul,x]
  rw [r.adj,Matrix.mul_sub,Matrix.mul_one,x,Matrix.sub_mul,r.sq,x'] at y
  refine ⟨J,L,a,b,o,sub_nonneg.mp y,?_⟩
  let U := h.eigenvectorUnitary
  let w (M : Mat d ℂ) (i : d) := RCLike.re ((U.valᴴ * M * U.val) i i)
  have bounds {M : Mat d ℂ} (m : Proj M) (i) : 0 ≤ w M i ∧ w M i ≤ 1 := by
    have u : U.valᴴ * U.val = 1 := U.property.1
    have g := (RCLike.nonneg_iff.mp ((m.compl.pos.posSemidef.conjTranspose_mul_mul_same
      U.val).diag_nonneg (i := i))).1
    exact ⟨(RCLike.nonneg_iff.mp ((m.pos.posSemidef.conjTranspose_mul_mul_same U.val).diag_nonneg
      (i := i))).1,by simpa [w,mul_sub,sub_mul,u] using g⟩
  unfold J L
  rw [Matrix.sub_mul,Matrix.sub_mul,tr_sub,tr_sub,cut_score,cut_score]
  conv_lhs => rw [spectral h,tr_test,tr_test]
  unfold A B
  rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have l := (bounds p i).1
  have u := (bounds p i).2
  have s := (bounds q i).1
  have t := (bounds q i).2
  change w P i * h.eigenvalues i - w Q i * h.eigenvalues i ≤ _
  split_ifs <;> nlinarith

/-- Orthogonal projection onto the positive spectral support. -/
lemma spectral_support (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ R : Mat d ℂ, Proj R ∧ tr R = ((univ.filter fun i => 0 < x i).card : ℝ) ∧
      spec U x * R = spec U x := by
  let f : d → ℝ := fun i => if 0 < x i then 1 else 0
  refine ⟨spec U f,⟨spec_adj ..,?_⟩,?_,?_⟩
  · rw [spec_mul]
    congr 1; funext i; unfold f; split <;> simp
  · rw [tr_spec]
    simp [f]
  · rw [spec_mul]
    congr 1; funext i; unfold f; split
    · simp
    · rename_i a; simp [le_antisymm (le_of_not_gt a) (hx i)]

omit [DecidableEq m] [DecidableEq d] in
lemma column_support (C : Matrix m d ℂ) (e : Cᴴ*C = X) (x : X*R = X) :
    C*R = C := by
  apply sub_eq_zero.mp
  apply conjTranspose_mul_self_eq_zero.mp
  have h : Cᴴ * (C*R-C) = 0 := by rw [Matrix.mul_sub,← Matrix.mul_assoc,e,x,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_assoc,h,Matrix.mul_zero,sub_zero]

end
end UI4.Small
