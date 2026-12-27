module

public import Four.Relative
public import Four.SmallTrace
public import UI4.Unital

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Path
noncomputable section
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {n k : ℕ} {h : ℝ} {P Q : Mat d ℂ}
set_option maxHeartbeats 1500000

lemma gram_bounds {C : Matrix m d ℂ} (p : Proj P) (q : Proj Q) (hh : 0 < h)
    (c : Cᴴ * C ≤ h • (1 : Mat d ℂ)) :
    0 ≤ C * Cᴴ ∧ C * Cᴴ ≤ h • (1 : Mat m ℂ) ∧
      -(C * Cᴴ) ≤ C * (P-Q) * Cᴴ ∧ C * (P-Q) * Cᴴ ≤ C * Cᴴ := by
  have b : C*Cᴴ ≤ h • (1 : Mat m ℂ) := by
    let r := (Real.sqrt h)⁻¹
    have e : r * r = h⁻¹ := by
      unfold r
      rw [← mul_inv,Real.mul_self_sqrt hh.le]
    have u : (r • C)ᴴ * (r • C) ≤ 1 := by
      have g := scalePos (inv_pos.mpr hh).le (sub_nonneg.mpr c)
      rw [smul_sub,inv_smul_smul₀ hh.ne',sub_nonneg] at g
      simpa only [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e]
        using g
    have v := gram_flip u
    simp only [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e] at v
    have w := scalePos hh.le (sub_nonneg.mpr v)
    rwa [smul_sub,smul_inv_smul₀ hh.ne',sub_nonneg] at w
  refine ⟨by simpa using (posSemidef_conjTranspose_mul_self Cᴴ).nonneg,b,?_,?_⟩
  · have t : 0 ≤ (P-Q) - -(1 : Mat d ℂ) := by
      rw [sub_neg_eq_add,sub_add_eq_add_sub,add_sub_assoc]
      exact add_nonneg p.pos q.compl.pos
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,sub_nonneg]
      using (t.posSemidef.mul_mul_conjTranspose_same C).nonneg
  · have t := sub_nonneg.mpr ((sub_le_self P q.pos).trans p.le)
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,sub_nonneg]
      using (t.posSemidef.mul_mul_conjTranspose_same C).nonneg

lemma base_bound {C : Matrix (Fin n × d) d ℂ} (hn : 4 ≤ n) (p : Proj P) (q : Proj Q)
    (et : tr P + tr Q = k) (hh : 0 ≤ h) (c : Cᴴ * C ≤ h • (1 : Mat d ℂ)) :
    tr ((P-Q) * Small.compressed C) ≤ k*h^4 := by
  rcases hh.eq_or_lt with z|pos
  · rw [← z,zero_smul] at c
    have g := le_antisymm c (posSemidef_conjTranspose_mul_self C).nonneg
    have w : C = 0 := gram_zero (by simp [g,tr])
    simp [w,Small.compressed,← z,tr]
  let E := coord d ℂ (n := n)
  let A := fun i => Cᴴ * E i * C
  have ha (i) : 0 ≤ A i := by
    have a : Proj (E i) := ⟨by simp [E,coord,diagonal_conjTranspose],
      by rw [show E i = coord d ℂ i from rfl,coord_mul,ite_eq_left rfl]⟩
    exact (a.pos.posSemidef.conjTranspose_mul_mul_same C).nonneg
  have e : Small.compressed C = scaled A := compress_multiplier C E (fun _ => rfl)
  have u : S A = Cᴴ * C := by
    simp only [S,A,E,← Matrix.sum_mul,← Matrix.mul_sum,coord_sum,Matrix.mul_one]
  let Y := fun i => h⁻¹ • A i
  have sy : S Y = h⁻¹ • S A := by simp only [Y,S,Finset.smul_sum]
  have hy : S Y ≤ 1 := by
    have g := scalePos (inv_pos.mpr pos).le (sub_nonneg.mpr c)
    rwa [smul_sub,inv_smul_smul₀ pos.ne',← u,← sy,sub_nonneg] at g
  have y : scaled Y = (h^4)⁻¹ • scaled A := by
    unfold scaled Y
    rw [F_scale,inv_pow,smul_comm]
  have bounds := Recht.normalized hn (A := Y) (fun i => scalePos (inv_pos.mpr pos).le (ha i)) hy
  have hp := inv_pos.mpr (Recht.rate_pos hn)
  have a : Cert (1 - scaled Y) (Common Y) := by
    simpa only [scaled,smul_sub,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using bounds.upper.scale hp
  have b : Cert (1 + scaled Y) (fun x => x = 0) := by
    simpa only [scaled,smul_add,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using bounds.lower.scale hp
  have l := tr_prod p.pos a.pos
  have r := tr_prod q.pos b.pos
  rw [mul_sub,Matrix.mul_one,tr_sub] at l
  rw [mul_add,Matrix.mul_one,tr_add] at r
  have w : tr ((P-Q)*scaled Y) ≤ k := by
    rw [Matrix.sub_mul,tr_sub]
    linarith only [l,r,et]
  rw [y,Matrix.mul_smul,tr_smul,inv_mul_le_iff₀ (pow_pos pos 4),mul_comm] at w
  rw [e]
  exact w

end
end UI4.Path
