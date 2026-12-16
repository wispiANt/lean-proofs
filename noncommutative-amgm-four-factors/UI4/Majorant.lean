module
public import Recht.Basic

@[expose] public section
open Matrix Finset Zhang Recht
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {X Y V : Mat d K}

lemma variance_pos (a : 0 ≤ X) (b : X ≤ 1) : 0 ≤ X - X*X := by
  have c : Commute X (1-X) := (Commute.one_right _).sub_right (Commute.refl _)
  simpa [mul_sub] using c.mul_nonneg a (sub_nonneg.mpr b)

lemma parameter_sq (hn : 7 ≤ n) : ((n:ℝ)/(n-2))^2 ≤ 2 := by
  have h : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-2 := by linarith
  rw [div_pow,div_le_iff₀ (pow_pos hp 2)]
  nlinarith

def G (X Y V : Mat d K) (z : ℝ) := (X-Y)*(X-Y) + z^2 • (V-Y*Y)

/-- The common upper bound on the two positive parts of the Fourier cubic.
Here Y is the mean of the nonidentity translates and V their second moment. -/
lemma majorant (x : 0 ≤ X) (hx : X ≤ 1) (y : 0 ≤ Y) (hy : Y ≤ 1)
    (v : V ≤ Y) {z : ℝ} (hz : z^2 ≤ 2) :
    Cert (1 - G X Y V z) (fun u => X *ᵥ u = u → Y *ᵥ u = 0) := by
  have a := (cert (show (0 : Mat d K) ≤ 1 from PosSemidef.one.nonneg)).sand (1-X-Y)
  have b := cert (scalePos (by norm_num : (0:ℝ) ≤ 2) (variance_pos x hx))
  have c := cert (scalePos (sub_nonneg.mpr hz) (variance_pos y hy))
  have e := cert (scalePos (sq_nonneg z) (sub_nonneg.mpr v))
  refine (((a.add b).add c).add e).change ?_ ?_
  · simp only [G,conjTranspose_sub,conjTranspose_one,herm x,herm y,Matrix.mul_one,
      sub_mul,mul_sub,Matrix.one_mul]
    module
  intro u h hu
  have t := h.1.1.1
  simpa only [sub_mulVec,one_mulVec,hu,sub_self,zero_sub,neg_eq_zero] using t

theorem mean_majorant {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → Mat d K)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, A i ≤ 1) (x : 0 ≤ X) (hx : X ≤ 1)
    {z : ℝ} (hz : z^2 ≤ 2) :
    let r := (Fintype.card ι : ℝ)⁻¹
    Cert (1 - G X (r • ∑ i, A i) (r • ∑ i, A i * A i) z)
      (fun u => X *ᵥ u = u → ∀ i, A i *ᵥ u = 0) := by
  intro r
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr : 0 < r := inv_pos.mpr hc
  have y := (certSum (fun i => cert (ha i))).scale hr
  have hy : r • (∑ i, A i) ≤ 1 := by
    have h := scalePos hr.le (sum_nonneg (s := univ) fun i _ => sub_nonneg.mpr (hb i))
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
      show r • ((Fintype.card ι : ℝ) • (1 : Mat d K)) = 1 from inv_smul_smul₀ hc.ne' _] at h
    exact sub_nonneg.mp h
  have v := scalePos hr.le (sum_nonneg (s := univ) fun i _ => variance_pos (ha i) (hb i))
  rw [sum_sub_distrib,smul_sub] at v
  exact (majorant x hx y.pos hy (sub_nonneg.mp v) hz).change rfl fun u h hu => y.kill u (h hu)

end
end UI4
