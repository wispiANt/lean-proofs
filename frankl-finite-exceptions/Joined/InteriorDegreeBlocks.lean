module

public import Joined.InteriorSliceEnergy
public import Joined.ProjectionFormula

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

namespace InteriorBlock

/-- A slice block with exchange radius equal to its score degree. -/
def sliceDegree (m k b : ℕ) : InteriorBlock (fullSlice m k) where
  rows := univ
  near X Y := (X.val \ Y.val).card ≤ b
  score g := WithLp.toLp 2 g ∈ L (univ : Finset (Fin m)) k b

theorem sliceDegree_hasEstimate {m k b : ℕ} (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) :
    (sliceDegree m k b).HasEstimate (sliceEnergyConst b) (tensorExponent b) := by
  classical
  intro D g hg
  let B := sliceDegree m k b
  let A (x : fullSlice m k) := B.inside D x
  have hA (x y : fullSlice m k) (hx : A x) (hxy : (x.val \ y.val).card ≤ b) : D y := by
    apply hx y (mem_univ y)
    change (x.val \ y.val).card ≤ b
    exact hxy
  change (𝔼 x, if A x then (g x)^2 else 0) ≤
    sliceEnergyConst b * (𝔼 x, if D x then (1:ℝ) else 0)^(tensorExponent b) * 𝔼 x, (g x)^2
  by_cases hb : 0 < b
  · exact slice_restricted_energy_pos hb hlarge hhalf D A hA (WithLp.toLp 2 g) hg
  · have hzero : b = 0 := by omega
    subst b
    have hk : k ≤ m := by omega
    let z : SliceSpace m k := WithLp.toLp 2 g
    have hv : z ∈ V (univ : Finset (Fin m)) k 1 := hg.1
    have hz : (V (univ : Finset (Fin m)) k 1).starProjection z = z :=
      Submodule.starProjection_eq_self_iff.mpr hv
    let u := smean (univ : Finset (Fin m)) k (ext _ _ z)
    have hconst : res (univ : Finset (Fin m)) k (fun _ => u) = z := by
      have he := slice_constant_projection (I := (univ : Finset (Fin m)))
        (by simpa using hk) (ext _ _ z)
      rw [res_ext,hz] at he
      exact he.symm
    have hval (x : fullSlice m k) : g x = u :=
      (congrArg (fun v : SliceSpace m k => v x) hconst).symm
    have hAD (x) : A x → D x := fun hx => hA x x hx (by simp)
    let δ := 𝔼 x : fullSlice m k, if D x then (1:ℝ) else 0
    have hδ : 0 ≤ δ := expect_nonneg fun _ _ => by split_ifs <;> norm_num
    haveI : Nonempty (fullSlice m k) := (powersetCard_nonempty.mpr (by simpa using hk)).coe_sort
    have hδ₁ : δ ≤ 1 := (expect_le_expect (g := fun _ => 1)
      (fun _ _ => by split_ifs <;> norm_num)).trans_eq (Fintype.expect_const _)
    have hpow : δ ≤ δ^(tensorExponent 0) := by
      calc
        δ = δ^(1:ℝ) := (Real.rpow_one δ).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (tensorExponent_pos 0).le
          (by norm_num [tensorExponent])
    have hC : sliceEnergyConst 0 = 1 := by norm_num [sliceEnergyConst,sliceScalarLower]
    simp only [hval,Fintype.expect_const,hC,one_mul]
    calc
      _ ≤ 𝔼 x, (if D x then (1:ℝ) else 0) * u^2 := by
        refine expect_le_expect fun x _ => ?_
        by_cases hx : A x
        · simp [hx,hAD x hx]
        · simp only [ite_eq_right hx]
          split_ifs
          · simpa only [one_mul] using sq_nonneg u
          · simp
      _ = δ * u^2 := (expect_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

end InteriorBlock

end WindowSlices
