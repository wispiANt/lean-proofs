module

public import Joined.Tree.CurvatureBitBound
public import Joined.Window.Defs

@[expose] public section

open Finset Window WindowSlices LastTools
open scoped BigOperators

namespace WindowTree

/-- A coefficient on either independent part is the ordinary bit
coefficient of the cutoff averaged over the other part. -/
theorem curvature_product_coefficient_bound {m n k l : ℕ}
    (hk : 0 < k) (hkm : k < m) (hln : l ≤ n)
    (F : Row m → Row n → ℝ) (c : Fin m → ℝ) (d : Fin n → ℝ)
    (hc : ∑ x,c x = 0) (hd : ∑ x,d x = 0) (μ M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ U ∈ slice m k, ∀ V ∈ slice n l, |F U V| ≤ M)
    (hp : ∀ e : Fin m → ℝ, (∑ x,e x) = 0 →
      (𝔼 U ∈ slice m k, 𝔼 V ∈ slice n l,
        (F U V-μ-(∑ x ∈ U,c x)-(∑ y ∈ V,d y))*(∑ x ∈ U,e x)) = 0) :
    ∀ j, |c j| ≤ 2*M := by
  let A := (univ : Row m)
  let C (U : Row m) := 𝔼 V ∈ slice n l, F U V
  have hA : k < A.card := by simpa [A] using hkm
  have hN : (slice n l).Nonempty := powersetCard_nonempty.mpr (by simpa using hln)
  have heN : (𝔼 V ∈ slice n l, ∑ y ∈ V,d y) = 0 := by
    change smean (univ : Row n) l (fun V => ∑ y ∈ V,d y) = 0
    rw [smean_linear (by simpa using hln),hd,mul_zero]
  have hCe (U : Row m) (hU : U ∈ slice m k) : |C U| ≤ M := by
    refine (abs_expect_le ..).trans ?_
    rw [← expect_const hN M]
    exact expect_le_expect (hF U hU)
  have hproj (e : Fin m → ℝ) (he : ∑ x,e x = 0) :
      smean A k (fun U => C U*(∑ x ∈ U,e x)) =
        smean A k (fun U => (∑ x ∈ U,c x)*(∑ x ∈ U,e x)) := by
    have ht := hp e he
    simp only [sub_mul,expect_sub_distrib,← expect_mul] at ht
    simp only [heN,zero_mul,sub_zero,expect_const hN] at ht
    have hm : (𝔼 U ∈ slice m k, ∑ x ∈ U,e x) = 0 := by
      change smean A k (fun U => ∑ x ∈ U,e x) = 0
      rw [smean_linear hA.le,he,mul_zero]
    have hz : (𝔼 _ ∈ slice m k, (0 : ℝ)) = 0 := by simp [expect_eq_sum_div_card]
    simp only [← mul_expect,hm,mul_zero,hz,sub_zero] at ht
    exact sub_eq_zero.mp ht
  let b := bitCoeff A k C
  let e (x : Fin m) := c x-b x
  have hb : ∑ x,b x = 0 := by
    have h := bit_difference_centred hk hA C
    change (∑ x,bitDifference A k C x) = 0 at h
    simp only [b,bitCoeff,← mul_sum,h,mul_zero]
  have he : ∑ x,e x = 0 := by simp only [e,sum_sub_distrib,hc,hb,sub_self]
  have hEq := (hproj e he).symm.trans (bit_projection_orthogonal hk hA C he)
  have hZero : smean A k (fun U => (∑ x ∈ U,e x)*(∑ x ∈ U,e x)) = 0 := by
    have h := sub_eq_zero.mpr hEq
    rw [← smean_sub] at h
    refine (smean_congr fun U _ _ => ?_).trans h
    rw [show (∑ x ∈ U,e x) = (∑ x ∈ U,c x)-(∑ x ∈ U,b x) by simp only [e,sum_sub_distrib]]
    ring
  rw [smean_mul hA.le he] at hZero
  have h₁ : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h₂ : (k : ℝ) < A.card := by exact_mod_cast hA
  have h₃ : (1 : ℝ) < A.card := by exact_mod_cast (show 1 < A.card by omega)
  have hpos : 0 < (k : ℝ)*(A.card-k)/(A.card*(A.card-1)) :=
    div_pos (mul_pos h₁ (by linarith)) (mul_pos (by linarith) (by linarith))
  have hsum := (mul_eq_zero.mp hZero).resolve_left hpos.ne'
  intro j
  have hJ : e j * e j = 0 := by
    have hh := single_le_sum (f := fun x => e x * e x) (s := A)
      (fun x _ => mul_self_nonneg (e x)) (mem_univ j)
    change _ ≤ ∑ x,e x*e x at hh
    rw [hsum] at hh
    exact le_antisymm hh (mul_self_nonneg _)
  have hj := (mul_eq_zero.mp hJ).elim id id
  have hcj : c j = b j := sub_eq_zero.mp hj
  rw [hcj]
  exact curvature_slice_coefficient_bound hk hA (mem_univ j) C M hM hCe

end WindowTree
