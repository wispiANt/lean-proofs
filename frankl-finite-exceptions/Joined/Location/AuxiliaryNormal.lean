module

public import Joined.Location.LocationEndChoice
public import Joined.Location.PrefixNormal
public import Joined.Normal

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The auxiliary width has both normalizing factors bounded below on
the scale of the original rank. -/
theorem auxiliary_normal_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K) (B : ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ B) :
    ∀ᶠ i in atTop, let a := s.params i
      let a' := auxiliaryParameters a (h i)
      let b' := Split.pure a' (K i)
      let σ := prefixNormalizer a'.n a'.d b'.m
      let τ := √(1-(a'.d:ℝ)/a'.n)
      let μ := a'.p*b'.m
      0 < a'.d ∧ 2*a'.d ≤ a'.n ∧ 0 < b'.m ∧ b'.m < a'.n ∧
      0 < b'.P ∧ b'.P/2 ≤ σ ∧ b'.P/4 ≤ σ*τ ∧ (K i:ℝ) ≤ μ ∧ μ-(K i:ℝ) ≤ B := by
  have hK := location_rank_tendsto hs hCase hLoc
  filter_upwards [location_prefix_mean hs hCase hLoc,hh,hLoc.1,hK.eventually_gt_atTop 0] with
    i hGeom hH hPure hk
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b' := Split.pure a' (K i)
  let P := b'.P
  let σ := prefixNormalizer a'.n a'.d b'.m
  let τ := √(1-(a'.d:ℝ)/a'.n)
  have ha : a.Valid := (hs.1 i).1
  have hr : 3 ≤ a.r := ha.1
  have hr' : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hd : 0 < a.d := hk.trans_le hPure.1
  have hd₂ : 2*a'.d ≤ a'.n := Nat.mul_le_mul_right _ (by omega : 2 ≤ a.r)
  have hN₀ : 0 < a'.n := Nat.mul_pos (by omega : 0 < a.r) hd
  have hN' : (0:ℝ) < a'.n := by exact_mod_cast hN₀
  have hN₁ : 0 < (a'.n:ℝ)-1 := by
    have h : (2:ℝ) ≤ a'.n := by exact_mod_cast ((show 2 ≤ 2*a'.d by change 2 ≤ 2*a.d; omega).trans hd₂)
    linarith only [h]
  have hna : a.n ≤ a'.n := by
    have hu := (hs.1 i).2.2.1
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hu
  have hm' : b'.m = width a (K i)-h i := auxiliary_width_eq a _ _ hH.1
  have hmN : (b'.m:ℝ) ≤ 3*a'.n/4 := by
    have h₀ : (b'.m:ℝ) ≤ width a (K i) := by rw [hm']; exact_mod_cast Nat.sub_le _ _
    have h₁ := hGeom.1
    change (width a (K i):ℝ) ≤ 3*a.n/4 at h₁
    have h₂ : (a.n:ℝ) ≤ a'.n := by exact_mod_cast hna
    linarith only [h₀,h₁,h₂]
  have hmN' : b'.m < a'.n := by
    exact_mod_cast (show (b'.m:ℝ) < a'.n by linarith only [hmN,hN'])
  have hm₀ : 0 < b'.m := by
    change 0 < (a.t-h i)+a.r*K i
    exact Nat.add_pos_right _ (Nat.mul_pos (by omega) hk)
  have hP : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hP₂ : P^2 = (K i:ℝ) := Real.sq_sqrt (by positivity)
  have hRate : (a'.d:ℝ)/a'.n ≤ 1/2 := by
    apply (div_le_iff₀ hN').mpr
    have h : (2:ℝ)*a'.d ≤ a'.n := by exact_mod_cast hd₂
    linarith only [h]
  have hτ : 1/2 ≤ τ := by
    dsimp [τ]
    apply (Real.le_sqrt (by norm_num) (by linarith only [hRate])).2
    nlinarith only [hRate]
  let μ := a'.p*b'.m
  have hμ : μ = (K i:ℝ)+((a.t-h i:ℕ):ℝ)/a.r := auxiliary_prefix_mean a _ _ (by omega) hd
  have hμ₀ : (K i:ℝ) ≤ μ := by rw [hμ]; exact le_add_of_nonneg_right (by positivity)
  have hμ₁ : μ-(K i:ℝ) ≤ B := by rw [hμ]; have hh := hH.2; change _ ≤ B at hh; linarith only [hh]
  have hβ : 1/4 ≤ 1-(b'.m:ℝ)/a'.n := by
    have h : (b'.m:ℝ)/a'.n ≤ 3/4 := (div_le_iff₀ hN').2 (by linarith only [hmN])
    linarith only [h]
  have hσ₂ : σ^2 = (a'.d:ℝ)*(b'.m*(1-(b'.m:ℝ)/a'.n))/((a'.n:ℝ)-1) :=
    Real.sq_sqrt (by positivity)
  have hσ : P/2 ≤ σ := by
    have hL₁ : μ*(1-(b'.m:ℝ)/a'.n) ≤ σ^2 := by
      rw [hσ₂]
      unfold μ Parameters.p
      rw [show (a'.d:ℝ)/a'.n*b'.m*(1-(b'.m:ℝ)/a'.n) =
        ((a'.d:ℝ)*(b'.m*(1-(b'.m:ℝ)/a'.n)))/a'.n by ring]
      apply div_le_div_of_nonneg_left (by positivity) hN₁
      linarith
    have hL₂ : P^2/4 ≤ μ*(1-(b'.m:ℝ)/a'.n) := by
      rw [hP₂]
      nlinarith only [mul_le_mul hμ₀ hβ (by norm_num : (0:ℝ) ≤ 1/4) (hμ₀.trans' (by positivity : (0:ℝ) ≤ K i))]
    have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
    by_contra! h
    nlinarith only [hL₁,hL₂,mul_pos (show 0 < P/2-σ by linarith) (show 0 < P/2+σ by linarith)]
  have hσp : 0 < σ := by linarith only [hσ,hP]
  have hστ : P/4 ≤ σ*τ := by
    nlinarith only [mul_le_mul hσ hτ (by norm_num : (0:ℝ) ≤ 1/2) hσp.le]
  exact ⟨hd,hd₂,hm₀,hmN',hP,hσ,hστ,hμ₀,hμ₁⟩

/-- At the auxiliary cut the block cutoff lies a bounded number
of ranks from the mean, so its probability is half up to O(1/P). -/
theorem auxiliary_rank_cdf_bound {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K) (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      let a' := auxiliaryParameters a (h i)
      let b' := Split.pure a' (K i)
      |density (slice a'.n a'.d) (fun X => prefixCount b'.m X ≤ K i)-(1/2:ℝ)| ≤
        C/b'.P := by
  obtain ⟨C,hC,hN⟩ := prefix_count_normal WindowCompare.permutation_bound
  refine ⟨2*C+4*B,by nlinarith only [hC,hB],?_⟩
  filter_upwards [auxiliary_normal_geometry hs hCase hLoc B hh] with i hi
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b' := Split.pure a' (K i)
  let P := b'.P
  let σ := prefixNormalizer a'.n a'.d b'.m
  let τ := √(1-(a'.d:ℝ)/a'.n)
  let μ := a'.p*b'.m
  obtain ⟨hd,hd₂,hm₀,hmN',hP,hσ,hστ,hμ₀,hμ₁⟩ := hi
  have hστp : 0 < σ*τ := by linarith only [hστ,hP]
  have hh := hN a'.n a'.d b'.m hd hd₂ hm₀ hmN' (K i)
  have hCast (X : Row a'.n) : ((prefixCount b'.m X:ℝ) ≤ (K i:ℝ)) ↔ prefixCount b'.m X ≤ K i := by
    exact_mod_cast (Iff.rfl : prefixCount b'.m X ≤ K i ↔ prefixCount b'.m X ≤ K i)
  simp only [hCast] at hh
  have hT : (a'.d:ℝ)*(b'.m/(a'.n:ℝ)) = μ := by unfold μ Parameters.p; ring
  rw [hT] at hh
  change |density _ _ - normalCDF (((K i:ℝ)-μ)/(σ*τ))| ≤ C/σ at hh
  have hErr : |((K i:ℝ)-μ)/(σ*τ)| ≤ 4*B/P := by
    rw [abs_div,abs_of_pos hστp,abs_of_nonpos (sub_nonpos.mpr hμ₀)]
    have h := div_le_div_of_nonneg_left hB (by positivity : 0 < P/4) hστ
    exact (div_le_div_of_nonneg_right (by linarith only [hμ₁]) hστp.le).trans
      (h.trans_eq (by ring))
  let z := ((K i:ℝ)-μ)/(σ*τ)
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ₀) hστp.le
  have hzero : normalCDF 0 = 1/2 := (LastTools.Phi_eq_gaussian 0).symm.trans LastTools.Phi_zero
  have hCDF : |normalCDF z-1/2| ≤ |z| := by
    rw [← hzero,abs_of_nonpos (sub_nonpos.mpr (normal_cdf_mono hz)),abs_of_nonpos hz]
    linarith only [normal_cdf_increment hz]
  refine (abs_sub_le _ (normalCDF (((K i:ℝ)-μ)/(σ*τ))) _).trans ?_
  refine (add_le_add hh (hCDF.trans hErr)).trans ?_
  have hCl := div_le_div_of_nonneg_left hC.le (by positivity : 0 < P/2) hσ
  change C/σ+4*B/P ≤ (2*C+4*B)/P
  exact (add_le_add_left hCl _).trans_eq (by ring)

end Window.Location
