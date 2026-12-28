module

public import Joined.Location.EndMixtures
public import Joined.Location.LocationReference

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- The constant positive renormalization required by the exact
normalization in H. -/
noncomputable def locationHomogeneous (s : Sequence) (ε : ℝ) : HomogeneousSequence where
  r := fun i => (s.params i).r
  d := fun i => (s.params i).d
  test := locationF0 s ε
  coeff := fun i x =>
    √((((s.params i).r*(s.params i).d-1:ℕ):ℝ)/((s.params i).r*(s.params i).d:ℕ))*
      locationReference s ε i x

theorem location_homogeneous_valid {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) :
    (locationHomogeneous s ε).Valid ε := by
  let S := locationHomogeneous s ε
  let L i := S.N i
  let d i := S.d i
  let r i := S.r i
  let v i := locationReference s ε i
  let t i := √(((L i-1:ℕ):ℝ)/(L i:ℝ))
  obtain ⟨hNorm,hV,hMax,hFit⟩ := location_reference_properties hs hCase hf ε hε hε₁
  have hG := location_end_tests_valid hs hCase hf ε hε hε₁
  have hr := hs.2.1
  have hd := (parameter_growth hs).2
  have hSize : ∀ᶠ i in atTop, 1 < L i := by
    filter_upwards [hr.eventually_ge_atTop 2,hd.eventually_gt_atTop 0] with i hi hj
    exact lt_of_lt_of_le (show 1 < r i by exact hi) (Nat.le_mul_of_pos_right _ hj)
  have hT₀ (i : ℕ) (hi : 1 < L i) : 0 < t i :=
    Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < L i-1 by omega))
      (by exact_mod_cast (show 0 < L i by omega)))
  have hT₁ (i : ℕ) : t i ≤ 1 := by
    unfold t
    refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le (L i) 1) (by positivity)
  refine ⟨hr,hd,?_,?_,?_⟩
  · filter_upwards [hV,hG,hSize,hr.eventually_gt_atTop 0,hd.eventually_gt_atTop 0]
        with i hi hgi hLi hri hdi
    have hT := hT₀ i hLi
    refine ⟨hgi.1,?_,?_,?_,?_⟩
    · intro rows hRows
      exact hgi.2.2.2.1 rows (fun j => ⟨(hRows j).1,
        lt_of_lt_of_le (hRows j).2 (hgi.2.2.1 _ (hRows j).1)⟩)
    · exact fun x y hxy => mul_le_mul_of_nonneg_left (hi.1 hxy) hT.le
    · change ∑ x, t i*v i x = 0
      rw [← mul_sum,hi.2.1,mul_zero]
    · change (d i:ℝ)*(∑ x, (t i*v i x)^2)/((L i-1:ℕ):ℝ) = 1
      have hV₂ : ∑ x, (v i x)^2 = r i := hi.2.2.1
      have hT₂ : (t i)^2 = ((L i-1:ℕ):ℝ)/(L i:ℝ) := Real.sq_sqrt (by positivity)
      have hL : (L i:ℝ) = (r i:ℝ)*d i := by change ((r i*d i:ℕ):ℝ) = _; exact Nat.cast_mul _ _
      have hL₁ : (((L i-1:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (show 0 < L i-1 by omega).ne'
      have hR : (r i:ℝ) ≠ 0 := by exact_mod_cast hri.ne'
      have hD : (d i:ℝ) ≠ 0 := by exact_mod_cast hdi.ne'
      simp only [mul_pow,← mul_sum,hV₂,hT₂,hL]
      field_simp
  · refine tendsto_const_nhds.squeeze hMax (fun i => by unfold HomogeneousSequence.tau maxAbs; positivity) ?_
    intro i
    change maxAbs (fun x => t i*v i x) ≤ maxAbs (v i)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro x _
    apply le_trans _ (le_sup (f := fun x => (|v i x|).toNNReal) (mem_univ x))
    apply Real.toNNReal_mono
    rw [abs_mul,abs_of_nonneg (by unfold t; positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hT₁ i)
  · apply hFit.congr'
    filter_upwards [hSize] with i hi
    have hh := halfspace_score_pos_scale (v i) (hT₀ i hi)
    change halfspaceScore (S.coeff i) = halfspaceScore (v i) at hh
    change expectation (slice (L i) (d i)) (fun X => |locationF0 s ε i X-halfspaceScore (v i) X|) =
      expectation (slice (L i) (d i)) (fun X => |locationF0 s ε i X-halfspaceScore (S.coeff i) X|)
    rw [hh]

end Window.Location
