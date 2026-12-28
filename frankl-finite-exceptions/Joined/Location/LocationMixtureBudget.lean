module

public import Joined.Location.HomogeneousProjection
public import Joined.Location.LocationBenchmarkMean
public import Joined.Location.LocationMixturePrelude

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

set_option maxHeartbeats 850000 in
/-- The finite mixture bound for the exact data of §19.9(1). -/
theorem location_mixture_budget {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (e : ℝ) (he : 0 < e)
    (θ : ℕ → ℝ) (hθ : ∀ᶠ i in atTop, θ i ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ i in atTop,
      let S := locationHomogeneous s ε
      let g (i : ℕ) : Test (S.N i) := locationG0 s hs ε i
      let T := S.mixture g θ
      let B := maxAbs (locationReference s ε i)
      let m := ε/8
      T.budget i ≤ B+4*e*B+
        4*(θ i*(S.average i (g i)-S.average i (S.test i)))^(3/2:ℝ)*
          (momC 4*(4+2/m))^(1/2:ℝ) := by
  let S := locationHomogeneous s ε
  let g (i : ℕ) : Test (S.N i) := locationG0 s hs ε i
  let T := S.mixture g θ
  let m := ε/8
  obtain ⟨hNorm,hRef,hMax,hFit⟩ := location_reference_properties hs hCase hf ε hε hε₁
  have hG := location_end_tests_valid hs hCase hf ε hε hε₁
  have hMass := location_cell_variance_mass hs hCase ε hε hε₁
  have hTh := location_reference_threshold_projection hs hCase hf ε hε hε₁ e he
  have hV := (location_homogeneous_valid hs hCase hf ε hε hε₁).2.2.1
  have hr := hs.2.1.eventually_ge_atTop 2
  have hd := (parameter_growth hs).2.eventually_gt_atTop 0
  filter_upwards [hRef,hG,hMass,hTh,hV,hr,hd,hθ] with i hi hg hm hT hv hri hdi hθi
  let v : Fin (S.N i) → ℝ := locationReference s ε i
  let B := maxAbs v
  let I : Fin (S.N i) → ℕ := cellIndex (locationCellWidth (s.params i) ε)
  let Q (x : Row (S.N i)) := S.test i x
  let c := √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))
  have hD : 2*S.d i ≤ S.N i := Nat.mul_le_mul_right _ hri
  have hdL : S.d i < S.N i := by have h : 0 < S.d i := hdi; omega
  have hL : 1 < S.N i := by have h : 0 < S.d i := hdi; omega
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < S.N i-1 by omega))
    (by exact_mod_cast (show 0 < S.N i by omega)))
  have hc₁ : c ≤ 1 := by
    apply (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le (S.N i) 1) (by positivity)
  have hCB : T.coeff i = fun x => c*v x := rfl
  have hB₀ : 0 ≤ B := by unfold B maxAbs; positivity
  have hτ : T.tau i ≤ B := by
    change maxAbs (T.coeff i) ≤ maxAbs v
    rw [hCB]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro x _
    refine le_trans ?_ (le_sup (f := fun x => (|v x|).toNNReal) (mem_univ x))
    apply Real.toNNReal_mono
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hc₁
  have hV₂ : 0 < ∑ x, (T.coeff i x)^2 := by
    have hri' : 2 ≤ S.r i := hri
    have hr' : (0:ℝ) < S.r i := by exact_mod_cast (by omega : 0 < S.r i)
    rw [hCB]
    simp only [mul_pow,← mul_sum]
    change 0 < c^2*(∑ x, (v x)^2)
    have hEnergy : ∑ x, (v x)^2 = S.r i := hi.2.2.1
    rw [hEnergy]
    positivity
  have hOff (x y : Fin (S.N i)) (he : I x = I y) : T.coeff i x = T.coeff i y := by
    exact congrArg (fun z : ℝ => c*z) (hi.2.2.2.2 x y he)
  have hInv (x y : Fin (S.N i)) (he : I x = I y) (X : Row (S.N i)) :
      T.test i (X.map (Equiv.swap x y).toEmbedding) = T.test i X := by
    change (1-θ i)*Q (X.map (Equiv.swap x y).toEmbedding)+θ i*g i (X.map (Equiv.swap x y).toEmbedding) =
      (1-θ i)*Q X+θ i*g i X
    have hh₁ : Q (X.map (Equiv.swap x y).toEmbedding) = Q X := cell_average_swap I _ x y he X
    have hh₂ : g i (X.map (Equiv.swap x y).toEmbedding) = g i X := cell_average_swap I _ x y he X
    rw [hh₁,hh₂]
  have hDiff (X : Row (S.N i)) (hX : X ∈ slice (S.N i) (S.d i)) :
      0 ≤ T.test i X-Q X ∧ T.test i X-Q X ≤ 1 := by
    have hfg : Q X ≤ g i X := hg.2.2.1 X hX
    have hF : 0 ≤ Q X := (hg.1.1 X hX).1
    have hG : g i X ≤ 1 := (hg.2.1.1 X hX).2
    change 0 ≤ (1-θ i)*Q X+θ i*g i X-Q X ∧ (1-θ i)*Q X+θ i*g i X-Q X ≤ 1
    rw [show (1-θ i)*Q X+θ i*g i X-Q X = θ i*(g i X-Q X) by ring]
    exact ⟨mul_nonneg hθi.1 (sub_nonneg.mpr hfg),
      (mul_le_mul hθi.2 (show g i X-Q X ≤ 1 by linarith only [hG,hF])
        (sub_nonneg.mpr hfg) zero_le_one).trans_eq (one_mul _)⟩
  have hLin (w : Fin (S.N i) → ℝ) (hw : ∑ x, w x = 0)
      (hvw : ∑ x, T.coeff i x*w x = 0) :
      smean (univ : Row (S.N i)) (S.d i) (fun X => Q X*score w X) = 0 := by
    have hPar (x : Fin (S.N i)) (_ : x ∈ (univ : Row (S.N i))) :
        _root_.Location.regressionCoeff (univ : Row (S.N i)) (S.d i) Q x =
          (locationRegressionNorm s ε i/c)*T.coeff i x := by
      change locationRegression s ε i x = _
      rw [hCB,hi.2.2.2.1 x]
      field_simp
      rfl
    exact _root_.Location.parallel_regression_pairing_zero (univ : Row (S.N i)) (S.d i)
      hdi (by simpa using hdL) Q (T.coeff i) w _ hPar hw hvw
  have hBudget := homogeneous_cell_budget T i hdi hdL hD I Q m (e*B) 0
    (by unfold m; positivity) (mul_nonneg he.le hB₀) hv.2.2.2.1 hV₂ hm hOff hInv hDiff
    (fun w hw hvw _ => by
      have h := congrArg (fun z : ℝ => z^2) (hLin w hw hvw)
      exact le_of_eq (h.trans (by norm_num))) hT
  have hA : T.average i (T.test i)-T.average i Q = θ i*(S.average i (g i)-S.average i (S.test i)) := by
    change (S.mixture g θ).average i ((S.mixture g θ).test i)-S.average i (S.test i) = _
    rw [mean_mixture]
    ring
  rw [hA] at hBudget
  change T.budget i ≤ B+4*e*B+4*(θ i*(S.average i (g i)-S.average i (S.test i)))^(3/2:ℝ)*
    (momC 4*(4+2/m))^(1/2:ℝ)
  linarith only [hBudget,hτ]

end Window.Location
