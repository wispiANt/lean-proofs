module

public import Joined.Location.LocationClippedProjection

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

set_option maxHeartbeats 750000 in
/-- The intrinsic budget for H on a concrete clipped score. The former
parallel regression contributes only the squared clip displacement. -/
theorem location_clipped_budget {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in atTop, let S := locationClipped hs ε v
      let E := (∑ x,(v i x-locationReference s ε i x)^2)/(S.r i:ℝ)
      S.budget i ≤ S.tau i+16*E+4*e*maxAbs (v i)+
        4*(locationGain hs ε i)^(3/2:ℝ)*(momC 4*(4+2/(ε/8)))^(1/2:ℝ) := by
  let S := locationClipped hs ε v
  let m := ε/8
  obtain ⟨hNorm,hRef,_,_⟩ := location_reference_properties hs hCase hf ε hε hε₁
  have hG := location_end_tests_valid hs hCase hf ε hε hε₁
  have hMass := location_cell_variance_mass hs hCase ε hε hε₁
  have hTh := location_clipped_threshold_projection hs hCase ε hε hε₁ v hV hMax e he
  have hr := hs.2.1.eventually_ge_atTop 2
  have hd := (parameter_growth hs).2.eventually_gt_atTop 0
  filter_upwards [hRef,hG,hMass,hTh,hV,hr,hd,
    hNorm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hu hg hm hT hv hri hdi hNi
  let U := locationReference s ε i
  let E := (∑ x,(v i x-U x)^2)/(S.r i:ℝ)
  let B := maxAbs (v i)
  let I : Fin (S.N i) → ℕ := cellIndex (locationCellWidth (s.params i) ε)
  let Q := locationF0 s ε i
  let c := √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))
  let a := locationRegressionNorm s ε i
  have hD : 2*S.d i ≤ S.N i := Nat.mul_le_mul_right _ hri
  have hdL : S.d i < S.N i := by have h : 0 < S.d i := hdi; omega
  have hL : 1 < S.N i := by have h : 0 < S.d i := hdi; omega
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < S.N i-1 by omega))
    (by exact_mod_cast (show 0 < S.N i by omega)))
  have hCB : S.coeff i = fun x => c*v i x := rfl
  have hB₀ : 0 ≤ B := by unfold B maxAbs; positivity
  have hr' : (0:ℝ) < S.r i := by
    have h : 2 ≤ S.r i := hri
    exact_mod_cast (show 0 < S.r i by omega)
  have hV₀ : ∑ x,S.coeff i x = 0 := by
    rw [hCB]
    change ∑ x,c*v i x = 0
    rw [← mul_sum,hv.2.1,mul_zero]
  have hV₂ : 0 < ∑ x, (S.coeff i x)^2 := by
    rw [hCB]
    change 0 < ∑ x, (c*v i x)^2
    simp only [mul_pow,← mul_sum,show (∑ x,(v i x)^2) = S.r i from hv.2.2.1]
    positivity
  have hOff (x y : Fin (S.N i)) (he : I x = I y) : S.coeff i x = S.coeff i y := by
    exact congrArg (fun z : ℝ => c*z) (hv.2.2.2 x y he)
  have hInv (x y : Fin (S.N i)) (he : I x = I y) (X : Row (S.N i)) :
      S.test i (X.map (Equiv.swap x y).toEmbedding) = S.test i X :=
    cell_average_swap I _ x y he X
  have hDiff (X : Row (S.N i)) (hX : X ∈ slice (S.N i) (S.d i)) :
      0 ≤ S.test i X-Q X ∧ S.test i X-Q X ≤ 1 := by
    have hFG : Q X ≤ S.test i X := hg.2.2.1 X hX
    have hF : 0 ≤ Q X := (hg.1.1 X hX).1
    have hG : S.test i X ≤ 1 := (hg.2.1.1 X hX).2
    exact ⟨sub_nonneg.mpr hFG, by linarith only [hF,hG]⟩
  have hE₀ : 0 ≤ E := by unfold E; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hr'.le
  have hLin (w : Fin (S.N i) → ℝ) (hw : ∑ x, w x = 0)
      (hvw : ∑ x, S.coeff i x*w x = 0)
      (hW : vfac (univ : Row (S.N i)) (S.d i)*(∑ x,w x^2) ≤ 1) :
      (smean (univ : Row (S.N i)) (S.d i) (fun X => Q X*score w X))^2 ≤ 8*E := by
    have hPar (x : Fin (S.N i)) (_ : x ∈ (univ : Row (S.N i))) :
        _root_.Location.regressionCoeff (univ : Row (S.N i)) (S.d i) Q x = a*U x :=
      hu.2.2.2.1 x
    have hOrth : ∑ x,v i x*w x = 0 := by
      rw [hCB] at hvw
      change ∑ x,(c*v i x)*w x = 0 at hvw
      simp only [mul_assoc,← mul_sum] at hvw
      exact (mul_eq_zero.mp hvw).resolve_left hc.ne'
    have hp : (S.d i:ℝ)/((univ : Row (S.N i)).card:ℝ) = 1/(S.r i:ℝ) := by
      simp only [card_univ,Fintype.card_fin]
      change (S.d i:ℝ)/((S.r i*S.d i:ℕ):ℝ) = _
      have hh : (0:ℝ) < S.d i := by exact_mod_cast hdi
      push_cast
      field_simp
    have hE : ((S.d i:ℝ)/(univ : Row (S.N i)).card)*(∑ x,(U x-v i x)^2) ≤ E := by
      rw [hp,one_div_mul_eq_div]
      apply le_of_eq
      unfold E
      congr 1
      exact sum_congr rfl fun x _ => by ring
    have h := _root_.Location.parallel_regression_clip_error (univ : Row (S.N i)) (S.d i)
      hdi (by simpa using hdL) (by simpa using hD) Q U (v i) w a E hPar hw hOrth hW hE
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hA : a ≤ 2 := le_of_lt (show a < 2 from hNi)
    exact h.trans (by
      have hA₂ : a^2 ≤ 4 := by nlinarith only [mul_le_mul hA hA ha (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith only [mul_le_mul_of_nonneg_right hA₂ hE₀])
  have hBudget := homogeneous_cell_budget S i hdi hdL hD I Q m (e*B) (8*E)
    (by unfold m; positivity) (mul_nonneg he.le hB₀) hV₀ hV₂ hm hOff hInv hDiff hLin hT
  change S.budget i ≤ S.tau i+16*E+4*e*B+
    4*(locationGain hs ε i)^(3/2:ℝ)*(momC 4*(4+2/m))^(1/2:ℝ)
  exact hBudget.trans_eq (by change _ = S.tau i+16*E+4*e*B+
    4*(S.average i (S.test i)-S.average i Q)^(3/2:ℝ)*(momC 4*(4+2/m))^(1/2:ℝ); ring)

end Window.Location
