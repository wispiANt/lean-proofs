module
public import Mixed

@[expose] public section
noncomputable section
open MeasureTheory
namespace OrderGap

/-- Uniform superexponential bias for oriented, unlabelled planar order types. -/
theorem unlabelled_gap (n : ℕ) (hn : 2^88 ≤ n) (μ : Measure Point)
    [IsProbabilityMeasure μ] (hμ : LineNull μ) :
    Gap n μ ((n : ℝ) ^ ((n : ℝ) / 30)) := by
  let k := (n+1)/10
  let h := n-2*k
  let r := k/4
  let m := h-6*k
  obtain ⟨hn',hm1,hm2,hh,hnk,hr,hr'⟩ := padding n hn
  let e : Split n h k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let v : Layout h k m := Fintype.equivOfCardEq (by
    simp only [Corner,Center,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    omega)
  obtain ⟨H,hc,hg⟩ := anchors_exist v (by omega) (by omega)
  have aa := equal_bound e ⟨0,by omega⟩ (hg false).1
  have bb := equal_bound e ⟨0,by omega⟩ (hg true).1
  have ab := mixed_bound e v (by omega) (show r ≤ k by omega) (by omega) H hc (fun b => (hg b).2)
  exact gap_from_extensions μ e hn hμ hnk hh hr hr' (flag_meas _) (flag_meas _) _ _ _ aa bb ab

theorem exponential_gap (n : ℕ) (hn : 2^88 ≤ n) (μ : Measure Point)
    [IsProbabilityMeasure μ] (hμ : LineNull μ) :
    Gap n μ (2 ^ n) :=
  exponential_of_gap μ hn (unlabelled_gap n hn μ hμ)

end OrderGap
