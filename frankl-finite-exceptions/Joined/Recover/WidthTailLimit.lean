module

public import Joined.Recover.WidthDeviationScale
public import Joined.Recover.WidthTwoTails

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The geometric bound tends to zero relative to the peak in the
large-deviation regime. Its decay distance may be any fixed fraction of W. -/
theorem width_tail_limit (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ c q₀ : ℝ) (hc : 0 < c) (hq₀ : 0 < q₀)
    (D : ℕ → ℕ)
    (hD : ∀ᶠ i in atTop, q₀*(s.params i).W ≤ D i)
    (hbound : ∀ᶠ i in atTop, let a := s.params i
      let q := Real.exp (-(c*a.ϑ^2))
      distantAtomMass a ρ ≤ 2*q^(D i)*peakAtom a/(1-q)) :
    LittleO (fun i => distantAtomMass (s.params i) ρ) (fun i => peakAtom (s.params i)) := by
  obtain ⟨hvp,hv,hdev⟩ := width_deviation_scale s hb hd
  have he := width_exponential_tendsto (mul_pos hc hq₀) hv hvp hdev
  have hsmall : ∀ᶠ i in atTop, c*(s.params i).ϑ^2 ≤ 1 := by
    have hs : Tendsto (fun i => c*(s.params i).ϑ^2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hv.pow 2)
    exact (hs.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono fun i h => h.le
  intro ε hε
  have hε' := he.eventually_lt_const (show 0 < ε*c/4 by positivity)
  filter_upwards [hbound,hD,hvp,hε',hsmall] with i hi hDi hpi hεi hsi
  let a := s.params i
  let v := a.ϑ
  let q := Real.exp (-(c*v^2))
  let Wmax := peakAtom a
  have hp : 0 < v := hpi
  have hp' : 0 < c*v^2 := by positivity
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden := width_exp_denominator hp'.le hsi
  change c*v^2/2 ≤ 1-q at hden
  have hpos : 0 < Wmax := peak_atom_positive a (hb.1 i).1
  have hmass : 0 ≤ distantAtomMass a ρ := Finset.sum_nonneg fun j _ => pure_atom_zero_or_pos a j
  have hpower : q^(D i) ≤ Real.exp (-(c*q₀)*v*a.lam) := by
    have hh := mul_le_mul_of_nonneg_left hDi hp'.le
    dsimp [q]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have heq : c*v^2*(q₀*a.W) = c*q₀*v*a.lam := by
      unfold Parameters.W
      change c*v^2*(q₀*(a.lam/v)) = _
      field_simp [hp.ne']
    rw [heq] at hh
    nlinarith only [hh]
  change |distantAtomMass a ρ| ≤ ε*|Wmax|
  rw [abs_of_nonneg hmass,abs_of_pos hpos]
  have hh : Real.exp (-(c*q₀)*v*a.lam)/v^2 ≤ ε*c/4 := hεi.le
  change distantAtomMass a ρ ≤ 2*q^(D i)*Wmax/(1-q) at hi
  calc
    _ ≤ 2*q^(D i)*Wmax/(1-q) := hi
    _ ≤ 2*Real.exp (-(c*q₀)*v*a.lam)*Wmax/(c*v^2/2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hden
      gcongr
    _ = (Real.exp (-(c*q₀)*v*a.lam)/v^2)*(4*Wmax/c) := by ring
    _ ≤ (ε*c/4)*(4*Wmax/c) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp [hc.ne']

end Window.Recover
