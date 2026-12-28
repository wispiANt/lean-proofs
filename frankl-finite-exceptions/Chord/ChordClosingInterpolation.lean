module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

theorem chord_reciprocal_interpolation_gamma {u c f h q : ℝ}
    (hc : 0 < c) (hf : 0 < f) (hf₁ : f < 1)
    (hVi : 0 < u*(1-u*h)) (hD : 0 < 1-2*u*h-c*h) :
    let b := c*h
    let D := 1-2*u*h-b
    let Vi := u*(1-u*h)
    let Vj := Vi+c*D
    let e := f*(1-b)-2*u*h-(1-f)*q
    let Vhat := Vi+f*c*e
    let θ := (Vhat-Vi)*Vj/(Vhat*c*D)
    Vi ≤ Vhat → Vhat ≤ Vj →
      1/Vhat = (1-θ)/Vi+θ/Vj ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      (f-θ)/(f*(1-f)) = ((1-b+q)*Vi-c*e*D)/(D*Vhat) := by
  intro b D Vi Vj e Vhat θ hi hj
  have hVi' : 0 < Vi := hVi
  have hD' : 0 < D := hD
  have hv : 0 < Vhat := hVi'.trans_le hi
  have hvj : 0 < Vj := hv.trans_le hj
  have hdn : 0 < Vhat*c*D := mul_pos (mul_pos hv hc) hD
  have hθ₀ : 0 ≤ θ := div_nonneg (mul_nonneg (sub_nonneg.mpr hi) hvj.le) hdn.le
  have hθ₁ : θ ≤ 1 := (div_le_one hdn).mpr (by
    have he : Vj-Vi = c*D := by dsimp only [Vj]; ring
    calc
      _ ≤ Vhat*(Vj-Vi) := by nlinarith only [mul_nonneg hVi'.le (sub_nonneg.mpr hj)]
      _ = _ := by rw [he,mul_assoc])
  refine ⟨?_,hθ₀,hθ₁,?_⟩
  · dsimp only [θ]
    field_simp [hVi'.ne',hv.ne',hvj.ne',hc.ne',hD'.ne']
    dsimp only [Vj]
    ring
  · have hed : e-D = -(1-f)*(1-b+q) := by dsimp only [e,D,b]; ring
    have hvh : Vhat-Vi = f*c*e := by dsimp only [Vhat]; ring
    dsimp only [θ]
    rw [hvh]
    field_simp [hv.ne',hc.ne',hD'.ne',hf.ne',(sub_pos.mpr hf₁).ne']
    dsimp only [Vj,Vhat]
    rw [show e = D-(1-f)*(1-b+q) by linarith only [hed]]
    ring

theorem chord_closing_comparison {f θ c h δ₀ m₁ m₂ : ℝ}
    (hf : 0 < f) (hf₁ : f < 1) (hc : 0 < c) (hh : 0 < h) (hθ : 0 ≤ θ)
    (hinterp : δ₀+f*(c-1) <
      (1-θ)*(δ₀-m₁*f*c*h)+θ*(δ₀+c-1+m₂*(1-f)*c*h)) :
    let γ := (f-θ)/(f*(1-f))
    let X := (c-1)/(c*h)+(1-f)*m₂+f*m₁
    γ ≤ 1/(1-f) ∧ γ*X < m₂-m₁ := by
  intro γ X
  have hfD := mul_pos hf (sub_pos.mpr hf₁)
  have hch := mul_pos hc hh
  have hγ : γ ≤ 1/(1-f) := by
    dsimp only [γ]
    rw [show 1/(1-f) = f/(f*(1-f)) by field_simp [hf.ne']]
    exact div_le_div_of_nonneg_right (sub_le_self _ hθ) hfD.le
  refine ⟨hγ,?_⟩
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hfD.le hch.le)
  have he : γ*X*(f*(1-f)*(c*h)) =
      (f-θ)*(c-1)+(f-θ)*((1-f)*m₂+f*m₁)*(c*h) := by
    dsimp only [γ,X]
    field_simp [hf.ne',(sub_pos.mpr hf₁).ne',hc.ne',hh.ne']
    ring
  rw [he]
  nlinarith only [hinterp]

end Chord
