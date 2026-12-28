module

public import Chord.ChordFiniteClosingLevel
public import Chord.ChordLemma10Curvature
public import Chord.ChordClosingInterpolation

@[expose] public section

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_le_quota_of_closing {d : ℕ} (hd : 0 < d)
    {m L u c f q δ₀ m₁ m₂ Vcap : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L) (hc : 0 < c)
    (hf : f ∈ Ioo (0 : ℝ) 1) (hcap : 0 < Vcap) :
    let h := 1/(d : ℝ)
    let b := c*h
    let D := 1-2*u*h-b
    let Vi := u*(1-u*h)
    let Vj := Vi+c*D
    let e := f*(1-b)-2*u*h-(1-f)*q
    let Vhat := Vi+f*c*e
    let δ := δ₀+f*(c-1)
    let G (V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
    let θ := if Vi ≤ Vhat then (Vhat-Vi)*Vj/(Vhat*c*D) else 0
    let γ := (f-θ)/(f*(1-f))
    let X := (c-1)/(c*h)+(1-f)*m₂+f*m₁
    0 < Vi → 0 < D → Vcap ≤ Vhat → Vhat ≤ Vj →
    ((Vi < Vcap ∧ G Vi ≤ δ) ∨ δ = 1) →
    G Vi = δ₀-m₁*f*c*h → G Vj = δ₀+c-1+m₂*(1-f)*c*h →
    (∀ t ∈ Ioo Vi Vj, (2-m)/3 ≤ G t → ChordLemma10CurvatureTests d m (G t) t) →
    m₂-m₁ ≤ γ*X →
    G Vcap ≤ δ := by
  intro h b D Vi Vj e Vhat δ G θ γ X hvi hD hcaple hhat hjump hi hj hPoint hClosing
  have hh : 0 < h := div_pos zero_lt_one (Nat.cast_pos.mpr hd)
  have hvj : Vi < Vj := lt_add_of_pos_right Vi (mul_pos hc hD)
  apply le_of_not_gt
  intro habove
  have proveFalse (hθ₀ : 0 ≤ θ) (hinterp : δ < (1-θ)*G Vi+θ*G Vj) : False := by
    rw [hi,hj] at hinterp
    have hbad := (chord_closing_comparison hf.1 hf.2 hc hh hθ₀ hinterp).2
    exact (not_lt_of_ge hClosing) hbad
  by_cases hV : Vi ≤ Vhat
  · have hθ : θ = (Vhat-Vi)*Vj/(Vhat*c*D) := ite_eq_left hV
    have hrec := chord_reciprocal_interpolation_gamma hc hf.1 hf.2 hvi hD hV hhat
    change 1/Vhat = (1-(Vhat-Vi)*Vj/(Vhat*c*D))/Vi+
        ((Vhat-Vi)*Vj/(Vhat*c*D))/Vj ∧
      0 ≤ (Vhat-Vi)*Vj/(Vhat*c*D) ∧ (Vhat-Vi)*Vj/(Vhat*c*D) ≤ 1 ∧ _ at hrec
    rw [← hθ] at hrec
    have hrec' : Vhat⁻¹ = (1-θ)*Vi⁻¹+θ*Vj⁻¹ := by
      simpa only [one_div,div_eq_mul_inv,one_mul] using hrec.1
    have hAboveHat := finiteChordLevel_above_deficit_persists hd hm hL hvi hcap hcaple habove hjump
    have hbranch : G Vi < G Vhat ∨ δ = 1 :=
      hjump.imp (fun hu => hu.2.trans_lt hAboveHat) id
    exact proveFalse hrec.2.1
      (finiteChordLevel_reciprocal_interpolation_of_lemma10_tests hd hm hL hvi hV hhat hvj
        ⟨hrec.2.1,hrec.2.2.1⟩ hrec' hPoint hAboveHat hbranch)
  · have hθ : θ = 0 := ite_eq_right hV
    have hcapVi : Vcap ≤ Vi := hcaple.trans (le_of_not_ge hV)
    have hδ : δ = 1 := hjump.resolve_left (fun hh => (not_lt_of_ge hcapVi) hh.1)
    have hAboveVi := finiteChordLevel_above_deficit_persists hd hm hL hvi hcap hcapVi habove (Or.inr hδ)
    exact proveFalse (by rw [hθ]) (by simpa only [hθ,sub_zero,one_mul,zero_mul,add_zero] using hAboveVi)

end Chord.AnalyticKernel
