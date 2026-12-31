module
public import AsymmetricCovering.SuffixLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Accounting for the additive factorial slack in the label modulus. -/
@[expose] public section
namespace AsymmetricCovering
open Filter Topology
noncomputable section

def slack (m : ℕ) (ε η : ℝ) (t : ℕ) :=
  ε + m * (1 - (1-3*η)/(1+η+2*m.factorial/t))

theorem slack_limit (m : ℕ) (ε η : ℝ) (he : 0 < η) :
    Tendsto (slack m ε η) atTop (𝓝 (ε + 4*m*η/(1+η))) := by
  have ht : Tendsto (fun t : ℕ => 2*(m.factorial:ℝ)/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (2*(m.factorial:ℝ))
  have ha := (tendsto_const_nhds (x := 1+η)).add ht
  have hb := (tendsto_const_nhds (x := 1-3*η)).div ha (by positivity)
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  have hs := (tendsto_const_nhds (x := ε)).add (hc.const_mul (m:ℝ))
  rw [add_zero] at hs
  rw [show ε + 4*m*η/(1+η) = ε + m*(1-(1-3*η)/(1+η)) by field_simp; ring]
  exact hs

theorem limit_with_slack (R : ℕ) (b miss : ℕ → ℝ) (m : ℕ → ℕ)
    (hb : Tendsto b atTop (𝓝 (R.factorial : ℝ)))
    (hm : Tendsto miss atTop (𝓝 0)) (hn : ∀ i, 0 ≤ miss i)
    (hl : ∀ i, 0 < m i)
    (hf : ∀ i : ℕ, ∀ η : ℝ, 0 < η → η < 1/4 →
        ∀ᶠ t : ℕ in atTop, PrefixFamily (m i * t) R
          (2^R * b i / (((m i * t : ℕ):ℝ)^R * (1-3*η)^R)) (slack (m i) (miss i) η t)) :
    Tendsto (fun n : ℕ => (n : ℝ)^R * D n R / 2^n) atTop
      (𝓝 ((2 : ℝ)^R * R.factorial)) := by
  apply limit_of_prefix_families R b miss m hb hm hl
  intro i η he hu
  have hx : 0 < miss i + 4*m i*η/(1+η) := by
    have := hn i
    have := hl i
    positivity
  have hs := slack_limit (m i) (miss i) η he
  exact ⟨_,hs,(hs.eventually_const_lt hx |>.mono fun _ h => h.le).and (hf i η he hu)⟩

end
end AsymmetricCovering
