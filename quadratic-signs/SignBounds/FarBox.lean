module
public import SignBounds.FarTerms
public import SignBounds.LinearTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Generated certificate. All mathematical claims are checked by Lean. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Certificate.Far
set_option maxHeartbeats 4000000


def Box (l u : ℕ) : Prop :=
  ∀ {s v : ℝ}, s = 15*(1-Real.cos (theta*v)) → 0 < s →
  3+(279/92)*(1-s)/s ≤ 3/v^2 →
  unit l ≤ 1-s → 1-s ≤ unit u →
  spectrum.H v < 3/4*spectrum.P 1 - spectrum.c 0

theorem join (m : ℕ) {l u : ℕ} (a : Box l m) (b : Box m u) : Box l u := by
  intro s v hs hp he hl hu
  rcases le_total (1-s) (unit m) with h|h
  · exact a hs hp he hl h
  · exact b hs hp he h hu

theorem leaf {l u : ℕ} (a2 a3 a4 a8 a13 : W)
    (h : (a2.M = 539796567 ∨ test l u 30198988800 (q2 l) (q2 u) 539796567 a2) ∧
    (a3.M = 5368710 ∨ test l u 60798594969501696000 (q3 l) (q3 u) 5368710 a3) ∧
    (a4.M = 209379656 ∨ test l u 122403739235981203939000320000 (q4 l) (q4 u) 209379656 a4) ∧
    (a8.M = 30064772 ∨ test l u 2010940648724219359937822969026635710744509476129322775347200000000 (q8 l) (q8 u) 30064772 a8) ∧
    (a13.M = 5368710 ∨ test l u 66512758966221350103403870930573414765814993792914564729302289400545797263003284836606620768183255040000000000000 (q13 l) (q13 u) 5368710 a13) ∧
    a2.M+a3.M+a4.M+a8.M+a13.M ≤ 249667647) : Box l u := by
  intro s v hs hp he hl hu
  obtain ⟨h2,h3,h4,h8,h13,hm⟩ := h
  have g2 := step2 a2 h2 hs hp he hl hu
  have g3 := step3 a3 h3 hs hp he hl hu
  have g4 := step4 a4 h4 hs hp he hl hu
  have g8 := step8 a8 h8 hs hp he hl hu
  have g13 := step13 a13 h13 hs hp he hl hu
  have hk : unit 249667647 < 3/4*spectrum.P 1-spectrum.c 0 := by
    rw [spectrum_one]
    norm_num [P,unit,D,spectrum]
  have hh := lt_of_le_of_lt (um hm) hk
  simp only [unit,Nat.cast_add,add_div] at hh
  change unit a2.M + unit a3.M + unit a4.M + unit a8.M + unit a13.M < _ at hh
  unfold LinSpectrum.H
  change (∑ j ∈ ({2,3,4,8,13} : Finset ℕ), |spectrum.c j| *
    |Real.cos (j*spectrum.θ*v)| ^ ((3:ℝ)/v^2)) < _
  simp only [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,8,13} : Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,8,13} : Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({8,13} : Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({13} : Finset ℕ)), Finset.sum_singleton]
  linarith only [g2,g3,g4,g8,g13,hh]
end QuadraticSigns.Certificate.Far