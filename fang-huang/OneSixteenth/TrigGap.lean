module
public import OneSixteenth.TrigGap.Core
public import OneSixteenth.TrigGap.SignOff2

@[expose] public section


/-! The first-level bounds h1 and h1′ at density one sixteenth.
Conventions: `F` down-closed of density `1/16`, `OffLocal F`, `w = lev F 1`, `b = coe F {i}` the
largest bias (`chi {i} = -1` on `true`, so down-closed biases are `≥ 0`). -/
namespace FangHuang
open Finset Real
variable {n : ℕ}

/-- **h1, small-bias branch.** If `4b² ≤ w` for the largest bias `b`, then `w ≤ 3.98`. -/
theorem trig_small_h1 (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hoff : OffLocal F) (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i})
    (hsmall : 4 * coe F {i} ^ 2 ≤ lev F 1) : lev F 1 ≤ 398/100 := by
  by_contra hc
  push Not at hc
  have key := TG.core F hF hd hoff i hmax hsmall (by linarith) (14849/10000) (fun _ => True) trivial
    (fun a h0 h1 hs off _ => sign_off a h0 h1 hs fun B hB => by linarith [off B hB])
  have hw : 0 < lev F 1 := by linarith
  have ss := sq_sqrt hw.le
  nlinarith [sqrt_nonneg (lev F 1)]

/-- **h1′, small-bias branch.** If `4b² ≤ w` and `b ≥ 3/4` for the largest bias `b`, then
`w ≤ 3.97`. Uses the certificate `TG.sign_off2` (goal `1.4774`, cut `∃ j, 3/4 ≤ a_j`). -/
theorem trig_small_h1' (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hoff : OffLocal F) (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i})
    (hsmall : 4 * coe F {i} ^ 2 ≤ lev F 1) (hb : 3/4 ≤ coe F {i}) : lev F 1 ≤ 397/100 := by
  have h1 := trig_small_h1 F hF hd hoff i hmax hsmall
  by_contra hc
  push Not at hc
  have hw : 0 < lev F 1 := by linarith
  have ss := sq_sqrt hw.le
  have s0 := sqrt_nonneg (lev F 1)
  have s2 : √(lev F 1) ≤ 2 := by nlinarith
  have hs : 0 < √(lev F 1) := sqrt_pos.mpr hw
  have hP : ∃ j, 3/4 ≤ 2 / √(lev F 1) * coe F {j} := ⟨i, by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; nlinarith⟩
  have key := TG.core F hF hd hoff i hmax hsmall hc (14774/10000) (fun a => ∃ j, 3/4 ≤ a j) hP
    (fun a h0 h1 hs off cut => TG.sign_off2 a h0 h1 hs off cut)
  nlinarith

/-- **h1.** For the largest bias `b = coe F {i}`, `w ≤ 3.98`, given the large-bias branch `4b² > w`. -/
theorem trig_h1 (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hoff : OffLocal F) (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i})
    (hbig : 4 * coe F {i} ^ 2 > lev F 1 → lev F 1 ≤ 397/100) : lev F 1 ≤ 398/100 := by
  by_cases h : 4 * coe F {i} ^ 2 ≤ lev F 1
  · exact trig_small_h1 F hF hd hoff i hmax h
  · linarith [hbig (lt_of_not_ge h)]

/-- **h1′.** For the largest bias `b = coe F {i} ≥ 3/4`, `w ≤ 3.97`, given the large-bias branch. -/
theorem trig_h1' (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hoff : OffLocal F) (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i}) (hb : 3/4 ≤ coe F {i})
    (hbig : 4 * coe F {i} ^ 2 > lev F 1 → lev F 1 ≤ 397/100) : lev F 1 ≤ 397/100 := by
  by_cases h : 4 * coe F {i} ^ 2 ≤ lev F 1
  · exact trig_small_h1' F hF hd hoff i hmax h hb
  · exact hbig (lt_of_not_ge h)

end FangHuang
