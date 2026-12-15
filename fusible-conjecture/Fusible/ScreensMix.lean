module

public import Fusible.Race

@[expose] public section

/-!
# step 1: ScreensOffStrip narrowed to mixed rows

The low-row half (`b < 3`) of `SW.ScreensOffStrip` is a theorem: at `v = 33/16` the window gives
`a + b ≥ 41/8`, so `b < 3` forces `a > 17/8`; at `v = 17/8` HIGH gives `a ≥ Z v > 17/8`. Medial
descent (`MD.paired_md`) then closes the row. What is left is the mixed half (`3 ≤ b`).
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace SM

/-- The low-row half of `SW.ScreensOffStrip`, proved. -/
theorem screens_low : ∀ P v a b n, PairedHigh P v a b n → (v = 33/16 ∨ v = 17/8) →
    b < 3 → HeightIHFromOne P → False := by
  intro P v a b n row hv hb ih
  have v94 : v < 9/4 := by rcases hv with rfl | rfl <;> norm_num
  have bb := Band.band_bounds row v94
  have wb := SW.window_bounds row
  have val : (a + b + 1) / 2 = S P := row.split.value
  have za : v + 2 * gapOf v ≤ a := row.high
  have gv := gapOf_pos v
  have ha : 17/8 ≤ a := by
    rcases hv with rfl | rfl
    · linarith [wb.1]
    · linarith
  exact MD.paired_md row ih ha hb (by linarith [bb.2.1])

/-- **Named premise:** the mixed off-strip rows at bases 33/16 and 17/8 (`3 ≤ b`).
Sources: the bound `E_a ≥ 4e` and the strip arithmetic. -/
def ScreensOffStripMixed : Prop := ∀ P v a b n, PairedHigh P v a b n → (v = 33/16 ∨ v = 17/8) →
  ¬ SW.InStrip v a → 3 ≤ b → HeightIHFromOne P → False

theorem screensOffStrip_of_mixed (h : ScreensOffStripMixed) : SW.ScreensOffStrip := by
  intro P v a b n row hv hs ih
  by_cases hb : b < 3
  · exact screens_low P v a b n row hv hb ih
  · exact h P v a b n row hv hs (le_of_not_gt hb) ih

end SM

/-- **7.1 below 13/4 (step 1)**: `conj_below_13_4_race` with `SW.ScreensOffStrip` narrowed to
its mixed half. -/
theorem conj_below_13_4_mix (race : Race.RaceBand) (scr : LowT.ScreenLow) (de : B2.DigitEdit2)
    (mix : SM.ScreensOffStripMixed) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) : IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_13_4_race race scr de (SM.screensOffStrip_of_mixed mix) iv hq hlt

end
end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.SM.screens_low
#print axioms FusibleNumber.TheoremC.HeightBridge.SM.screensOffStrip_of_mixed
#print axioms FusibleNumber.TheoremC.HeightBridge.conj_below_13_4_mix
