module

public import Fusible.CoarseShift
public import Fusible.SW
public import Fusible.LemmaT
public import Fusible.LDC

@[expose] public section

/-!
# Base 2 off its strip from the coarse-shift core 

`SW.Base2OffStrip` splits in Lean into:
* `b < 3` at an integer base : arithmetic, proved here;
* `a ≥ 17/8`: medial descent (`MD.paired_md`), already in Lean;
* `B = 3 - b ≥ λ = S 2 + 1 - S P`: the digit edit builds a fusible limit `w = u - k·H` in
  `(5/2, 3)`; that construction is the one named premise `DigitEdit2` below, and the contradiction
  is the Lean core `CS.coarse_shift`;
* `B < λ`: then `a < 2 S 2 - 2 = Z 2`, contrary to HIGH, proved here.
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace B2

/-- **Named premise:** the digit edit at base 2. In an off-strip base-2 row
with `a < 17/8` whose right deficit is at least the window slack, some fusible limit `w ∈ (5/2, 3)`
is `S P` lowered by a whole number of window units `H = m(2)·2^-n`. -/
def DigitEdit2 : Prop := ∀ P a b n, PairedHigh P 2 a b n → ¬ (33/16 - 1/256 ≤ a ∧ a < 33/16) →
  HeightIHFromOne P → a < 17/8 → S 2 + 1 - S P ≤ 3 - b →
  ∃ (w : ℚ) (k : ℕ), IsFusible w ∧ ¬ IsSucc w ∧ 5/2 < w ∧ w < 3 ∧ w = S P - k * (gapOf 2 / 2 ^ n)

/-- At base 2 every paired HIGH row has `b < 3`. -/
theorem b_lt_three {P a b : ℚ} {n : ℕ} (row : PairedHigh P 2 a b n) : b < 3 := by
  have bb := Band.band_bounds row (by norm_num)
  have sval : (a + b + 1) / 2 = S P := row.split.value
  have hi : S P < S 2 + 1 - (S 2 - 2) / 2 ^ (n + 1) := row.window.2.2.2.2.2
  have pd : 0 < (S 2 - 2) / 2 ^ (n + 1) := by
    apply div_pos _ (by positivity); simp only [S]; linarith [gapOf_pos (2 : ℚ)]
  have za : Z 2 ≤ a := row.high
  simp only [S, Z] at *
  linarith

/-- **Base 2 off its strip**, from the digit-edit premise and the Lean core. -/
theorem base2OffStrip_of_digitEdit (de : DigitEdit2) : SW.Base2OffStrip := by
  intro P a b n row hs ih
  have b3 := b_lt_three row
  have bb := Band.band_bounds row (by norm_num)
  by_cases ha : 17/8 ≤ a
  · exact MD.paired_md row ih ha b3 (by linarith [bb.2.1])
  push_neg at ha
  by_cases hB : S 2 + 1 - S P ≤ 3 - b
  · obtain ⟨w, k, hw, hwl, w₅₂, w₃, hwd⟩ := de P a b n row hs ih ha hB
    exact CS.coarse_shift row (by norm_num) Band.two_limit'.2.2 ih hw hwl (by linarith) hwd
      (by linarith)
  · push_neg at hB
    have sval : (a + b + 1) / 2 = S P := row.split.value
    have za : Z 2 ≤ a := row.high
    simp only [S, Z] at *
    linarith

end B2

/-- **7.1 below 13/4**: `Band.conj_below_13_4_of_three` applied with `SW.Base2OffStrip` replaced by the
narrower digit-edit premise `B2.DigitEdit2`. -/
theorem conj_below_13_4_base2 (ldc : Band.LDCBand) (scr : LowT.ScreenLow) (de : B2.DigitEdit2)
    (sos : SW.ScreensOffStrip) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) : IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Band.conj_below_13_4_of_three (Band.strictStarBand_of_ldc ldc)
    (MD.lowRowsBand_of_residual (LowT.lowRowsResidual_of_screen scr))
    (SW.baseBand_of_screens (B2.base2OffStrip_of_digitEdit de) sos) iv hq hlt

end
end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.B2.b_lt_three
#print axioms FusibleNumber.TheoremC.HeightBridge.B2.base2OffStrip_of_digitEdit
#print axioms FusibleNumber.TheoremC.HeightBridge.conj_below_13_4_base2
