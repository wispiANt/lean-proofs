module

public import Fusible.Freeze
public import Fusible.Base2

@[expose] public section

/-!
# two-coordinate drop race ("Q")

On a Freeze-shaped strict-star split (`Freeze.Input`: lowered input `P = g ~ F`, `g` and `S F`
genuine successors, the raised fusion NOT assumed to be `S P`), let `r = T P` (`Freeze.ref`).
For `x = r, F` let `d_x` be the number of canonical steps `T` until the point is first strictly
below `3`, and `z_x = T^{d_x} x` (zero steps if `x < 3` already).

`RaceBand`: unless the small-frozen record already pays (`F < 3` and `Freeze.RecordAbove r F`),
`(d_r, h z_r) ≥ (d_F, h z_F)` coordinatewise, strict in at least one coordinate.

Gate (i) is proved here: `RaceBand → StrictStarBand` (via `Freeze.normalize`), and 7.1 below
`13/4` from `RaceBand` and the current screens. No truncation-and-inversion lemma is needed: both
paths are priced by smaller Good alone.
-/

namespace FusibleNumber.TheoremC.HeightBridge.Race
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- `Drop3 x d z`: `z = T^d x`, every point before `z` is `≥ 3`, and `z < 3`. -/
inductive Drop3 : ℚ → ℕ → ℚ → Prop
  | here {t} : t < 3 → Drop3 t 0 t
  | step {t j z} : 3 ≤ t → Drop3 (T t) j z → Drop3 t (j+1) z

/-- The drop count and landing are determined by the start (the relation is a partial function),
so the existential in `DropRace` speaks about THE first drop below 3. -/
theorem drop3_unique {x d z d' z'} (h : Drop3 x d z) (h' : Drop3 x d' z') : d = d' ∧ z = z' := by
  induction h generalizing d' z' with
  | here lt =>
    cases h' with
    | here _ => exact ⟨rfl, rfl⟩
    | step ge _ => exact absurd ge (not_le.mpr lt)
  | step ge _ ih =>
    cases h' with
    | here lt => exact absurd ge (not_le.mpr lt)
    | step _ rest =>
      obtain ⟨e1, e2⟩ := ih rest
      exact ⟨by omega, e2⟩

/-- coordinate test: time to the drop and landing height, both `≥`, one strict. -/
def DropRace (r F : ℚ) : Prop := ∃ dr zr dF zF, Drop3 r dr zr ∧ Drop3 F dF zF ∧
  dF ≤ dr ∧ hmax zF ≤ hmax zr ∧ (dF < dr ∨ hmax zF < hmax zr)

/-- **The premise (Q with the small-record fallback).** -/
def RaceBand : Prop := ∀ P v F g n, Input P v F g n → IH P →
  (F < 3 ∧ RecordAbove (ref P v n) F) ∨ DropRace (ref P v n) F

/-- Smaller Good prices a drop path that stays below `P`. -/
theorem price3 {t z P : ℚ} {j : ℕ} (path : Drop3 t j z) (ih : IH P)
    (ht : IsFusible t) (lt : t < P) : IsFusible z ∧ hmax t = j + hmax z := by
  induction path with
  | here => exact ⟨ht, by simp⟩
  | @step t _ _ lo _ rec =>
    have t1 : (1:ℚ) ≤ t := by linarith
    have hh := ih _ ht lt _ _ _ (strip_spec t1)
    change IsFusible (T _) ∧ hmax _ = hmax (T _) + 1 at hh
    obtain ⟨fz, e⟩ := rec hh.1 ((T_lt t1).trans lt)
    exact ⟨fz, by omega⟩

/-- The race certificate buys `h(r) > h(F)`. -/
theorem race_pays {P v F g : ℚ} {n} (h : Input P v F g n) (ih : IH P)
    (race : DropRace (ref P v n) F) : hmax F < hmax (ref P v n) := by
  obtain ⟨dr, zr, dF, zF, pr, pF, t1, t2, t3⟩ := race
  have hr : IsFusible (ref P v n) := membership h.lim.1 h.iv ih
  have ⟨_, _, _, _, rp⟩ := descent_value h.iv
  have fP : F < P := by
    have := h.split.value; have := h.split.valid; rw [abs_lt] at *; linarith
  obtain ⟨_, er⟩ := price3 pr ih hr rp
  obtain ⟨_, eF⟩ := price3 pF ih h.split.left fP
  rcases t3 with t3 | t3 <;> omega

/-- The canonical inverse split caps the reference: `h(r) + 1 ≤ h(P)` (as in `Freeze.pays`). -/
theorem cap {P v F g : ℚ} {n} (h : Input P v F g n) (ih : IH P) :
    hmax (ref P v n) + 1 ≤ hmax P := by
  have hr : IsFusible (ref P v n) := membership h.lim.1 h.iv ih
  have ⟨leg, eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.1)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.2)
  exact (Splits.fuse_lb (Splits.sj_fus h.iv.1 (n+1)).1 hr leg eq.symm).2.2

/-- Either orientation of `RaceBand` pays `h(F) + 1 < h(P)`. -/
theorem raceBand_pays (race : RaceBand) {P v F g : ℚ} {n} (h : Input P v F g n) (ih : IH P) :
    hmax F + 1 < hmax P := by
  rcases race P v F g n h ih with ⟨_, rec⟩ | rc
  · exact pays h ih (Or.inr rec)
  · have := race_pays h ih rc; have := cap h ih; omega

/-- **Gate (i):** `RaceBand` + Freeze normalization exclude every strict-star row. -/
theorem strictStar_of_race (race : RaceBand) : Band.StrictStarBand := by
  intro P v a b n row v2 v9 v33 v17 a3 b3 ih
  obtain ⟨F, g, input, tall⟩ := normalize row ⟨v2, v9, v33, v17⟩ a3 b3
  have good : IH P := fun t ft lt => (ih t ft lt).1
  have := raceBand_pays race input good
  omega

end
end FusibleNumber.TheoremC.HeightBridge.Race

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell

/-- **7.1 below 13/4**: partner fusible and `h(q) = h(partner) + 1`, from the race premise
and the three current screens. -/
theorem conj_below_13_4_race (race : Race.RaceBand) (scr : LowT.ScreenLow) (de : B2.DigitEdit2)
    (sos : SW.ScreensOffStrip) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) : IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Band.conj_below_13_4_of_three (Race.strictStar_of_race race)
    (MD.lowRowsBand_of_residual (LowT.lowRowsResidual_of_screen scr))
    (SW.baseBand_of_screens (B2.base2OffStrip_of_digitEdit de) sos) iv hq hlt

end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.Race.drop3_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.Race.race_pays
#print axioms FusibleNumber.TheoremC.HeightBridge.Race.strictStar_of_race
#print axioms FusibleNumber.TheoremC.HeightBridge.conj_below_13_4_race
