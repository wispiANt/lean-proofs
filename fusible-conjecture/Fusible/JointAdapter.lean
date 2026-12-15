-- `JointAdapter`: Integration's joint-walk slot `LowZero`, proved.
module

public import Fusible.Integration

@[expose] public section

/-! `Integration` already composes the joint walk through the corrected
`Joint.JointWalkZ` (`Joint.joint_big` in `big_rows`). Its one open joint walk input is the slot
`Integration.LowZero`: the sum bits of F+g are
zero at columns k0+1..M, k0 = min(D,M), M = h(v)+1+n. Proved here from `align_proved`:

* carry: `LocalWidth` gives M < D, so k0 = M and the range is empty;
* edge (n ≥ 1, D+1 = M) and bottom (n = 0, D+2 = M): f′ = 0, i.e. ref − tail = v+1−d, so
  F+g = (Z v − d) + ref = y + tail with y = 2v+1+2m−2d on grid D and 0 ≤ tail < u = b_H,
  H ≥ M+4. Every digit of y + tail at a column in D+1..M is that of y, which is 0.
No axiom, no sorry. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.JointAdapter
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ)
noncomputable section

/-- A point of grid D plus a remainder in [0, b_(k+1)) has digit 0 at each column k+1 > D. -/
theorem dig_grid_small {y t : ℚ} {D k : ℕ} (gy : EnxLimit.Grid y D) (hk : D ≤ k)
    (t0 : 0 ≤ t) (t1 : t < bit (k+1)) : Joint.dig (y + t) (k+1) = 0 := by
  obtain ⟨U, rfl⟩ := gy
  set s := k + 1 - D with hs
  have hp : (2:ℚ) ^ (k+1) = 2 ^ D * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have e : ((U:ℚ) / 2 ^ D + t) * 2 ^ (k+1) = ((U * 2 ^ s : ℤ) : ℚ) + t * 2 ^ (k+1) := by
    rw [hp]; push_cast; field_simp
    try ring
  have lo : 0 ≤ t * 2 ^ (k+1) := by positivity
  have hi : t * 2 ^ (k+1) < 1 := by
    have t1' : t < 1 / 2 ^ (k+1) := t1
    rwa [lt_div_iff₀ (by positivity : (0:ℚ) < 2 ^ (k+1))] at t1'
  have fl : ⌊t * 2 ^ (k+1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨lo, hi⟩
  have h2 : (2:ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  unfold Joint.dig
  rw [e, Int.floor_intCast_add, fl, add_zero, h2,
    show U * (2 * 2 ^ (s - 1)) = 2 * (U * 2 ^ (s - 1)) by ring, Int.mul_emod_right]
  all_goals rfl

/-- **Slot Joint (`LowZero`)**, as Integration states it. -/
theorem lowZero_proved : Integration.LowZero := by
  intro C n D l P v F g X V z k lo hi
  have row := z.failed.row
  have w := Integration.align_proved z.failed z.surv z.start z.deep
  have size := Integration.wide w z.start z.deep
  have sum : F + g = (Z v - Integration.width v n) + ref P v n := by
    unfold Z Integration.width; linarith [ref_eq P v n, row.split.value]
  have tb := Integration.tail_bounds P v g n
  have wd := Integration.width_eq v n
  have z2 : Z v = v + 2 * gapOf v := rfl
  have tg := two_gapOf v
  have small : Integration.tail P v g n < bit (k+1) :=
    tb.2.trans_le (bit_le (by omega : k+1 ≤ hmax g))
  simp only [Integration.LocalWidth] at w
  obtain ⟨-, -, -, cases⟩ := w
  rcases cases with ⟨-, lt, -⟩ | ⟨f0, n1, eq⟩ | ⟨f0, n0, eq⟩
  · omega
  · -- edge: D+1 = M, y = 2v+1+2m−b_D on grid D
    have kD : D ≤ k := by omega
    have hvD : hmax v ≤ D := by omega
    have wD : Integration.width v n = bit D / 2 := by
      rw [wd, show hmax v+1+n = D+1 by omega, bit_succ]
    have e : F + g = (v + v + 1 / 2 ^ (hmax v) + 1 - bit D) + Integration.tail P v g n := by
      linarith
    have gv := Splits.gridF row.iv.1 hvD
    have gy : EnxLimit.Grid (v + v + 1 / 2 ^ (hmax v) + 1 - bit D) D :=
      gSub (gAdd (gAdd (gAdd gv gv) (gPow _ _ hvD)) (gOne D)) (Joint.grid_bit D)
    rw [e]
    exact dig_grid_small gy kD tb.1 small
  · -- bottom: n = 0, D+2 = M, y = 2v+1 on grid D = h(v)−1
    have kD : D ≤ k := by omega
    have wD : Integration.width v n = gapOf v := by
      simp only [Integration.width, n0, pow_zero, div_one]
    have e : F + g = (2 * v + 1) + Integration.tail P v g n := by linarith
    obtain ⟨U, hU⟩ := Splits.gridF row.iv.1 (by omega : hmax v ≤ D+1)
    have g2v : EnxLimit.Grid (2 * v) D := ⟨U, by rw [hU, pow_succ]; field_simp⟩
    rw [e]
    exact dig_grid_small (gAdd g2v (gOne D)) kD tb.1 small

end
end FusibleNumber.TheoremC.HeightBridge.EB.JointAdapter

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.JointAdapter.dig_grid_small
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.JointAdapter.lowZero_proved
