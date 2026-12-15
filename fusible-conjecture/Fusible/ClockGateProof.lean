module

public import Fusible.AnchorProof
public import Fusible.SE1Struct

@[expose] public section

/-!
# `ClockGate` proved (no premise)

"the same small-step bound before the dropping strip gives `d_r > 1`".
Notation: `G = C - 1`, `m(x) = gapOf x`, `r = ref P v n = T P`.
1. `P > C + 1/2` on every row: `P = (F+g+1)/2`, `F ≥ C`, `g = S L > L ≥ C` (`P_gt_half`).
2. Small step: a canonical map from a point of the strip of `v` subtracts at most `m(v)` (`step_small`).
   `v > 0` is fusible, so `h(v) ≥ 1` and `m(v) ≤ 1/4`; hence `r > C + 1/4` (see the proof of `ref_ge`).
3. `h(G) ≥ 1`, so `m(G) ≤ 1/4` and `r ≥ S(G) + 1`. The base of `r` is then at least `S(G) > G`
   (`S G` is fusible and `≤ r - 1`).
4. Stay above (`T_gt_of_base`): if the base `Z` of `x` exceeds the integer `G`, then `Z ≥ G + 2 m(Z)`
   (dyadic grid of `Z`), and the strip gives `T x ≥ Z + 1 - m(Z) ≥ C + m(Z) > C`.
5. So `r ≥ C` and `T r ≥ C`: any drop of `r` below `C` takes at least two maps (`ref_drop_two`).
Steps 1–5 hold on every GRRow, GATE or RUN; `ClockGate` is the GATE instance. This also gives the
first conjunct of `ClockRun`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Step 4: if the base of `x ≥ 1` exceeds the integer `C - 1`, then `T x > C`. -/
theorem T_gt_of_base {C : ℕ} {x : ℚ} (h1 : 1 ≤ x) (hZ : (C : ℚ) - 1 < base x) : (C : ℚ) < T x := by
  have hb := base_spec h1
  have hs := strip_spec h1
  have hT : T x = partner (base x) (base x + gapOf (base x)) x (idx x) := rfl
  generalize base x = Z at hb hs hT hZ
  generalize idx x = n at hs hT
  have hlo := hs.2.2.2.2.1
  have e0 : Z + gapOf Z - Z = gapOf Z := by ring
  rw [e0] at hlo
  have g0 := gapOf_pos Z
  have hgn : gapOf Z / 2 ^ n ≤ gapOf Z := div_le_self g0.le (one_le_pow₀ (by norm_num))
  have hTlo : Z + 1 - gapOf Z / 2 ^ n ≤ T x := by
    rw [hT]; unfold partner
    rw [e0]
    have : (2 - 1 / 2 ^ n) * gapOf Z = 2 * gapOf Z - gapOf Z / 2 ^ n := by ring
    rw [this]; linarith
  obtain ⟨p, hp⟩ := (fusH_hmax hb.1).dyadic_self
  have ga := grid_above ((C : ℤ) - 1) hp (by push_cast; exact hZ)
  push_cast at ga
  have eg : gapOf Z = 1 / 2 ^ hmax Z / 2 := by unfold gapOf; rw [pow_succ]; ring
  have : (0 : ℚ) < 1 / 2 ^ hmax Z := by positivity
  linarith

/-- Step 2 (small step at the strip of `v`): `T P ≥ P - m(v)`. -/
theorem step_small {v P : ℚ} {n : ℕ} (iv : InIv v (S v) P n) : P - gapOf v ≤ ref P v n := by
  have hlo := iv.2.2.2.2.1
  have e0 : S v - v = gapOf v := by simp only [S]; ring
  rw [e0] at hlo
  have g0 := gapOf_pos v
  show P - gapOf v ≤ partner v (S v) P n
  unfold partner
  rw [e0]
  simp only [S] at hlo ⊢
  have : (2 - 1 / 2 ^ n) * gapOf v = 2 * gapOf v - gapOf v / 2 ^ n := by ring
  rw [this]; linarith

/-- A fusible `y > 0` has `m(y) ≤ 1/4`. -/
theorem gap_le_quarter {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) : gapOf y ≤ 1 / 4 := by
  have h1 := SE1.hmax_pos hy hpos
  have p1 : (2 : ℚ) ^ (1 + 1) ≤ 2 ^ (hmax y + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have p2 := one_div_le_one_div_of_le (by positivity) p1
  unfold gapOf
  norm_num at p2 ⊢
  linarith

/-- Step 1: `P > C + 1/2` on every row. -/
theorem P_gt_half {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : (C : ℚ) + 1 / 2 < P := by
  have hv := row.input.split.value
  have gl : L < g := by rw [row.gL]; show L < L + gapOf L; linarith [gapOf_pos L]
  have := row.FC
  have := row.CL
  linarith

/-- Steps 1–3: the reference is at least `S(C-1) + 1`. -/
theorem ref_ge {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : S ((C : ℚ) - 1) + 1 ≤ ref P v n := by
  have hC3 := row.C3
  have hP := P_gt_half row
  have hs := step_small row.input.iv
  have hv0 : 0 < v := by linarith [row.input.band]
  have gv := gap_le_quarter row.input.iv.1 hv0
  have hG := predC_fusible (C := C) (by omega)
  have hG0 : (0 : ℚ) < (C : ℚ) - 1 := by
    have : (3 : ℚ) ≤ C := by exact_mod_cast hC3
    linarith
  have gG := gap_le_quarter hG hG0
  simp only [S]
  linarith

/-- Step 5: on every row, a drop of the reference below `C` takes at least two maps. -/
theorem ref_drop_two {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) {d : ℕ} {z : ℚ} (hd : DropC C (ref P v n) d z) : 2 ≤ d := by
  have hC3 := row.C3
  have hr := ref_ge row
  have hG := predC_fusible (C := C) (by omega)
  have gG := gapOf_pos ((C : ℚ) - 1)
  have hrC : (C : ℚ) ≤ ref P v n := by simp only [S] at hr; linarith
  have hr1 : (1 : ℚ) ≤ ref P v n := by
    have : (3 : ℚ) ≤ C := by exact_mod_cast hC3
    linarith
  have hb := base_spec hr1
  have hSG : IsFusible (S ((C : ℚ) - 1)) := (succ_eq hG).1
  have hbase : S ((C : ℚ) - 1) ≤ base (ref P v n) := hb.2.2 _ hSG (by linarith)
  have hZ : (C : ℚ) - 1 < base (ref P v n) := by simp only [S] at hbase; linarith
  have hT := T_gt_of_base hr1 hZ
  obtain ⟨d', rfl, h'⟩ := dropC_step_inv hd hrC
  obtain ⟨d'', rfl, -⟩ := dropC_step_inv h' hT.le
  omega

/-- **`ClockGate` holds** (exact type of `Item3Steps.lean:111`). -/
theorem clockGate_holds : ClockGate := by
  intro C P v F g n L K row d z hd
  exact ref_drop_two row hd

/-- `Item3` from the 6 remaining step premises (`ClockGate` discharged). -/
theorem item3_of_steps_clock (cr : ClockRun) (r1 : GradeRun1) (mg : GradeMidGrid)
    (md : GradeMidDirect) (mc : GradeMidCross) (tl : GradeTail) : Item3 :=
  item3_of_steps_anchor clockGate_holds cr r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.T_gt_of_base
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ref_drop_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.clockGate_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_clock
