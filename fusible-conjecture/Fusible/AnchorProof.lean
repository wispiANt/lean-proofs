module

public import Fusible.OperandRunProof

@[expose] public section

/-!
# `RunAnchorHeight` proved (no premise), hence `OperandTableRun`

Route (landing window), with `G = C-1`, `B = h(G)`,
`m = m(G) = 2^-(B+1)`:
1. `L < P` on every row: `P = (F+g+1)/2`, `|F-g| < 1`, `g = S L > L` (`runAnchorHeight_holds`).
2. Under `IH P` each canonical map from a fusible `x < P`, `x ≥ 1`, is fusible and lowers `h` by one
   (`Good x` at the strip of `x`).
3. Landing window (`land_ge`): if `x ≥ C` and `T x < C`, then `T x ≥ C - m`. The base `Z` of `x` is `≥ G`
   (`G` is fusible and `≤ x-1`); the strip gives `T x ≥ Z + 1 - m(Z)`; if `Z = G` this is `C - m`; if
   `Z > G` then `Z ≥ G + 2^-h(Z) = G + 2 m(Z)` (dyadic grid of `Z`, `G` an integer), so `T x > C`.
4. Height of the landing (`land_height`): `T x` is fusible on the grid `2^-h(T x)`; a point of that grid
   in `[C - m, C)` has `h(T x) ≥ B + 1` (else `T x ≤ C - 2^-B = C - 2m`).
5. Induction on fusibles (`anchor_height`): every fusible `x` with `C ≤ x < P` has `h(x) ≥ B + 2`
   (one map: either `T x ≥ C`, induction, or `T x < C`, step 4).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- A point of the grid `2^-h` strictly below an integer `N` is at most `N - 2^-h`. -/
theorem grid_below {y : ℚ} {h : ℕ} {p : ℤ} (N : ℤ) (hy : y = p / 2 ^ h) (hlt : y < N) :
    y ≤ N - 1 / 2 ^ h := by
  have h2 : (0 : ℚ) < 2 ^ h := by positivity
  rw [hy, div_lt_iff₀ h2] at hlt
  have hp' : p < N * 2 ^ h := by exact_mod_cast hlt
  have hp'' : p + 1 ≤ N * 2 ^ h := Int.lt_iff_add_one_le.mp hp'
  have hq : (p : ℚ) ≤ N * 2 ^ h - 1 := by
    have : ((p + 1 : ℤ) : ℚ) ≤ ((N * 2 ^ h : ℤ) : ℚ) := by exact_mod_cast hp''
    push_cast at this
    linarith
  have hd : (p : ℚ) / 2 ^ h ≤ (N * 2 ^ h - 1) / 2 ^ h := div_le_div_of_nonneg_right hq h2.le
  have e : ((N : ℚ) * 2 ^ h - 1) / 2 ^ h = N - 1 / 2 ^ h := by
    rw [sub_div, mul_div_assoc, div_self h2.ne', mul_one]
  rw [hy]; linarith

/-- A point of the grid `2^-h` strictly above an integer `N` is at least `N + 2^-h`. -/
theorem grid_above {y : ℚ} {h : ℕ} {p : ℤ} (N : ℤ) (hy : y = p / 2 ^ h) (hlt : (N : ℚ) < y) :
    (N : ℚ) + 1 / 2 ^ h ≤ y := by
  have h2 : (0 : ℚ) < 2 ^ h := by positivity
  rw [hy, lt_div_iff₀ h2] at hlt
  have hp' : N * 2 ^ h < p := by exact_mod_cast hlt
  have hp'' : N * 2 ^ h + 1 ≤ p := Int.lt_iff_add_one_le.mp hp'
  have hq : (N : ℚ) * 2 ^ h + 1 ≤ p := by
    have : ((N * 2 ^ h + 1 : ℤ) : ℚ) ≤ ((p : ℤ) : ℚ) := by exact_mod_cast hp''
    push_cast at this
    linarith
  have hd : ((N : ℚ) * 2 ^ h + 1) / 2 ^ h ≤ (p : ℚ) / 2 ^ h := div_le_div_of_nonneg_right hq h2.le
  have e : ((N : ℚ) * 2 ^ h + 1) / 2 ^ h = N + 1 / 2 ^ h := by
    rw [add_div, mul_div_assoc, div_self h2.ne', mul_one]
  rw [hy]; linarith

/-- `C - 1` is fusible. -/
theorem predC_fusible {C : ℕ} (hC : 1 ≤ C) : IsFusible ((C : ℚ) - 1) := by
  have := natCast_fusible (C - 1)
  rw [Nat.cast_sub hC] at this
  push_cast at this
  exact this

/-- Step 3 (landing window): a first drop below `C` from `x ≥ C` lands in `[C - m(C-1), C)`. -/
theorem land_ge {C : ℕ} (hC : 1 ≤ C) {x : ℚ} (hxC : (C : ℚ) ≤ x) (hTC : T x < C) :
    (C : ℚ) - gapOf ((C : ℚ) - 1) ≤ T x := by
  have hGf := predC_fusible hC
  have hC1 : (1 : ℚ) ≤ C := by exact_mod_cast hC
  have h1 : 1 ≤ x := by linarith
  have hb := base_spec h1
  have hs := strip_spec h1
  have hT : T x = partner (base x) (base x + gapOf (base x)) x (idx x) := rfl
  generalize base x = Z at hb hs hT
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
  have hZG : (C : ℚ) - 1 ≤ Z := hb.2.2 _ hGf (by linarith)
  rcases eq_or_lt_of_le hZG with e | lt
  · rw [e]; linarith
  · exfalso
    obtain ⟨p, hp⟩ := (fusH_hmax hb.1).dyadic_self
    have ga := grid_above ((C : ℤ) - 1) hp (by push_cast; exact lt)
    push_cast at ga
    have eg : gapOf Z = 1 / 2 ^ hmax Z / 2 := by unfold gapOf; rw [pow_succ]; ring
    have : (0 : ℚ) < 1 / 2 ^ hmax Z := by positivity
    linarith

/-- Step 4: the landing has height at least `h(C-1) + 1`. -/
theorem land_height {C : ℕ} (hC : 1 ≤ C) {x : ℚ} (hxC : (C : ℚ) ≤ x)
    (hTf : IsFusible (T x)) (hTC : T x < C) : hmax ((C : ℚ) - 1) + 1 ≤ hmax (T x) := by
  have lo := land_ge hC hxC hTC
  by_contra hc
  push Not at hc
  have hle : hmax (T x) ≤ hmax ((C : ℚ) - 1) := by omega
  obtain ⟨q, hq⟩ := (fusH_hmax hTf).dyadic_self
  have gb := grid_below (C : ℤ) hq (by push_cast; exact hTC)
  push_cast at gb
  have p1 : (2 : ℚ) ^ hmax (T x) ≤ 2 ^ hmax ((C : ℚ) - 1) := pow_le_pow_right₀ (by norm_num) hle
  have p2 := one_div_le_one_div_of_le (by positivity) p1
  have eg : gapOf ((C : ℚ) - 1) = 1 / 2 ^ hmax ((C : ℚ) - 1) / 2 := by
    unfold gapOf; rw [pow_succ]; ring
  have gp := gapOf_pos ((C : ℚ) - 1)
  linarith

/-- Step 5: under `IH P`, every fusible `x` with `C ≤ x < P` has `h(x) ≥ h(C-1) + 2`. -/
theorem anchor_height {C : ℕ} (hC : 1 ≤ C) {P : ℚ} (ih : IH P) (x : ℚ) (hx : IsFusible x)
    (hxC : (C : ℚ) ≤ x) (hxP : x < P) : hmax ((C : ℚ) - 1) + 2 ≤ hmax x := by
  suffices key : ∀ s : {z : ℚ // IsFusible z}, (C : ℚ) ≤ s.val → s.val < P →
      hmax ((C : ℚ) - 1) + 2 ≤ hmax s.val from key ⟨x, hx⟩ hxC hxP
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro hsC hsP
    have hC1 : (1 : ℚ) ≤ C := by exact_mod_cast hC
    have h1 : 1 ≤ s.val := by linarith
    obtain ⟨hm, hh⟩ := ih _ s.property hsP _ _ _ (strip_spec h1)
    change IsFusible (T s.val) at hm
    change hmax s.val = hmax (T s.val) + 1 at hh
    have lt := T_lt h1
    by_cases hTC : (C : ℚ) ≤ T s.val
    · have r := rec ⟨T s.val, hm⟩ lt hTC (lt.trans hsP)
      change hmax ((C : ℚ) - 1) + 2 ≤ hmax (T s.val) at r
      omega
    · push Not at hTC
      have := land_height hC hsC hm hTC
      omega

/-- **`RunAnchorHeight` holds** (exact type of `OperandRunProof.lean:30`). -/
theorem runAnchorHeight_holds : RunAnchorHeight := by
  intro C P v F g n L K row _
  have hC3 := row.C3
  have hLP : L < P := by
    have hv := row.input.split.value
    have hval := (abs_lt.mp row.input.split.valid).1
    have gl : L < g := by rw [row.gL]; show L < L + gapOf L; linarith [gapOf_pos L]
    linarith
  exact anchor_height (by omega) row.ih L row.fusL row.CL hLP

/-- `OperandTableRun` with no premise. -/
theorem operandTableRun_holds : OperandTableRun := operandTableRun_of_anchor runAnchorHeight_holds

/-- `Item3` from the 7 remaining step premises (`RunAnchorHeight` discharged). -/
theorem item3_of_steps_anchor (cg : ClockGate) (cr : ClockRun) (r1 : GradeRun1) (mg : GradeMidGrid)
    (md : GradeMidDirect) (mc : GradeMidCross) (tl : GradeTail) : Item3 :=
  item3_of_steps_run runAnchorHeight_holds cg cr r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.anchor_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.runAnchorHeight_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.operandTableRun_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_anchor
