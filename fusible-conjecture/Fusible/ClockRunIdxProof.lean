module

public import Fusible.ClockRunReduce
public import Fusible.MD

@[expose] public section

/-!
# `ClockRunIdx` from the run-entry premise `RunCellEntry`

(3). Notation: `G = C - 1`, `B = h(G)`, `m = m(G) = 2^-(B+1)`, `Z G = G + 2m = G + 2^-B`,
run `S^k(G) = runPt G k = Z G - 2^-(B+k)`, `r = ref P v n = T P`.

Proved here (no premise):
1. `B ≥ 4` for every integer `G ≥ 2` (`nat_hmax_ge`: `h(2) ≥ 4`, `M + 1 = (M + 1/2) ~ (M + 1/2)`).
2. `r > C + 1/4 ≥ Z G + 1`, and the base of `r` is not `Z G` (its strip ends at `Z G + 1 + 2^-(B+2) < C + 1/4`).
3. Grid barrier at `Z G` (`T_ge_ZG`): from `x ≥ Z G + 1` with base `≠ Z G`, `T x ≥ Z G + 1`.
   The base `Z' > Z G` is a fusible; if `h(Z') ≥ B` then `Z G` lies on the grid of `Z'`, so `Z' ≥ Z G + 2 m(Z')`;
   if `h(Z') < B` then `Z' ≥ G + 2 m(Z') ≥ Z G` from the integer `G`. Either way `T x ≥ Z' + 1 - m(Z') ≥ Z G + 1`.
   Hence the first two states `r`, `T r` are `≥ Z G + 1 >` every run cell `S^k(G) + 1`.
4. From a run cell `[S^k G, 1] = S^k(G) + 1` the drop is the explicit run (`run_drop`):
   `k + 1` maps, landing `D_{B+1+k}`.
So a visit to a run cell at step `a` gives `a ≥ 2`, `d = a + k + 1`, `j = B + 1 + k`, i.e. `j + 2 ≤ d + B`.

The one premise `RunCellEntry` is the itinerary fact ("for RUN the subsequent cell path visits
`Z(G)`... from `[Z(G), I]` the next base is `S^{I+1}(G)` at index 1"): the reference's drop path enters the
successor run of `G` at a run cell (strip index 0 of some `S^k G`). Position alone allows any strip there
(every fusible of `[S^2 G + 1, Z G + 1)` is the image of a fusible in strip 0 of `Z G`); the premise is the
first-base barrier / cell-path content of 
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- **Named premise** (RUN itinerary): on a RUN row the reference's drop path visits a run cell
`S^k(C-1) + 1` (left end of strip 0 of `S^k(C-1)`), at some step `a`, and drops from there. -/
def RunCellEntry : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K true →
  ∀ d z, DropC C (ref P v n) d z →
  ∃ a e k, d = a + e ∧ T^[a] (ref P v n) = runPt ((C : ℚ) - 1) k + 1 ∧
    DropC C (runPt ((C : ℚ) - 1) k + 1) e z

/-- Two points of the same grid `2^-h`: `x < y` gives `x + 2^-h ≤ y`. -/
theorem grid_step {x y : ℚ} {h : ℕ} {p q : ℤ} (hx : x = q / 2 ^ h) (hy : y = p / 2 ^ h) (lt : x < y) :
    x + 1 / 2 ^ h ≤ y := by
  have h2 : (0 : ℚ) < 2 ^ h := by positivity
  subst hx; subst hy
  have hqp : (q : ℚ) < p := by
    have := mul_lt_mul_of_pos_right lt h2
    rwa [div_mul_cancel₀ _ h2.ne', div_mul_cancel₀ _ h2.ne'] at this
  have hqp' : q + 1 ≤ p := Int.lt_iff_add_one_le.mp (by exact_mod_cast hqp)
  have h3 : ((q : ℚ) + 1) ≤ p := by exact_mod_cast hqp'
  have e : (q : ℚ) / 2 ^ h + 1 / 2 ^ h = (q + 1) / 2 ^ h := by ring
  rw [e]
  exact div_le_div_of_nonneg_right h3 h2.le

/-- The pure landing determines its index. -/
theorem Dp_inj {C i j : ℕ} (h : Dp C i = Dp C j) : i = j := by
  unfold Dp at h
  have h1 : (1 : ℚ) / 2 ^ i = 1 / 2 ^ j := by linarith
  have h2 : (2 : ℚ) ^ i = 2 ^ j := by
    have := congrArg (fun x : ℚ => 1 / x) h1
    simpa only [one_div_one_div] using this
  rcases lt_trichotomy i j with c | c | c
  · have := pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) c; linarith
  · exact c
  · have := pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) c; linarith

/-- Step 1: every integer `M ≥ 2` has `h(M) ≥ 4`. -/
theorem nat_hmax_ge : ∀ M : ℕ, 2 ≤ M → 4 ≤ hmax (M : ℚ) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simpa using MD.hmax_two_ge
  | succ M hM ih =>
    have fM : IsFusible (M : ℚ) := natCast_fusible M
    have f1 := Splits.fuse_lb fM fM (by simp) (show (M : ℚ) + 1 / 2 = (M + M + 1) / 2 by ring)
    have f2 := Splits.fuse_lb f1.1 f1.1 (by simp)
      (show ((M + 1 : ℕ) : ℚ) = ((M : ℚ) + 1 / 2 + ((M : ℚ) + 1 / 2) + 1) / 2 by push_cast; ring)
    omega

/-- Step 3 (grid barrier at `Z G`): from `x ≥ Z G + 1` whose base is not `Z G`, one map stays `≥ Z G + 1`. -/
theorem T_ge_ZG {G : ℚ} {N : ℤ} (hGN : G = N) (hGf : IsFusible G) (hG0 : 0 ≤ G)
    {x : ℚ} (hx : G + 2 * gapOf G + 1 ≤ x) (hne : base x ≠ G + 2 * gapOf G) :
    G + 2 * gapOf G + 1 ≤ T x := by
  obtain ⟨B, hB⟩ : ∃ B, B = hmax G := ⟨_, rfl⟩
  have m2 : 2 * gapOf G = 1 / 2 ^ B := by
    show 2 * ((1 : ℚ) / 2 ^ (hmax G + 1)) = _
    rw [← hB]; ring
  rw [m2] at hx hne ⊢
  have hZf : IsFusible (G + 1 / 2 ^ B) := by rw [hB]; exact runlim hGf
  have hpos : (0 : ℚ) < 1 / 2 ^ B := by positivity
  have h1 : 1 ≤ x := by linarith
  have hb := base_spec h1
  have hs := strip_spec h1
  have hT : T x = partner (base x) (base x + gapOf (base x)) x (idx x) := rfl
  have hge : G + 1 / 2 ^ B ≤ base x := hb.2.2 _ hZf (by linarith)
  have hlt : G + 1 / 2 ^ B < base x := lt_of_le_of_ne hge (Ne.symm hne)
  generalize base x = Z at hb hs hT hge hlt hne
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
  have eg : gapOf Z = 1 / 2 ^ hmax Z / 2 := by unfold gapOf; rw [pow_succ]; ring
  have hq : (0 : ℚ) < 1 / 2 ^ hmax Z := by positivity
  by_cases hH : B ≤ hmax Z
  · obtain ⟨t, ht⟩ : ∃ t, hmax Z = B + t := ⟨hmax Z - B, by omega⟩
    have hgrid : G + 1 / 2 ^ B = ((N * 2 ^ (B + t) + 2 ^ t : ℤ) : ℚ) / 2 ^ hmax Z := by
      rw [ht, hGN]; push_cast; field_simp; ring
    have := grid_step hgrid hp hlt
    linarith
  · push Not at hH
    have ga := grid_above N hp (by rw [← hGN]; linarith)
    have p1 : (2 : ℚ) ^ (hmax Z + 1) ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
    have p2 := one_div_le_one_div_of_le (by positivity) p1
    have e3 : (1 : ℚ) / 2 ^ (hmax Z + 1) = 1 / 2 ^ hmax Z / 2 := by rw [pow_succ]; ring
    rw [← hGN] at ga
    linarith

/-- **`ClockRunIdx` from `RunCellEntry`** ((3); exact type of `ClockRunReduce.lean:22`). -/
theorem clockRunIdx_of_entry (ce : RunCellEntry) : ClockRunIdx := by
  intro C P v F g n L K row d j hd
  obtain ⟨a, e, k, hde, ha, he⟩ := ce C P v F g n L K row d _ hd
  have hC3 := row.C3
  show j + 2 ≤ d + hmax ((C : ℚ) - 1)
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = (C : ℚ) - 1 := ⟨_, rfl⟩
  rw [← hG] at ha he ⊢
  have hGf : IsFusible G := by rw [hG]; exact predC_fusible (by omega)
  have hG2 : (2 : ℚ) ≤ G := by
    have : (3 : ℚ) ≤ C := by exact_mod_cast hC3
    rw [hG]; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = hmax G := ⟨_, rfl⟩
  rw [← hB]
  have hB4 : 4 ≤ B := by
    have := nat_hmax_ge (C - 1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ C)] at this
    push_cast at this
    rw [hB, hG]; exact this
  -- Step 4: the explicit run from the visited run cell.
  have hrd := run_drop hG hGf k 0
  have ecell : cellR (runPt G k) 0 = runPt G k + 1 := by unfold cellR; ring
  rw [ecell, ← hB] at hrd
  obtain ⟨e1, e2⟩ := dropC_unique he hrd
  have hj := Dp_inj e2
  -- Sizes.
  have m2 : 2 * gapOf G = 1 / 2 ^ B := by
    show 2 * ((1 : ℚ) / 2 ^ (hmax G + 1)) = _
    rw [← hB]; ring
  have p16 : (1 : ℚ) / 2 ^ B ≤ 1 / 16 := by
    have p1 : (2 : ℚ) ^ 4 ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB4
    have p2 := one_div_le_one_div_of_le (by positivity) p1
    have e16 : (1 : ℚ) / 2 ^ 4 = 1 / 16 := by norm_num
    linarith
  have hpos : (0 : ℚ) < 1 / 2 ^ B := by positivity
  have hZh : hmax (G + 2 * gapOf G) = B + 1 := by rw [hB]; exact hZ_run hC3 hG
  have gZ : gapOf (G + 2 * gapOf G) = 1 / 2 ^ B / 4 := by
    show (1 : ℚ) / 2 ^ (hmax (G + 2 * gapOf G) + 1) = _
    rw [hZh]; ring
  -- Step 2: `r > C + 1/4 ≥ Z G + 1`.
  have hP := P_gt_half row
  have hs := step_small row.input.iv
  have hv0 : 0 < v := by linarith [row.input.band]
  have gv := gap_le_quarter row.input.iv.1 hv0
  have hCG : (C : ℚ) = G + 1 := by rw [hG]; ring
  have hr : G + 5 / 4 < ref P v n := by linarith
  have hrZ : G + 2 * gapOf G + 1 ≤ ref P v n := by rw [m2]; linarith
  have r1 : (1 : ℚ) ≤ ref P v n := by linarith
  have hbne : base (ref P v n) ≠ G + 2 * gapOf G := by
    intro hbe
    have hsr := strip_spec r1
    have hup := hsr.2.2.2.2.2
    have e0 : base (ref P v n) + gapOf (base (ref P v n)) - base (ref P v n) =
        gapOf (base (ref P v n)) := by ring
    rw [e0] at hup
    have pz : 0 < gapOf (base (ref P v n)) / 2 ^ (idx (ref P v n) + 1) := by
      have := gapOf_pos (base (ref P v n)); positivity
    rw [hbe, gZ] at hup pz
    rw [m2] at hup
    linarith
  -- Step 3: `T r ≥ Z G + 1`.
  have hTr : G + 2 * gapOf G + 1 ≤ T (ref P v n) :=
    T_ge_ZG (N := (C : ℤ) - 1) (by rw [hG]; push_cast; ring) hGf (by linarith) hrZ hbne
  -- Every run cell is below `Z G + 1`.
  obtain ⟨-, -, er⟩ := runPt_facts hGf k
  have hrun : runPt G k + 1 < G + 2 * gapOf G + 1 := by
    have : 0 < 2 * gapOf G / 2 ^ k := by have := gapOf_pos G; positivity
    rw [er]; linarith
  have ha2 : 2 ≤ a := by
    rcases a with _ | _ | a
    · change ref P v n = _ at ha; linarith
    · change T (ref P v n) = _ at ha; linarith
    · omega
  omega

/-- `Item3` from `RunCellEntry` and the five grade premises. -/
theorem item3_of_steps_entry (ce : RunCellEntry) (r1 : GradeRun1) (mg : GradeMidGrid)
    (md : GradeMidDirect) (mc : GradeMidCross) (tl : GradeTail) : Item3 :=
  item3_of_steps_clockidx (clockRunIdx_of_entry ce) r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.nat_hmax_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.T_ge_ZG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.clockRunIdx_of_entry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_entry
