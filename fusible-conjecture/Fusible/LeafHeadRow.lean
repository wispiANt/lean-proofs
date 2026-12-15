-- `LeafHeadRow`: the leaf `Leaf_headwalk.HeadRow` (head row).
-- and its source.
module

public import Fusible.LeafHeadWalk
public import Fusible.S3Link
public import Fusible.MD

@[expose] public section

/-! **The head row.** When the frame at `k₀` projects to `Y = v`, the head visit has
`K = M`, time 0 and `τ_v = M − k − j_A − j_B` (`Leaf_headwalk.head_tau`). The time rows of the
table are statements about the run counts alone:

* carry one, and edge (`e = 1` off the bottom): `j_A = j_B = 0` ("both runs are empty");
* bottom, and carry zero: `j_A + j_B ≤ 1` ("Y = v rules out two nonempty runs").

Both are **proved** here, by one structural argument. Each nonempty run step gives a projection
strictly above `Y = v` (`midpoint_strict_left` for the larger run, `midpoint_strict_stage` for
the smaller), and every such projection `(a' + N')/2` has `N' ≤ B` and `a' ≤ α`, so it is at most
`Y_*`'s bound: `Sv` at carry one, `Z_run v` otherwise (`Leaf_headwalk.star_le_*`). The first step
lands on a **limit** (`S3Link.limit_midpoint`: limit mate b; `S3Link.limit_descent` with
`midpoint_rank`: limit argument a). A limit above v is at least `Z_run v` (`MD.run_end_le`).
With one step at carry one that limit would be `≤ Sv < Z_run v`; with two steps elsewhere it
would be strictly below a second projection `≤ Z_run v`. No walk, no entry-lemma witness and no
successor-parity argument is needed.

The level part (margins at `K = M`, restricted to Y = v) is the one
named input, `HeadLevel`, and it receives the two run facts as premises.

Nothing of ColumnWalkCore, CWStart, Leaf_initialwalk or Leaf_headwalk is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk
noncomputable section

/-! ## Runs and bases -/

theorem sj_le {x : ℚ} {i j : ℕ} (h : i ≤ j) : Splits.sj x i ≤ Splits.sj x j := by
  rw [Splits.sj_c, Splits.sj_c]
  have : (1:ℚ) / 2 ^ (hmax x + j) ≤ 1 / 2 ^ (hmax x + i) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

theorem sj_lt {x : ℚ} {i j : ℕ} (h : i < j) : Splits.sj x i < Splits.sj x j := by
  rw [Splits.sj_c, Splits.sj_c]
  have : (1:ℚ) / 2 ^ (hmax x + j) < 1 / 2 ^ (hmax x + i) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  linarith

theorem lt_sj_one (x : ℚ) : x < Splits.sj x 1 := by
  have h := sj_lt (x := x) (show 0 < 1 by omega)
  rwa [RunWords.sj_zero] at h

section Core
variable {P v A : ℚ} {k : ℕ}

/-- The i-th successor of a ceiling core, as an omega base. -/
def sbase (c : S3Core.CeilingCore P v A k) (i : ℕ) : OmegaBase :=
  ⟨Splits.sj c.core i, (Splits.sj_fus c.limit.1 i).1,
    (WalkAdapter.core_one c).trans (S3Core.sj_ge c.core i)⟩

theorem stage_fus (c : S3Core.CeilingCore P v A k) : IsFusible c.stage := by
  have h := WalkAdapter.iter_S c.limit.1 c.j
  have h2 := h.2.1
  rw [h.1, c.run] at h2
  exact h2

theorem sj_le_stage (c : S3Core.CeilingCore P v A k) {i : ℕ} (hi : i ≤ c.j) :
    Splits.sj c.core i ≤ c.stage := by
  rw [← c.run]; exact sj_le hi

theorem core_le_stage (c : S3Core.CeilingCore P v A k) : c.core ≤ c.stage := by
  have h := S3Core.sj_ge c.core c.j; rwa [c.run] at h

/-- A ceiling is an ordered omega derivative of every base up to its stage. -/
theorem witness (c : S3Core.CeilingCore P v A k) (b : OmegaBase) (hb : b.val ≤ c.stage) :
    OrderedOmegaDerivative b A := by
  have β1 : 1 ≤ c.stage := (WalkAdapter.core_one c).trans (core_le_stage c)
  let β : OmegaBase := ⟨c.stage, stage_fus c, β1⟩
  have wβ : OrderedOmegaDerivative β A := ((c.exact_stage β).mpr rfl).1
  exact OrderedOmegaDerivative.mono wβ hb

end Core

/-! ## The frame at `k₀` -/

section Frame
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- Both roofs lie in `[Z_run v, v+1]` (`cap`, `roof_spec`, `highX`, `highF`). -/
theorem frame_le (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) : Z v ≤ fr.A ∧ Z v ≤ fr.B ∧ fr.A ≤ v + 1 ∧ fr.B ≤ v + 1 := by
  obtain ⟨t, gt, Ft, gt', tv⟩ := cap data hk.ge
  have hV : Z v ≤ V - bit H := data.highF
  have hX : Z v ≤ X + bit H := by linarith [data.highX, bit_pos H]
  have lo1 := (roof_spec (V - bit H) k).2.1
  have lo2 := (roof_spec (X + bit H) k).2.1
  have hi1 : roof (V - bit H) k ≤ t := roof_le gt Ft
  have hi2 : roof (X + bit H) k ≤ t := roof_le gt gt'
  rcases fr.sides with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hA, hB] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem core_order (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) : fr.cB.core ≤ fr.cA.core ∧ fr.cA.stage < fr.B := by
  obtain ⟨ZA, ZB, -, -⟩ := frame_le data hk fr
  have vL : v < Z v := by rw [Z_eq]; linarith [bit_pos (hmax v)]
  obtain ⟨h1, -, h2, -, -⟩ := S3Core.ordered fr.cA fr.cB fr.order vL ZA ZB
  exact ⟨h1, h2⟩

/-- **A projection along the run removal**. For a base c up to the
smaller stage β and a fusible a' between c and the larger stage α, the projection (10) of
`(c, a')` exists with first witness `N' ≤ B`. -/
theorem chain_proj (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (c : OmegaBase) (hc : c.val ≤ fr.cB.stage) {a' : ℚ}
    (fa : IsFusible a') (ca : c.val ≤ a') (aα : a' ≤ fr.cA.stage) :
    ∃ s N, S3Project.Projection c a' s N ∧ N ≤ fr.B ∧ N ≤ P := by
  obtain ⟨-, -, -, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  obtain ⟨s, N, pr, NB⟩ := S3Project.projection data.ih c fa ca
    (aα.trans_lt (core_order data hk fr).2) BP (witness fr.cB c hc)
  exact ⟨s, N, pr, NB, NB.trans BP⟩

/-- **Every run-removal projection is at most `Z_run v`**: `Y_* ≤ Sv` at carry one,
`≤ S²v` at carry zero with n ≥ 1, `≤ Z_run v` at carry zero with n = 0 and in bottom. -/
theorem star_le_Zv (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e01 : e = 0 ∨ e = 1)
    {Zw : ℚ} (ZB : Zw ≤ fr.B) : (fr.cA.stage + Zw) / 2 ≤ Z v := by
  have g := gapOf_pos v
  by_cases bt : D + 2 = M v n
  · exact star_le_Z_bottom data hk fr he bt ZB
  · rcases e01 with rfl | rfl
    · rcases Nat.eq_zero_or_pos n with n0 | n1
      · exact star_le_Z_carry data hk fr he (by simp) bt n0 ZB
      · have h := (star_le_SS data hk fr he (by simp) bt n1 ZB).1
        have gs := gap_succ data.fv
        have e2 : S (S v) = v + gapOf v + gapOf v / 2 := by
          show S v + gapOf (S v) = _; rw [gs]
        show _ ≤ v + 2 * gapOf v
        linarith
    · have h := star_le_S data hk fr he (by simp) bt ZB
      have e1 : S v = v + gapOf v := rfl
      show _ ≤ v + 2 * gapOf v
      linarith

/-- At carry one off the bottom, every run-removal projection is strictly below `Z_run v`. -/
theorem star_lt_Zv (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (nb : D + 2 ≠ M v n) {Zw : ℚ} (ZB : Zw ≤ fr.B) : (fr.cA.stage + Zw) / 2 < Z v := by
  have h := star_le_S data hk fr he (by rw [e1]; norm_num) nb ZB
  have g := gapOf_pos v
  have e2 : S v = v + gapOf v := rfl
  show _ < v + 2 * gapOf v
  linarith

/-- The first step of the larger run lands on a limit strictly above Y (limit mate b). -/
theorem step_A (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (jA : 1 ≤ fr.cA.j) :
    ∃ s N, S3Project.Projection (baseOf fr.cB) (Splits.sj fr.cA.core 1) s N ∧ N ≤ fr.B ∧
      N ≤ P ∧ fr.Y < (Splits.sj fr.cA.core 1 + N) / 2 ∧
      Limit ((Splits.sj fr.cA.core 1 + N) / 2) := by
  have fa1 := (Splits.sj_fus fr.cA.limit.1 1).1
  have aa1 := lt_sj_one fr.cA.core
  obtain ⟨s, N, pr, NB, NP⟩ := chain_proj data hk fr (baseOf fr.cB) (core_le_stage fr.cB) fa1
    ((core_order data hk fr).1.trans aa1.le) (sj_le_stage fr.cA jA)
  exact ⟨s, N, pr, NB, NP, S3Project.midpoint_strict_left fr.proj.2.1 pr.2.1 aa1,
    S3Link.limit_midpoint data.ih fa1 pr NP fr.cB.limit⟩

/-- With the larger run empty, the first step of the smaller run lands on a limit strictly
above Y (limit argument a, `limit_descent`). -/
theorem step_B (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (jA : fr.cA.j = 0) (jB : 1 ≤ fr.cB.j) :
    ∃ s N, S3Project.Projection (sbase fr.cB 1) fr.cA.core s N ∧ N ≤ fr.B ∧
      N ≤ P ∧ fr.Y < (fr.cA.core + N) / 2 ∧ Limit ((fr.cA.core + N) / 2) := by
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have c1β : (sbase fr.cB 1).val ≤ fr.cB.stage := sj_le_stage fr.cB jB
  have la := fr.cA.limit
  obtain ⟨s, N, pr, NB, NP⟩ := chain_proj data hk fr (sbase fr.cB 1) c1β la.1
    (by rw [← αa]; exact c1β.trans fr.order) (by rw [αa])
  have bc : (baseOf fr.cB).val < (sbase fr.cB 1).val := lt_sj_one fr.cB.core
  have r := S3Link.midpoint_rank (m := 1) (k := 0) data.ih la.1 pr NP
    (Limit.hasLeftRank (S3Link.limit_descent data.ih la.1 pr NP la)) (sbase fr.cB 1).2.1
  exact ⟨s, N, pr, NB, NP, S3Project.midpoint_strict_stage bc fr.proj.2.1 pr.2.1,
    S3Core.limit_of_rank_one (by simpa using r)⟩

/-! ## The run counts at the head (proved) -/

/-- **Carry one and edge: both runs are empty**. At `e = 1` off the bottom,
a nonempty run gives a limit in `(v, Sv]`, below `Z_run v`. -/
theorem runs_zero (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (nb : D + 2 ≠ M v n) (hY : fr.Y = v) : fr.cA.j = 0 ∧ fr.cB.j = 0 := by
  have jA : fr.cA.j = 0 := by
    by_contra h
    obtain ⟨s, N, -, NB, -, lt, lim⟩ := step_A data hk fr (by omega)
    have hi := star_lt_Zv data hk fr he e1 nb NB
    have a1 := sj_le_stage fr.cA (show 1 ≤ fr.cA.j by omega)
    have := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
    linarith
  refine ⟨jA, ?_⟩
  by_contra h
  obtain ⟨s, N, -, NB, -, lt, lim⟩ := step_B data hk fr jA (by omega)
  have hi := star_lt_Zv data hk fr he e1 nb NB
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
  rw [αa] at hi
  linarith

/-- **Bottom and carry zero: at most one nonempty run step** ("Y = v rules out two
nonempty runs"). Two steps give a limit strictly between v and a second
projection `≤ Z_run v`. -/
theorem runs_le_one (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e01 : e = 0 ∨ e = 1)
    (hY : fr.Y = v) : fr.cA.j + fr.cB.j ≤ 1 := by
  by_contra h2
  have top : ∀ {Zw : ℚ}, Zw ≤ fr.B → (fr.cA.stage + Zw) / 2 ≤ Z v :=
    fun ZB => star_le_Zv data hk fr he e01 ZB
  rcases Nat.eq_zero_or_pos fr.cA.j with jA | jA
  · -- the larger run is empty: two steps of the smaller run
    obtain ⟨s, N, pr, NB, NP, lt, lim⟩ := step_B data hk fr jA (by omega)
    have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
    have c2β : (sbase fr.cB 2).val ≤ fr.cB.stage := sj_le_stage fr.cB (by omega)
    obtain ⟨s2, N2, pr2, NB2, -⟩ := chain_proj data hk fr (sbase fr.cB 2) c2β fr.cA.limit.1
      (by rw [← αa]; exact c2β.trans fr.order) (by rw [αa])
    have c12 : (sbase fr.cB 1).val < (sbase fr.cB 2).val := sj_lt (show 1 < 2 by omega)
    have lt2 := S3Project.midpoint_strict_stage c12 pr.2.1 pr2.2.1
    have hi := top NB2
    have := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
    rw [αa] at hi
    linarith
  · obtain ⟨s, N, pr, NB, NP, lt, lim⟩ := step_A data hk fr (by omega)
    have bα : fr.cB.core ≤ fr.cA.core := (core_order data hk fr).1
    have := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
    rcases Nat.lt_or_ge 1 fr.cA.j with jA2 | jA1
    · -- two steps of the larger run
      have fa2 := (Splits.sj_fus fr.cA.limit.1 2).1
      have a12 : Splits.sj fr.cA.core 1 < Splits.sj fr.cA.core 2 := sj_lt (show 1 < 2 by omega)
      obtain ⟨s2, N2, pr2, NB2, -⟩ := chain_proj data hk fr (baseOf fr.cB) (core_le_stage fr.cB)
        fa2 ((bα.trans (lt_sj_one _).le).trans a12.le) (sj_le_stage fr.cA (by omega))
      have lt2 := S3Project.midpoint_strict_left pr.2.1 pr2.2.1 a12
      have hi := top NB2
      have a2 := sj_le_stage fr.cA (show 2 ≤ fr.cA.j by omega)
      linarith
    · -- one step of each run: Y(b, Sa) ≤ Y(b, α) < Y(Sb, α)
      have jB : 1 ≤ fr.cB.j := by omega
      have fα := stage_fus fr.cA
      have a1α := sj_le_stage fr.cA (show 1 ≤ fr.cA.j by omega)
      have bα' : (baseOf fr.cB).val ≤ fr.cA.stage := (core_le_stage fr.cB).trans fr.order
      obtain ⟨sα, Nα, prα, -, -⟩ := chain_proj data hk fr (baseOf fr.cB) (core_le_stage fr.cB)
        fα bα' le_rfl
      have c1β : (sbase fr.cB 1).val ≤ fr.cB.stage := sj_le_stage fr.cB jB
      obtain ⟨s', N', pr', NB', -⟩ := chain_proj data hk fr (sbase fr.cB 1) c1β fα
        (c1β.trans fr.order) le_rfl
      have le1 := S3Project.First.mono_left pr.2.1 prα.2.1 a1α
      have bc : (baseOf fr.cB).val < (sbase fr.cB 1).val := lt_sj_one fr.cB.core
      have lt2 := S3Project.midpoint_strict_stage bc prα.2.1 pr'.2.1
      have hi := top NB'
      linarith

/-! ## The head row -/

/-- **The level at the head (at Y = v).** If the frame at `k₀`
projects to v, the head visit (K = M, time 0) is at level e: both margins
`A₀ = M − m_A − j_B` and `B₀ = M − s − m_B − j_A` are at least e, except that one may be `e − 1`
on an eligible core. The run counts proved above (`runs_le_one`, `runs_zero`) are premises. -/
def HeadLevel : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y = v →
    (e = 0 ∨ e = 1 → fr.cA.j + fr.cB.j ≤ 1) →
    (e = 1 → D + 2 ≠ M v n → fr.cA.j = 0 ∧ fr.cB.j = 0) →
  ∀ w : Visit v (cellR v n) fr.Y (M v n) ((0 : ℕ) : ℤ), (fr.toState w).Level e

/-- **HeadRow from HeadLevel**. The time rows are `runs_le_one` (bottom: `k = M−2`;
carry zero) and `runs_zero` (edge, where `e = 1` by `carry_at_D`; carry one), through
`τ_v = M − k − j_A − j_B` (`head_tau`). -/
theorem headRow_of_level (hl : HeadLevel) : HeadRow := by
  intro P v X V r n D l H data k hk fr e he hY w
  refine ⟨hl data hk fr e he hY (fun h => runs_le_one data hk fr he h hY)
    (fun h nb => runs_zero data hk fr he h nb hY) w, fun hD => ?_, fun hD => ?_⟩
  · rw [head_tau fr w]
    have wok := data.widthOK
    unfold Integration.LocalWidth at wok
    obtain ⟨-, -, -, cases⟩ := wok
    have kD : k = D := by rw [hk]; unfold k0; omega
    have e1 : e = 1 := by
      have h := he
      rw [kD, carry_at_D data] at h
      exact_mod_cast h
    rcases cases with ⟨-, lt, -⟩ | ⟨-, -, hD1⟩ | ⟨-, -, hD2⟩
    · omega
    · have nb : D + 2 ≠ M v n := by unfold M; omega
      have kM : k + 1 = M v n := by unfold M; omega
      obtain ⟨a, b⟩ := runs_zero data hk fr he e1 nb hY
      omega
    · have := runs_le_one data hk fr he (Or.inr e1) hY
      have kM : k + 2 = M v n := by unfold M; omega
      omega
  · rw [head_tau fr w]
    have kM : k + 1 = M v n := by rw [hk]; unfold k0 M; omega
    have nb : D + 2 ≠ M v n := by unfold M; omega
    refine ⟨fun e0 => ?_, fun e1 => ?_⟩
    · have := runs_le_one data hk fr he (Or.inl e0) hY
      omega
    · obtain ⟨a, b⟩ := runs_zero data hk fr he e1 nb hY
      omega

/-- **Fidelity: HeadLevel asks no more than HeadRow** (its premises only weaken it). -/
theorem headLevel_of_headRow (hr : HeadRow) : HeadLevel := by
  intro P v X V r n D l H data k hk fr e he hY _ _ w
  exact (hr data hk fr e he hY w).1

/-- `HeadLevel` and `HeadRow` are equivalent. -/
theorem headLevel_iff : HeadLevel ↔ HeadRow := ⟨headRow_of_level, headLevel_of_headRow⟩

/-- **Plug-in:** the leaf `HeadWalk` from `HeadLevel` and `MovedWalk`. -/
theorem headWalk_of_level (hl : HeadLevel) (mw : MovedWalk) : HeadWalk :=
  headWalk_of_parts (headRow_of_level hl) mw

end Frame

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.frame_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.chain_proj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.star_le_Zv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.step_A
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.step_B
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.runs_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.runs_le_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.headRow_of_level
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.headLevel_of_headRow
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.headLevel_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow.headWalk_of_level

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headrow
