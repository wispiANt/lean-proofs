-- `LeafHeadParts`: the three inputs of `LeafHeadLevel`'s `headLevel_of_parts`
-- (HeadLag, LamEdge, RhoSide).
module

public import Fusible.LeafHeadLevel

@[expose] public section

/-! **The head parts.**

* `lam_edge` ("the first positive edge of stage a"): for **every** ceiling core, a
  positive `λ = A − 1 − α` is at least `gap(α)/2 = b_{h(α)+2}`. With strict lag zero A is the cell
  `cellR α i`, and `i ≥ 1` puts it at or above `cellR α 1 = α + 1 + gap(α)/2`. With a positive
  strict lag, A below that edge lies in the window `[α+1, edge α 1)` of base α and index 0
  (`window_labels`), so `T A = 2A − 1 − Sα < α + 1`; but T decreases along the strict chart
  (`hp_prefix_le`), so the chart's end `cellR α i ≥ α + 1` is at most `T A`. Hence `LamEdge` is
  proved outright (`lamEdge`); it uses only `j_A = 0` of its premises.
* `HeadLag` at lag `s = 0` is `clock_le`; the open part is `HeadLagPos` (`s ≥ 1`).
* `RhoSide` at lag `s = 0` is proved. `rho_zero`: `N = b + 1`, `ρ = B − N = 2·gap v`, and
  `h(v) = h(b) + 2` (the height bound of (10), `lam_edge` on B, and B not a translate of Sb).
  Funding (`fund_of_s_zero`): `ρ > 0` makes B not a translate. Eligibility of a
  (`eligible_a_of_s_zero`): the lag-zero projection at base Sb (or of Sa at base b when a = b)
  lands exactly on `Z_run v`, so rank addition forbids rank two on a. The open part is
  `RhoSidePos` (`s ≥ 1`, the lag coordinates).

Main theorem: `headLevel_of_pos : HeadLagPos → RhoSidePos → HeadLevel`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_headrow Leaf_headlevel
noncomputable section

/-! ## The first positive edge -/

/-- The end of a strict chart is at most its start: T decreases at every interior step. -/
theorem hp_prefix_le {x z : ℚ} {d : ℕ} (w : InteriorPrefix x d z) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step above _ _ ih => exact ih.trans (FusibleNumber.TheoremC.T_lt (by linarith)).le

theorem hp_cellR_one (y : ℚ) : cellR y 1 = y + 1 + gapOf y / 2 := by
  unfold cellR; ring

theorem hp_cellR_ge_one (y : ℚ) {n : ℕ} (h : 1 ≤ n) : cellR y 1 ≤ cellR y n := by
  have g := gapOf_pos y
  have p : (2 : ℚ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  have q : gapOf y / 2 ^ n ≤ gapOf y / 2 ^ 1 :=
    div_le_div_of_nonneg_left g.le (by norm_num) p
  unfold cellR
  linarith

theorem hp_edge_one (y : ℚ) : Theorem6.edge y (0 + 1) = y + 1 + gapOf y / 2 := by
  simp only [Theorem6.edge, Theorem6.S]; ring

/-- **First positive edge of the stage**: for every ceiling core, a positive
`λ = A − 1 − α` is at least `gap(α)/2 = b_{h(α)+2}`. -/
theorem lam_edge {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (pos : 0 < A - 1 - c.stage) : gapOf c.stage / 2 ≤ A - 1 - c.stage := by
  by_contra! hlt
  have fa : IsFusible c.stage := c.lag.1
  have g := gapOf_pos c.stage
  have w := c.lag.2.2
  rcases Nat.eq_zero_or_pos c.p with p0 | pp
  · rw [p0] at w
    have e := prefix_zero w
    rcases Nat.eq_zero_or_pos c.i with i0 | ip
    · rw [i0, BottomTransport.cellR_zero] at e
      linarith
    · have h1 := hp_cellR_ge_one c.stage ip
      rw [hp_cellR_one] at h1
      linarith
  · obtain ⟨d, hd⟩ : ∃ d, c.p = d + 1 := ⟨c.p - 1, by omega⟩
    rw [hd] at w
    cases w with
    | step above inside tail =>
      have h1 := hp_prefix_le tail
      have h2 := (ReferenceBit.cell_bounds c.stage c.i).1
      have lo : Theorem6.edge c.stage 0 ≤ A := by
        rw [Theorem6.edge_zero]; linarith [c.above]
      have hi : A < Theorem6.edge c.stage (0 + 1) := by
        rw [hp_edge_one]; linarith
      obtain ⟨hb, hi0⟩ := window_labels fa lo hi
      have TA : FusibleNumber.TheoremC.T A = 2 * A - 1 - c.stage - gapOf c.stage := by
        unfold FusibleNumber.TheoremC.T FusibleNumber.partner
        rw [hb, hi0]
        ring
      linarith

/-- **`LamEdge` is proved**. Of its premises only `j_A = 0` (so `α = a`) is used. -/
theorem lamEdge : LamEdge := by
  intro P v X V r n D l H data k hk fr hY kM c1 jA jB pos
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have h := lam_edge fr.cA pos
  have g : gapOf fr.cA.core = 1 / 2 ^ (hmax fr.cA.core + 1) := rfl
  have bitg : bit (hmax fr.cA.core + 2) = gapOf fr.cA.core / 2 := by
    rw [g, bit_eq]; ring
  rw [bitg, ← αa]
  exact h

/-! ## HeadLag: the lag-zero case -/

/-- **The open part of `HeadLag`**: `HeadLag` at a positive lag. -/
def HeadLagPos : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k), fr.Y = v → 1 ≤ fr.s →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1

/-- `HeadLag` from its positive-lag part: at `s = 0` it is `clock_le`. -/
theorem headLag_of_pos (h : HeadLagPos) : HeadLag := by
  intro P v X V r n D l H data k hk fr hY
  rcases Nat.eq_zero_or_pos fr.s with s0 | sp
  · rw [s0, zero_add]; exact clock_le k _ _
  · exact h data hk fr hY sp

/-! ## RhoSide at lag zero -/

/-- **The open part of `RhoSide`**: `RhoSide` at a positive lag, where the argument
works in the lag coordinates `y' = (x+b+1)/2`. -/
def RhoSidePos : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k), fr.Y = v →
    k + 1 = M v n → carry v X V r n H k = 1 → fr.cA.j = 0 → fr.cB.j = 0 →
    fr.A - 1 - fr.cA.stage = 0 → 1 ≤ fr.s →
    S3Core.Eligible fr.cA.core ∧ fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k

section Rho
variable {P v X V r : ℚ} {n D l H : ℕ}

theorem gap_bit (x : ℚ) : gapOf x = bit (hmax x + 1) := rfl

/-- **The ρ-branch at lag zero** (with s = 0, so `y' = v`): `N = b + 1`,
`B = N + 2·gap v`, and `h(v) = h(b) + 2`. The height bound of (10) gives `h(v) ≥ h(b)+1`; the
first positive edge of stage b (`lam_edge` on B) gives `h(v) ≤ h(b)+2`; and `h(v) = h(b)+1`
would make `B = Sb + 1`, a translate of Sb, against B's exact stage b. -/
theorem rho_zero (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) (s0 : fr.s = 0) :
    fr.N = fr.cB.core + 1 ∧ fr.B = fr.N + 2 * gapOf v ∧ hmax v = hmax fr.cB.core + 2 := by
  have he : (((1 : ℤ)) : ℚ) = carry v X V r n H k := by rw [c1]; norm_num
  have nb : D + 2 ≠ M v n := by
    rcases column data hk he with ⟨k2, -, -⟩ | ⟨-, nb, -⟩
    · omega
    · exact nb
  have disp := head_disp data hk fr he rfl nb hY jA
  have eqN := fr.proj.2.2.2.2.1
  rw [s0] at eqN
  simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at eqN
  have eqN' : fr.N - fr.cA.core = fr.cB.core + 1 - fr.cA.core := eqN
  have Neq : fr.N = fr.cB.core + 1 := by linarith
  have Beq : fr.B = fr.N + 2 * gapOf v := by linarith
  refine ⟨Neq, Beq, ?_⟩
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  have ht : fr.s + 1 + max (hmax (T^[fr.s] fr.cA.core)) (hmax fr.cB.core) ≤ hmax v := by
    have := fr.proj.2.2.2.2.2.2.2
    rw [y] at this
    exact this
  have lo : hmax fr.cB.core + 1 ≤ hmax v := by
    have := le_max_right (hmax (T^[fr.s] fr.cA.core)) (hmax fr.cB.core)
    omega
  have βb : fr.cB.stage = fr.cB.core := by rw [← fr.cB.run, jB, RunWords.sj_zero]
  have gv := gapOf_pos v
  have pos : 0 < fr.B - 1 - fr.cB.stage := by rw [βb]; linarith
  have edge := lam_edge fr.cB pos
  rw [βb] at edge
  have two : 2 * gapOf v = bit (hmax v) := Splits.two_gap v
  have half : gapOf fr.cB.core / 2 = bit (hmax fr.cB.core + 2) := by
    rw [gap_bit, bit_eq, bit_eq]; ring
  have hi : hmax v ≤ hmax fr.cB.core + 2 := by
    by_contra! h
    have := Theorem6.bit_lt h
    linarith
  rcases (show hmax v = hmax fr.cB.core + 1 ∨ hmax v = hmax fr.cB.core + 2 by omega) with h1 | h2
  · exfalso
    have fb := fr.cB.limit.1
    have fSb : IsFusible (fr.cB.core + gapOf fr.cB.core) := (succ_eq fb).1
    have one : 1 ≤ fr.cB.core + gapOf fr.cB.core := by
      linarith [WalkAdapter.core_one fr.cB, gapOf_pos fr.cB.core]
    have gb : gapOf fr.cB.core = 2 * gapOf v := by rw [two, gap_bit, h1]
    have t := lag_translate fSb one
    rw [show fr.cB.core + gapOf fr.cB.core + 1 = fr.B by linarith] at t
    obtain ⟨-, st, -⟩ := lag_unique fr.cB.lag t
    rw [βb] at st
    linarith [gapOf_pos fr.cB.core]
  · exact h2

/-- **a is eligible at lag zero** (with s = 0). By `rho_zero`, `gap b = 4·gap v`.
If `a ≥ Sb`, the lag-zero projection of a at base Sb lands on `(a + Sb + 1)/2 = Z_run v`; if
`a < Sb` then `a = b`, and the projection of Sa at base b lands on `(Sa + b + 1)/2 = Z_run v`.
Either way rank two on a would put rank two on `Z_run v` (rank addition), which has none. -/
theorem eligible_a_of_s_zero (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) (s0 : fr.s = 0) : S3Core.Eligible fr.cA.core := by
  obtain ⟨Neq, Beq, hv⟩ := rho_zero data hk fr hY kM c1 jA jB lam0 s0
  have la := fr.cA.limit
  have lb := fr.cB.limit
  have gv := gapOf_pos v
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  have ba := (core_order data hk fr).1
  obtain ⟨-, -, -, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have l1 := fr.proj.1.1
  rw [s0] at l1
  simp only [Function.iterate_zero, id_eq] at l1
  have low : fr.cA.core < fr.cB.core + 1 := l1
  have g4 : gapOf fr.cB.core = 4 * gapOf v := by
    rw [gap_bit, gap_bit, hv, bit_eq, bit_eq]; ring
  have g8 : gapOf v ≤ 1 / 8 := by
    have h3 : bit 3 = 1 / 8 := by rw [bit_eq]; norm_num
    rw [gap_bit, ← h3]
    exact Theorem6.bit_le (show 3 ≤ hmax v + 1 by omega)
  have fb := lb.1
  have fSb : IsFusible (fr.cB.core + gapOf fr.cB.core) := (succ_eq fb).1
  have one : 1 ≤ fr.cB.core + gapOf fr.cB.core := by
    linarith [WalkAdapter.core_one fr.cB, gapOf_pos fr.cB.core]
  rw [S3Core.eligible_iff la]
  intro r2
  rcases lt_or_ge fr.cA.core (fr.cB.core + gapOf fr.cB.core) with aS | Sa
  · -- a < Sb forces a = b: move the argument to Sa at base b
    have ab : fr.cA.core = fr.cB.core := by
      by_contra hne
      exact (succ_eq fb).2 _ la.1 ⟨lt_of_le_of_ne ba (Ne.symm hne), aS⟩
    have g : gapOf fr.cA.core = 1 / 2 ^ (hmax fr.cA.core + 1) := rfl
    have sa : Splits.sj fr.cA.core 1 = fr.cA.core + gapOf fr.cA.core := by
      rw [Splits.sj_c, Splits.two_gap, g]; ring
    have ga : gapOf fr.cA.core = 4 * gapOf v := by rw [ab]; exact g4
    have fsa := (Splits.sj_fus la.1 1).1
    have bsa : (baseOf fr.cB).val ≤ Splits.sj fr.cA.core 1 :=
      ba.trans (lt_sj_one _).le
    have saB : Splits.sj fr.cA.core 1 < fr.B := by rw [sa]; linarith
    obtain ⟨s', N', pr', N'B⟩ := S3Project.projection data.ih (baseOf fr.cB) fsa bsa saB BP
      (witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB))
    have N'P : N' ≤ P := N'B.trans BP
    have N'eq : N' = fr.cB.core + 1 :=
      S3Project.first_low data.ih pr'.2.1 N'P (by show _ < fr.cB.core + 1; rw [sa]; linarith)
    have rb : HasLeftRank 2 (baseOf fr.cB).val := by
      show HasLeftRank 2 fr.cB.core; rw [← ab]; exact r2
    have := S3Link.midpoint_rank_two data.ih fsa pr' N'P (Or.inr (Or.inr rb))
    have eq : (Splits.sj fr.cA.core 1 + N') / 2 = v + 2 * gapOf v := by
      rw [sa, N'eq]; rw [ab] at y ga ⊢; rw [Neq] at y; linarith
    rw [eq] at this
    exact run_top_not_left_rank_two data.fv this
  · -- Sb ≤ a: move the base to Sb with the argument a fixed
    let c : OmegaBase := ⟨fr.cB.core + gapOf fr.cB.core, fSb, one⟩
    have wit : OrderedOmegaDerivative c (fr.cB.core + gapOf fr.cB.core + 1) :=
      orderedOmegaDerivative_translate c fSb le_rfl
    have aW : fr.cA.core < fr.cB.core + gapOf fr.cB.core + 1 := by linarith [gapOf_pos fr.cB.core]
    have WP : fr.cB.core + gapOf fr.cB.core + 1 ≤ P := by
      have := data.cut
      rw [Neq] at y
      linarith
    obtain ⟨s', N', pr', N'W⟩ := S3Project.projection data.ih c la.1 Sa aW WP wit
    have N'P : N' ≤ P := N'W.trans WP
    have N'eq : N' = fr.cB.core + gapOf fr.cB.core + 1 :=
      S3Project.first_low data.ih pr'.2.1 N'P aW
    have := S3Link.midpoint_rank_two data.ih la.1 pr' N'P (Or.inr (Or.inl r2))
    have eq : (fr.cA.core + N') / 2 = v + 2 * gapOf v := by
      rw [N'eq]; rw [Neq] at y; linarith
    rw [eq] at this
    exact run_top_not_left_rank_two data.fv this

/-- **Funding at lag zero** (at `s = 0`): `ρ = B − N = 2·gap v > 0` with `N = b + 1`
makes B not a translate, so `m_B ≤ k`. -/
theorem fund_of_s_zero (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) (s0 : fr.s = 0) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k := by
  obtain ⟨Neq, Beq, -⟩ := rho_zero data hk fr hY kM c1 jA jB lam0 s0
  have gv := gapOf_pos v
  have βb : fr.cB.stage = fr.cB.core := by rw [← fr.cB.run, jB, RunWords.sj_zero]
  have pos : 0 < fr.B - 1 - fr.cB.stage := by rw [βb]; linarith
  have := clock_lt_of_lam_pos fr.cB pos
  omega

/-- `RhoSide` from its positive-lag part: at `s = 0` both conjuncts are proved. -/
theorem rhoSide_of_pos (h : RhoSidePos) : RhoSide := by
  intro P v X V r n D l H data k hk fr hY kM c1 jA jB lam0
  rcases Nat.eq_zero_or_pos fr.s with s0 | sp
  · exact ⟨eligible_a_of_s_zero data hk fr hY kM c1 jA jB lam0 s0,
      fund_of_s_zero data hk fr hY kM c1 jA jB lam0 s0⟩
  · exact h data hk fr hY kM c1 jA jB lam0 sp

end Rho

/-! ## HeadLevel and HeadRow -/

/-- **HeadLevel from the positive-lag inputs** (at Y = v). `LamEdge` is proved
(`lamEdge`); `HeadLag` and `RhoSide` are proved at lag zero and left open at a positive lag. -/
theorem headLevel_of_pos (hlag : HeadLagPos) (hrho : RhoSidePos) : HeadLevel :=
  headLevel_of_parts (headLag_of_pos hlag) lamEdge (rhoSide_of_pos hrho)

/-- **Plug-in:** the leaf `HeadRow` from the positive-lag inputs. -/
theorem headRow_of_pos (hlag : HeadLagPos) (hrho : RhoSidePos) : HeadRow :=
  headRow_of_parts (headLag_of_pos hlag) lamEdge (rhoSide_of_pos hrho)

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.hp_prefix_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.lam_edge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.lamEdge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.headLag_of_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.rho_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.eligible_a_of_s_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.fund_of_s_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.rhoSide_of_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.headLevel_of_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts.headRow_of_pos

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headparts
