-- `LeafHeadAtL`: the leaf `ColumnWalk2.HeadAtL` (the head at the exit column in
-- edge/bottom, exit count (12)).
module

public import Fusible.ColumnWalk2

@[expose] public section

/-! **The head at the exit column l (edge and bottom).** In edge and bottom the walk may still sit
at the head v at l (`Top`: `Y = v`, `d₀ = −1`), for `D = l` or in bottom after a successor run
(`l = D+1 = M−1`). The exit count (12) is a trace **from r** to the cell over the exit projection.

* Proved: the conclusion of `HeadAtL` can never come from the head: any trace from r ends
  strictly below v+1, and at a `Top` state the exit projection of V's ceiling core **is** v
  (`exit_proj_eq`, the identification of `exit_count`). So `HeadAtL` asks exactly that the head
  configuration does not occur at l (`headAtL_iff`).
* The reason: the exit projection is strictly below v, "hence real". Named
  here as `ExitBelowV` (frame-level, no walk), and `headAtL : ExitBelowV → HeadAtL`.
* Proved unconditionally: the chain `a ≤ α ≤ V−1 ≤ r−d−1 < v` (`core_lt`), the
  projection bound `Y ≤ a + 1/2^(s+1)` (`proj_le`), and `Y < v` whenever an infinite point lies in
  `(a, v]` (`below_of_infinite`), in particular when v is infinite, when `a + 1/2 < v`
  (`below_of_core`), and at stage one (`a = 1`).
* Not derivable from the chain alone: `α < v` gives only `Y < v + 1/2`;

Nothing of ColumnWalkCore, CWStart, S3Core, S3Project or ColumnWalk2 is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
noncomputable section

/-! ## The named input -/

/-- **The exit projection lies strictly below v.** In edge and bottom
(`D ≤ h(v)+n`), for V's ceiling core `a` on grid l and the stage-one projection (10) of a
(lag s, first witness N ≤ V), the midpoint `Y = (a+N)/2` is strictly below v. This is the
argument's "It is strictly below v, hence real. In general α ≤ V−1 ≤ r−d−1 < v", read at the
exit column only. It mentions no walk. -/
def ExitBelowV : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  D ≤ hmax v + n → l ≤ M v n →
  ∀ (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ},
    S3Project.Projection omegaBaseOne c.core s N → N ≤ V → (c.core + N) / 2 < v

/-- **No head at l.** The premises of `HeadAtL` are contradictory. -/
def NoHeadAtL : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  D ≤ hmax v + n → l ≤ M v n →
  ∀ st : State P v X V H l r, st.Top → st.Level 1 → 0 ≤ st.τ →
  ∀ (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ},
    S3Project.Projection omegaBaseOne c.core s N → N ≤ V → False

/-! ## The local chain -/

section Chain
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- `r < v+1`: the reference lies below the head (`f < d`). -/
theorem r_lt (data : Integration.Local P v X V r n D l H) : r < v + 1 := by
  have w := data.widthOK
  unfold Integration.LocalWidth at w
  obtain ⟨-, lt, -⟩ := w
  linarith

/-- `V ≤ r − d`: from `X + V = Z v − d + r` and `Z v ≤ X`. -/
theorem V_le (data : Integration.Local P v X V r n D l H) : V ≤ r - Integration.width v n := by
  have := data.sum; have := data.highX; linarith

/-- **The chain** `a ≤ α ≤ V−1 ≤ r−d−1 < v−d`, for any ceiling core of V. -/
theorem core_lt (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (c : S3Core.CeilingCore P v V k) : c.core + 1 + Integration.width v n < v + 1 := by
  have h1 : c.core ≤ c.stage := c.run ▸ S3Core.sj_ge c.core c.j
  have h2 := c.above
  have h3 := V_le data
  have h4 := r_lt data
  linarith

end Chain

/-! ## The projection (10) with base one -/

/-- `a < N ≤ a + 1/2^s`: the first witness is within one tick of width `2^{-s}` above a. -/
theorem proj_le {a N : ℚ} {s : ℕ} (pr : S3Project.Projection omegaBaseOne a s N) :
    a < N ∧ N ≤ a + 1 / 2 ^ s := by
  obtain ⟨-, first, -, lo, eq, -⟩ := pr
  refine ⟨first.1, ?_⟩
  have b1 : (omegaBaseOne.val : ℚ) = 1 := rfl
  rw [b1] at lo eq
  have p : (0 : ℚ) < 2 ^ s := by positivity
  have : N - a ≤ 1 / 2 ^ s := by
    rw [eq]; exact div_le_div_of_nonneg_right (by linarith) p.le
  linarith

/-- An infinite point in `(a, v]` puts the projection strictly below v. -/
theorem below_of_infinite {a N v w : ℚ} {s : ℕ} (pr : S3Project.Projection omegaBaseOne a s N)
    (aw : a < w) (wv : w ≤ v) (iw : InfiniteLeftRank w) : (a + N) / 2 < v := by
  have Nw : N ≤ w := pr.2.1.2.2 w aw ((orderedOmegaDerivative_one_iff w).mpr iw)
  have := pr.2.1.1
  linarith

/-- `a + 1/2 < v` puts the projection strictly below v. -/
theorem below_of_core {a N v : ℚ} {s : ℕ} (pr : S3Project.Projection omegaBaseOne a s N)
    (av : a + 1 / 2 < v) : (a + N) / 2 < v := by
  obtain ⟨-, hi⟩ := proj_le pr
  have : (1 : ℚ) / 2 ^ s ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  linarith

/-- **ExitBelowV in the cases the words cover.** In edge and bottom the exit projection
is strictly below v when v is infinite, when an infinite point lies in `(a, v]`, or when
`a + 1/2 < v` (this contains the stage-one case `a = 1`, since `2 < v`). -/
theorem exitBelowV_cases {P v V : ℚ} {l : ℕ} (c : S3Core.CeilingCore P v V l) {s : ℕ}
    {N : ℚ} (pr : S3Project.Projection omegaBaseOne c.core s N)
    (h : (∃ w, c.core < w ∧ w ≤ v ∧ InfiniteLeftRank w) ∨ c.core + 1 / 2 < v) :
    (c.core + N) / 2 < v := by
  rcases h with ⟨w, aw, wv, iw⟩ | h
  · exact below_of_infinite pr aw wv iw
  · exact below_of_core pr h

theorem exitBelowV_of_infinite {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (iv : InfiniteLeftRank v)
    (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N) : (c.core + N) / 2 < v := by
  have := core_lt data c
  have : (0:ℚ) < Integration.width v n := by rw [Integration.width_eq]; exact bit_pos _
  exact below_of_infinite pr (by linarith) le_rfl iv

theorem exitBelowV_stage_one {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (c : S3Core.CeilingCore P v V l)
    (one : c.core = 1) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N) : (c.core + N) / 2 < v :=
  below_of_core pr (by rw [one]; linarith [data.band])

/-! ## The head at l: the exit projection is v -/

/-- **At a `Top` state at l the exit projection of V's ceiling core is v**, or `v = 3/2`
(impossible, `2 < v`) when U is on the A side. The identification is `exit_count`'s:
the roofs at l are V and `U = X+w`, U's core is 1 (exact omega), and the strict lag,
the core, the lag s and the first witness N are unique. -/
theorem exit_proj_eq {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    (st : State P v X V H l r) (tp : st.Top) (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N) : (c.core + N) / 2 = v := by
  have lH : l < H := by have := data.deep; omega
  obtain ⟨hY, -⟩ := tp
  rcases st with ⟨A, B, sides, cA, cB, order, s', N', proj, K, d0, visit⟩
  simp only [State.Y] at hY
  rcases sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [roof_low data.gridV lH] at hA
    rw [roof_high data.gridX lH] at hB
    subst hA hB
    obtain ⟨-, hst, -⟩ := StrictCharts.lag_unique cA.lag c.lag
    obtain ⟨hc, -⟩ := S3Core.core_unique cA.limit c.limit (by rw [cA.run, c.run, hst])
    obtain ⟨hb1, -⟩ := core_of_stage_one cB ((cB.exact_stage omegaBaseOne).mp (exact_one data))
    have hb : baseOf cB = omegaBaseOne := Subtype.ext hb1
    rw [hb, hc] at proj
    have hN := S3Project.First.unique pr.2.1 proj.2.1
    rw [hc] at hY
    rw [hN]; exact hY
  · rw [roof_high data.gridX lH] at hA
    rw [roof_low data.gridV lH] at hB
    subst hA hB
    have sA : cA.stage = 1 := (cA.exact_stage omegaBaseOne).mp (exact_one data)
    obtain ⟨ha1, -⟩ := core_of_stage_one cA sA
    rw [ha1] at proj hY
    have b1 : cB.core = 1 :=
      (core_of_stage_one cB (le_antisymm (sA ▸ order) cB.lag.2.1)).1
    have hb : baseOf cB = omegaBaseOne := Subtype.ext b1
    rw [hb] at proj
    obtain ⟨-, hi⟩ := proj_le proj
    have : (1 : ℚ) / 2 ^ s' ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have := data.band
    exfalso; linarith

/-- No trace from r reaches the cell over v (the walk descends from `r < v+1`). -/
theorem no_trace {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {d k : ℕ} (tr : CellTrace 2 r d (cellR Y k)) : Y < v := by
  have := CWStart.trace_le2 tr
  have := CWStart.cell_ge Y k
  have := r_lt data
  linarith

/-! ## Main theorems -/

/-- **`HeadAtL` from `ExitBelowV`**: the head configuration at l is
empty, so the exit count holds vacuously there; at every other exit `exit_count` applies. -/
theorem noHead (eb : ExitBelowV) : NoHeadAtL := by
  intro P v X V r n D l H data hD lM st tp _ _ c s N pr NV
  have e := exit_proj_eq data st tp c pr
  have b := eb data hD lM c pr NV
  linarith

theorem headAtL_of_noHead (nh : NoHeadAtL) : ColumnWalk2.HeadAtL := by
  intro P v X V r n D l H data hD lM st tp lv tm c s N pr NV
  exact (nh data hD lM st tp lv tm c pr NV).elim

theorem headAtL (eb : ExitBelowV) : ColumnWalk2.HeadAtL := headAtL_of_noHead (noHead eb)

/-- **Fidelity: `HeadAtL` asks exactly `NoHeadAtL`.** Its conclusion (a trace from r to the
cell over the exit projection) is impossible at a head state, whose exit projection is v. -/
theorem noHead_of_headAtL (atL : ColumnWalk2.HeadAtL) : NoHeadAtL := by
  intro P v X V r n D l H data hD lM st tp lv tm c s N pr NV
  obtain ⟨d, k, -, -, tr, -⟩ := atL data hD lM st tp lv tm c pr NV
  have := no_trace data tr
  have := exit_proj_eq data st tp c pr
  linarith

theorem headAtL_iff : ColumnWalk2.HeadAtL ↔ NoHeadAtL := ⟨noHead_of_headAtL, headAtL_of_noHead⟩

/-- **Fidelity: on head data, `HeadAtL` gives `ExitBelowV`'s conclusion.** So `ExitBelowV`
asks, at the head configuration, nothing beyond `HeadAtL`. -/
theorem below_of_headAtL (atL : ColumnWalk2.HeadAtL) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (hD : D ≤ hmax v + n) (lM : l ≤ M v n)
    (st : State P v X V H l r) (tp : st.Top) (lv : st.Level 1) (tm : 0 ≤ st.τ)
    (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N) (NV : N ≤ V) :
    (c.core + N) / 2 < v :=
  (noHead_of_headAtL atL data hD lM st tp lv tm c pr NV).elim

/-- **The column walk with `ExitBelowV` in place of `HeadAtL`** (plug-in check). -/
theorem walk_exitBelowV (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (eb : ExitBelowV) :
    Integration.Walk :=
  ColumnWalk2.walk_leaves iw succ lim one joint hl hd (headAtL eb)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.core_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.proj_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.below_of_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.below_of_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.exitBelowV_cases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.exitBelowV_of_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.exitBelowV_stage_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.exit_proj_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.no_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.noHead
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.headAtL
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.headAtL_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.below_of_headAtL
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headatl.walk_exitBelowV
