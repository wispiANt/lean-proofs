-- the head walk's packing and the walk factored through RowCasesH.
-- Downstream of Leaves15 (`Leaves15`).
module

public import Fusible.Leaves15

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves16
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15
noncomputable section

/-! ## 1. An actual trace is a Chain

Every step of a floor-two trace from a pure cell is a pure step (`Leaf_walkapi.pure_step`): a column move
over a successor `S z ↦ z` (erase the last digit `b_{h(S z)}`, index +1, precision kept) or a skip over a
limit (erase `b_C` at the precision `C`, index 0). Each is `Leaf_chains.rung`; `chain_trans` composes them.
So a trace between pure cells gives a `Chain` with the **exact** precisions and step count. -/

theorem grid_up {u : ℚ} {j k : ℕ} (h : j ≤ k) (g : EnxLimit.Grid u j) : EnxLimit.Grid u k := by
  obtain ⟨U, rfl⟩ := g
  refine ⟨U * 2 ^ (k - j), ?_⟩
  have e : (2 : ℚ) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [e]
  push_cast
  field_simp

/-- A successor `z + g_z` is on no grid below its height (its last digit is `b_{h(z)+1}`). -/
theorem succ_choice {z : ℚ} (fz : IsFusible z) :
    ∀ j < hmax (z + gapOf z), ¬ EnxLimit.Grid (z + gapOf z) j := by
  intro j hj g
  have hh : hmax (z + gapOf z) = hmax z + 1 := hmax_succ fz
  have gz : EnxLimit.Grid z (hmax z) := Splits.gridF fz le_rfl
  have g' : EnxLimit.Grid (z + gapOf z) (hmax z) := grid_up (by omega) g
  have d := gSub g' gz
  rw [show z + gapOf z - z = 1 / 2 ^ (hmax z + 1) by unfold gapOf; ring] at d
  exact Splits.not_grid_half _ d

theorem cell_eq {y z : ℚ} {n m : ℕ} (fy : IsFusible y) (fz : IsFusible z) (e : cellR y n = cellR z m) :
    y = z ∧ n = m := by
  have h1 : y ≤ z := ReferenceBit.cell_base_le fz fy (by rw [← e]; exact (ReferenceBit.cell_bounds y n).1)
  have h2 : z ≤ y := ReferenceBit.cell_base_le fy fz (by rw [e]; exact (ReferenceBit.cell_bounds z m).1)
  obtain rfl : y = z := le_antisymm h1 h2
  exact ⟨rfl, Leaf_walkapi.cell_index_inj e⟩

theorem trace_succ {f x z : ℚ} {d : ℕ} (w : CellTrace f x (d + 1) z) : f ≤ x ∧ CellTrace f (T x) d z := by
  cases w with
  | step h t => exact ⟨h, t⟩

/-- **One pure step is a rung** with exact output precision. -/
theorem step_chain {y : ℚ} {n : ℕ} (fy : IsFusible y) (y1 : 1 ≤ y) :
    ∃ z k, IsFusible z ∧ T (cellR y n) = cellR z k ∧
      (1 ≤ z → Chain y (hmax y + 1 + n) z (hmax z + 1 + k) 1) := by
  have y0 : 0 < y := by linarith
  obtain ⟨z, k, fz, -, mv, cs⟩ := Leaf_walkapi.pure_step fy y0 n
  refine ⟨z, k, fz, mv, fun z1 => ?_⟩
  rcases cs with ⟨ey, rfl, -⟩ | ⟨ns, rfl, -⟩
  · have ey' : y = z + gapOf z := ey
    have hh : hmax y = hmax z + 1 := by rw [ey']; exact hmax_succ fz
    have shape : y - bit (hmax y) = z := by
      rw [hh, ey']; unfold gapOf bit; ring
    have ch := Leaf_chains.rung (p := hmax y + 1 + n) fy y0 (Splits.gridF fy le_rfl) (by omega)
      (fun _ => by rw [ey']; exact succ_choice fz) fz z1 shape
    rwa [show hmax z + 1 + (hmax y + 1 + n - hmax y) = hmax z + 1 + (n + 1) by omega] at ch
  · obtain ⟨-, mv', -⟩ := Leaf_walkapi.limit_move fy y0 ns n
    obtain ⟨ez, -⟩ := cell_eq fz (Leaf_walkapi.limit_move fy y0 ns n).1 (mv.symm.trans mv')
    have ch := Leaf_chains.rung (p := hmax y + 1 + n) (c := hmax y + 1 + n) fy y0
      (Splits.gridF fy (by omega)) le_rfl (fun s => absurd s ns) fz z1 ez.symm
    rwa [Nat.sub_self] at ch

/-- **A floor-two trace between pure cells is a Chain** at the exact precisions and step count. -/
theorem chain_of_trace (d : ℕ) : ∀ {y z : ℚ} {n m : ℕ}, IsFusible y → 1 ≤ y → IsFusible z → 1 ≤ z →
    CellTrace 2 (cellR y n) d (cellR z m) → Chain y (hmax y + 1 + n) z (hmax z + 1 + m) d := by
  induction d with
  | zero =>
    intro y z n m fy _ fz _ w
    have e : cellR y n = cellR z m := w.at_end
    obtain ⟨rfl, rfl⟩ := cell_eq fy fz e
    exact .nil _ _
  | succ d ih =>
    intro y z n m fy y1 fz z1 w
    obtain ⟨-, t⟩ := trace_succ w
    obtain ⟨z', k, fz', mv, ch⟩ := step_chain (n := n) fy y1
    rw [mv] at t
    have z'1 : 1 ≤ z' := by
      rcases Nat.eq_zero_or_pos d with rfl | dp
      · obtain ⟨rfl, -⟩ := cell_eq fz' fz t.at_end
        exact z1
      · have f0 := Leaf_walkapi.trace_floor_before t 0 dp
        simp only [Function.iterate_zero, id_eq] at f0
        exact ReferenceBit.cell_base_le fz' (by simpa using natCast_fusible 1)
          (by linarith : (1 : ℚ) + 1 ≤ cellR z' k)
    have h := Leaf_chains.chain_trans (ch z'1) (ih fz' z'1 fz z1 t)
    rwa [Nat.add_comm 1 d] at h

/-- **A Reach is a Chain from v at M**: the actual trace, with precision and time at least the
reach's. -/
theorem chain_of_reach {v Y : ℚ} {n K d : ℕ} (fv : IsFusible v) (v1 : 1 ≤ v) (fY : IsFusible Y)
    (Y1 : 1 ≤ Y) (h : Reach v n Y K d) : ∃ K' d', K ≤ K' ∧ d ≤ d' ∧ Chain v (M v n) Y K' d' := by
  obtain ⟨d', m, t, dd, pp⟩ := h
  exact ⟨_, d', pp, dd, chain_of_trace d' fv v1 fY Y1 t⟩

/-! ## 2. The packing (first compiled checkpoint)

`PlanSteps` with `x = v`, `g = M`, `E = toV fr`, the chain, both remaining indices zero, the nil `JWalk`,
the full G family from `smaller_frames_free` and constant-zero resets. Its tracked precision is exactly
the chain's precision and its count exactly the chain's count. -/

theorem plan_of_chain {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) {K d : ℕ}
    (ch : Chain v (M v n) fr.Y K d) :
    ∃ st : PlanSteps fr n, st.prec = K ∧ st.c1 + st.iB + st.iA = d := by
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  let st : PlanSteps fr n :=
    { x := v, g := M v n, E := toV fr, p0 := K, d0 := d, fx := data.fv,
      x1 := by linarith [data.band], xv := le_rfl,
      gx := Splits.gridF data.fv (by unfold M; omega), gM := le_rfl, chain := ch,
      iA := 0, iB := 0, hiA := Nat.zero_le _, hiB := Nat.zero_le _, side := Or.inr rfl,
      R0 := toV fr, R0a := (Leaf_runarith.sj_zero _).symm, R0b := (Leaf_runarith.sj_zero _).symm,
      q1 := K, c1 := d, lower := JWalk.nil _ _ _, G := G,
      hGa := fun i hi => (hG i hi).1, hGb := fun i hi => (hG i hi).2,
      rS := fun _ => 0, rA := fun _ => 0,
      sAlt := fun i hi => absurd hi (Nat.not_lt_zero i),
      aAlt := fun i hi => absurd hi (Nat.not_lt_zero i) }
  refine ⟨st, ?_, rfl⟩
  show posPrec 0 (posPrec 0 K (fS fr G fun _ => 0) 0) (fA fr fun _ => 0) 0 = K
  rw [posPrec_above le_rfl, posPrec_above le_rfl]

/-! ## 3. The minimal sufficient statement and RowCasesH -/

/-- **`TraceRows`**: under exactly RowCasesH's binders (Leaves15), the frame is reached
from the head cell `𝒞(v, n)` at precision K in d steps, and the rows hold at `(K, d)`. -/
def TraceRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **RowCasesH from TraceRows, by its third disjunct**. -/
theorem rowCasesH_of_trace (h : TraceRows) : RowCasesH := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨K, d, re, rows⟩ := h data hk fr e he hY
  obtain ⟨K', d', hK, hd, ch⟩ := chain_of_reach data.fv (by linarith [data.band]) (toV fr).fusY
    (toV fr).one_lt.le re
  obtain ⟨st, sp, sc⟩ := plan_of_chain data hk fr ch
  refine Or.inr (Or.inr ⟨st, ?_⟩)
  rw [sp, sc]
  exact rows.mono hK (by exact_mod_cast hd)

/-- **TraceRows is no stronger than RowCasesH**: every alternative already yields a reach of the frame
with its rows (as in `jAlignRows_of_H`). So `TraceRows ↔ RowCasesH`, and the old binder implies it. -/
theorem traceRows_of_rowCasesH (h : RowCasesH) : TraceRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨c, g⟩ | ⟨⟨cv⟩⟩ | ⟨st, rows⟩
  · have h01 := Leaf_unit1geo.carry01 data hk he
    let u : Col33U fr n D e := ⟨c, by
      rcases h01 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, unit1_of_geoC data hk fr c (g h)⟩⟩
    obtain ⟨K, d, re, rows⟩ := col33U_rows data hk fr u
    exact ⟨K, d, re, rows⟩
  · obtain ⟨K, d, re, rows⟩ := Leaf_abovev.col33V_rows data hk fr cv
    exact ⟨K, d, re, rows⟩
  · exact ⟨_, _, steps_reach data hk fr st, rows⟩

theorem traceRows_of_headIn (h : HeadIn) : TraceRows := traceRows_of_rowCasesH (rowCasesH_of_in h)

/-! ## 3a. Closed without input: carry ≤ 0 with the top at or below v

At `e ≤ 0` `LeafCol33E`'s rows need no field 5, so a frame whose top `R0 = (α, β)` is at or below v needs only
field 1 (the lowering γ → β from the entry lemma's top `Y_* = (α+Z)/2`) and topLag. Order 2 is the smaller run from
`smaller_frames_free`, order 1 `order1_larger` (β ≤ a) or `order1_cross` (a crossing), the resets `LeafResetReach`'s.
The lowering (Leaf_lowering's four branches, without its input `AboveV`):
* `Y_* ≤ v`: lowering's own fixed-lag grid visit or smaller reset from the visited entry;
* `Y_* > v`, fixed lag: `align_above` puts R0 on grid k+1;
* `Y_* > v`, lag rise: `rise_above` (the "independent attack"): the lifted edge
  L ≤ v is visited from `𝒞(v,n)` on grid M and its limit departure lands at `2M − s₀ + 2`. -/

section Low
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag

/-- **The entry top lies strictly below `Z v`** when the lowered top R0 is at or below v and the
entry top above v: `Y_* ≤ v + t₀/2 ≤ Z v` (`star_eq`), and at `Z v` both displacements vanish, so `Z = B`,
γ = β (B's exact stage) and R0 is the entry frame, `R0.Y = Y_* > v`. -/
theorem top_lt_Z {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (βγ : fr.cB.stage ≤ γ.val) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (hY : v < (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) :
    (fr.cA.stage + Zw) / 2 < v + 2 * gapOf v := by
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  have m0 := gapOf_pos v
  have e01 : e = 0 ∨ e = 1 := by
    rcases Leaf_headlevel.column data hk he with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inr h
    · exact h
  have wd : Integration.width v n ≤ gapOf v :=
    div_le_self m0.le (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
  have w₀ : 0 ≤ Integration.width v n := div_nonneg m0.le (by positivity)
  have t4 : t0 v n D (e : ℚ) ≤ 4 * gapOf v := by
    unfold t0
    split_ifs
    · exact le_rfl
    · rcases e01 with h | h <;> rw [h] <;> push_cast <;> nlinarith
  have st := star_eq data hk fr he Zw
  have l0 := lam_nonneg fr
  have YZ : (fr.cA.stage + Zw) / 2 ≤ v + 2 * gapOf v := by linarith
  rcases YZ.lt_or_eq with lt | eqZ
  · exact lt
  exfalso
  have ρ0 : Zw = fr.B := by linarith
  have fβ : IsFusible fr.cB.stage := by rw [← fr.cB.run]; exact fus_sj fr.cB.limit.1 _
  have β1 : 1 ≤ fr.cB.stage := by
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    linarith [WalkAdapter.core_one fr.cB]
  have γβ : γ.val = fr.cB.stage := by
    by_contra ne
    have lt : fr.cB.stage < γ.val := lt_of_le_of_ne βγ (Ne.symm ne)
    have ex := (fr.cB.exact_stage ⟨fr.cB.stage, fβ, β1⟩).mpr rfl
    have Sγ : fr.cB.stage + gapOf fr.cB.stage ≤ γ.val := by
      by_contra h
      exact absurd (Leaf_abovev2.below_succ fβ γ.2.1 (not_le.mp h)) (not_le.mpr lt)
    have wγ : OrderedOmegaDerivative γ fr.B := by rw [← ρ0]; exact pr0.2.1.2.1
    exact ex.2 (wγ.mono Sγ)
  have bEq : R0.b = γ := Subtype.ext (hβ.trans γβ.symm)
  have f1 := R0.proj.2.1
  rw [bEq, hα] at f1
  have NZ : R0.N = Zw := S3Project.First.unique f1 pr0.2.1
  have RY : R0.Y = (fr.cA.stage + Zw) / 2 := by
    show (R0.a + R0.N) / 2 = _
    rw [hα, NZ]
  linarith

/-- **AboveV.align without input** ("If `Y_* > v` and γ > β... the image is a successor on
`G_{k−s₀}`"). If α were a limit, `Y_*` would be a limit (descent and rank addition) strictly
inside `(v, Z v)` (`top_lt_Z`), impossible (no limit inside the run). So α is a successor: `h(α) ≤ k`
(α on its clock grid), and `h(T^{s₀} α) = h(α) − s₀` (`iterate_height`). -/
theorem align_above {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (βγ : fr.cB.stage ≤ γ.val) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (hY : v < (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) :
    EnxLimit.Grid (T^[s0] fr.cA.stage) (k - s0) := by
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have ZP : Zw ≤ P := ZB.trans (Bv.trans data.cut)
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have α1 : 1 ≤ fr.cA.stage := by
    have := S3Core.sj_ge fr.cA.core fr.cA.j
    rw [fr.cA.run] at this
    linarith [WalkAdapter.core_one fr.cA]
  have tZ := top_lt_Z data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB hY hv
  have sα : IsSucc fr.cA.stage := by
    by_contra ns
    have la : Limit fr.cA.stage := ⟨fα, by linarith, ns⟩
    have r1 := S3Link.midpoint_rank (m := 1) (k := 0) data.ih fα pr0 ZP
      (Limit.hasLeftRank (S3Link.limit_descent data.ih fα pr0 ZP la)) γ.2.1
    have lY : Limit ((fr.cA.stage + Zw) / 2) := S3Core.limit_of_rank_one r1
    exact absurd (Leaf_abovev2.limit_le_v data.fv lY.1 lY.2.1 lY.2.2 tZ) (not_le.mpr hY)
  obtain ⟨gα0, -⟩ := stage_grid fr.cA
  have gαk : EnxLimit.Grid fr.cA.stage k := gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
  have hαk : hmax fr.cA.stage ≤ k := by
    obtain ⟨p, fp, ep⟩ := sα
    by_contra h
    have c := succ_choice fp k (by rw [← ep]; omega)
    rw [← ep] at c
    exact c gαk
  obtain ⟨fx, -, hh⟩ := Leaf_smalledge.iterate_height data.ih fα (by linarith) s0
    (fun i hi => by linarith [pr0.1.2 i hi, γ.2.2])
  exact Splits.gridF fx (by omega)

end Low

/-! ### The next edge with the gap (`E − x ≥ b_{h(x)}`, so `L − W' ≥ b_{h(c)+1}`)

`Leaf_smalledge.next_edge_gap` with its two conclusions stated at the strength its proof already
derives: E on grid `h(x)` (not only `h(W_x)+1+n`) and the gap `b_{h(a)+1}` (not only `b_{h(W)+1+n}`).
The proof is next_edge_gap's, unchanged except the last estimate (`h(x) + s = h(a)`). This is what the
delicate case `h(W) = M` needs ("This stronger gap matters at h(W) = M"). -/

section Edge
open Leaf_smalledge
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift)
open S3Project (Projection Lag First)
open S3Amplify (up MarkLift BottomPrice)
open Theorem6 (bit bit_pos bit_le)

theorem next_edge_gap_strong {P : ℚ} (ih : IH P) {b b' : OmegaBase} {a N N₁ : ℚ} {s s₁ : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (aP : a + 1 ≤ P)
    (pr₁ : Projection b' a s₁ N₁) (lt : s < s₁) :
    ∃ E, BottomPrice E ∧ T^[s] a < E ∧ E ≤ (T^[s] a + b.val + 1)/2 ∧
      EnxLimit.Grid E (hmax (T^[s] a)) ∧
      (a + N₁)/2 + bit (hmax a + 1) ≤ up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s E := by
  set x := T^[s] a with hx
  have fx : IsFusible x := pr.2.2.1
  have b'1 : (1:ℚ) ≤ b'.val := b'.2.2
  have bx : b'.val + 1 ≤ x := pr₁.1.2 s lt
  have x1 : 1 ≤ x := by linarith
  have iv := strip_spec x1
  set z := base x with hz
  set i := idx x with hi'
  have fz : IsFusible z := iv.1
  have lo : Theorem6.edge z i ≤ x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x < Theorem6.edge z (i+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  have z1 : 1 ≤ z := (base_spec x1).2.2 1 R2.one_fus (by linarith)
  have b'z : b'.val ≤ z := (base_spec x1).2.2 b'.val b'.2.1 (by linarith)
  have z1x : z + 1 ≤ x := by
    have := (Theorem6.edge_strict z).monotone (Nat.zero_le i)
    rw [Theorem6.edge_zero] at this
    linarith
  have zb : z < b.val := by linarith [pr.1.1]
  have Sb : z + gapOf z ≤ b.val := by
    by_contra! h
    exact (succ_eq fz).2 b.val b.2.1 ⟨zb, h⟩
  have key : (Theorem6.edge z i + (z + gapOf z) + 1)/2 = Theorem6.edge z (i+1) := by
    show (z + gapOf z + 1 - gapOf z / 2^i + (z + gapOf z) + 1)/2 =
      z + gapOf z + 1 - gapOf z / 2^(i+1)
    ring
  -- heights: h(Y') ≥ h(x)+1 and h(x) ≥ h(z)+i+2 (as in S3Link.next_edge)
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax b.2.1) (S3Link.leg pr)
  have hY' := le_hmax tree
  have xa : x ≤ a :=
    (iterate_height ih fa (by linarith) s (fun i hi => by linarith [pr.1.2 i hi, b.2.2])).2.1
  have xP : x < P := by linarith
  have good := ih x fx xP z _ i iv
  have Tx : T x = ref x z i := StrictCharts.half_open fz lo hi
  have Tlow : z + 1 - bit (hmax z + 1 + i) ≤ T x := by
    have h1 := S3Link.T_bottom fz i
    rw [(StrictCharts.lower_endpoint fz i).1] at h1
    have h2 := StrictCharts.affine z (Theorem6.edge z i) (x - Theorem6.edge z i) i
    rw [show Theorem6.edge z i + (x - Theorem6.edge z i) = x by ring, h1] at h2
    rw [Tx, h2]
    linarith
  have Tup : T x < z + 1 := by
    have h2 := StrictCharts.affine z x (Theorem6.edge z (i+1) - x) i
    rw [show x + (Theorem6.edge z (i+1) - x) = Theorem6.edge z (i+1) by ring,
      StrictCharts.affine_top] at h2
    rw [Tx]
    linarith
  have hT : hmax z + 1 + i ≤ hmax (T x) := by
    by_contra! small
    have fT : IsFusible (T x) := by rw [Tx]; exact good.1
    have gT : EnxLimit.Grid (T x) (hmax z + i) := Splits.gridF fT (by omega)
    have g1 : EnxLimit.Grid (z + 1) (hmax z + i) := gAdd (Splits.gridF fz (by omega)) (gOne _)
    have st := gStep gT g1 Tup
    have bl : bit (hmax z + 1 + i) < bit (hmax z + i) := Theorem6.bit_lt (by omega)
    linarith
  have hxz : hmax x = hmax (ref x z i) + 1 := good.2
  rw [← Tx] at hxz
  obtain ⟨_, _, _, gE⟩ := S3Link.edge_fusion fz z1 i
  set E := Theorem6.edge z (i+1) with hE
  have EY : E ≤ (x + b.val + 1)/2 := by linarith
  have EP : E ≤ P := by
    have := pr.1.1
    have := pr.2.2.2.1
    linarith
  -- E − x ≥ b_{h(x)}: both on grid h(x)
  have gEx : EnxLimit.Grid E (hmax x) := gUp gE (by omega)
  have gap0 : x + bit (hmax x) ≤ E := gStep (Splits.gridF fx le_rfl) gEx hi
  -- the local first witness of b' at x is at most E
  have wE : OrderedOmegaDerivative b' E := orderedOmegaDerivative_bottom b' (i+1) fz b'z
  obtain ⟨s₂, N₂, pr₂, N₂E⟩ := S3Project.projection ih b' fx (by linarith) hi EP wE
  have hs₂ : s₂ = s₁ - s := S3Project.Lag.unique pr₂.1 (lag_shift pr₁.1 lt.le)
  have e₂ : N₂ - x = (b'.val + 1 - T^[s₁] a) / 2^(s₁ - s) := by
    have := pr₂.2.2.2.2.1
    rw [hs₂, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le] at this
    exact this
  have e₁ : N₁ - a = (b'.val + 1 - T^[s₁] a) / 2^s₁ := pr₁.2.2.2.2.1
  have pos : (0:ℚ) < 2^s := by positivity
  have hN₁ : N₁ - a = (N₂ - x) / 2^s := by
    rw [e₁, e₂, div_div, ← pow_add, Nat.sub_add_cancel lt.le]
  have hN : N - a = (b.val + 1 - x) / 2^s := pr.2.2.2.2.1
  have hup : up ((a+N)/2) ((x + b.val + 1)/2) s E = a + (E - x) / 2^s := by
    show (a+N)/2 - ((x + b.val + 1)/2 - E) / 2^s = _
    rw [show N = a + (b.val + 1 - x) / 2^s by linarith]
    field_simp
    ring
  -- K ≥ h(x) + s + 1, so b_K ≤ b_{h(x)}/2^(s+1)
  have hY := pr.2.2.2.2.2.2.2
  have mx := le_max_left (hmax x) (hmax b.val)
  have hxx : hmax x = hmax (T^[s] a) := rfl
  have hxa : hmax x + s = hmax a :=
    (iterate_height ih fa (by linarith) s (fun i hi => by linarith [pr.1.2 i hi, b.2.2])).2.2
  have bK : bit (hmax a + 1) ≤ bit (hmax x) / 2^(s+1) := by
    rw [← S3Amplify.bit_add]
    exact bit_le (by omega)
  have d1 : (N₂ - x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have d2 : bit (hmax x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have split : (E - x) / 2^s = (E - x) / 2^(s+1) + (E - x) / 2^(s+1) := by
    rw [pow_succ]; field_simp; ring
  have mid : (a + N₁)/2 = a + (N₂ - x) / 2^(s+1) := by
    rw [show N₁ = a + (N₂ - x) / 2^s by linarith, pow_succ]
    field_simp
    ring
  refine ⟨E, S3Link.positive_edge_price ih fz z1 i EP (Translate.translate_price fz z1),
    hi, EY, gEx, ?_⟩
  rw [hup, mid]
  linarith

end Edge


section Low2
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag

/-- **The lowering from an entry at or below v** (`Leaf_lowering.lowerOut_exists`, its `E.Y ≤ v` branches,
for any entry-lemma witness; no `AboveV`). -/
theorem lowerOut_low {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (γ : OmegaBase) (s0 : ℕ) (E : VFrame) (βγ : fr.cB.stage ≤ γ.val)
    (sm : s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1) (Ea : E.a = fr.cA.stage) (Eb : E.b = γ)
    (Es : E.s = s0) (gE : EnxLimit.Grid E.Y (k + 1)) (sle : s0 ≤ R0.s)
    {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (Zw : ℚ)
    (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (EY : E.Y = (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) (ev : E.Y ≤ v ∨ s0 = R0.s) :
    Nonempty (LowerOut fr n R0) := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  rcases le_or_gt E.Y v with ev | above
  swap
  · -- fixed lag above v: R0 is on grid k+1 and is the entry (lowering's third branch, align proved)
    have eq : s0 = R0.s := ev.resolve_left (not_le.mpr above)
    have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
    have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
    obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
    have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
    have gx := align_above data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB (by rw [← EY]; exact above) hv
    obtain ⟨gα0, -⟩ := stage_grid fr.cA
    have gα : EnxLimit.Grid fr.cA.stage (k + 1) :=
      gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
    have gβk : EnxLimit.Grid R0.b.val (k - s0) := gUp gβ' (by omega)
    have gd := Leaf_smalledge.grid_div (gSub (gAdd gβk (gOne _)) gx) (s0 + 1)
    rw [show k - s0 + (s0 + 1) = k + 1 by omega] at gd
    have gR : EnxLimit.Grid R0.Y (k + 1) := by
      rw [disp_formula R0, hα, ← eq]
      exact gAdd gα gd
    exact ⟨⟨R0, k + 1, hv, gR, kM, M v n, 0, .nil _ _ _,
      fixed_floor (by rw [← eq]; exact sm), le_rfl⟩⟩
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  obtain ⟨-, -, Av, -⟩ := Leaf_headrow.frame_le data hk fr
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
  have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
  have bγ : R0.b.val ≤ E.b.val := by rw [hβ, Eb]; exact βγ
  have haE : R0.a = E.a := hα.trans Ea.symm
  have h0E : LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E (M v n) :=
    fixed_floor (by rw [Es]; exact sm)
  rcases sle.eq_or_lt with eq | lt
  · have sg : Seg E.Y (M v n) R0.Y (M v n) 0 :=
      fixed_seg haE (by rw [Es]; exact eq.symm) bγ gβ' (by rw [Es]; omega)
    exact ⟨⟨E, k + 1, ev, gE, kM, M v n, 0 + 0,
      .jump sg (fixed_floor (by rw [← eq]; exact sm)) (.nil _ _ _), h0E, le_rfl⟩⟩
  · have sg := rise_seg (p := M v n) data.ih (f := E) (g := R0) (by rw [Ea]; exact fα)
      (by rw [Ea]; exact αP) haE (by rw [Es]; exact lt) gβ' (by rw [Es]; omega)
    refine ⟨⟨E, k + 1, ev, gE, kM, M v n - E.s + 4 + R0.s, 0 + 0, .jump sg ?_ (.nil _ _ _),
      h0E, by rw [Es]; omega⟩⟩
    unfold LagFloor; left; rw [Es]; omega

/-- **The rise from an entry above v** (first case; "independent attack"): the next edge E at
`x = T^{s₀} α` (`next_edge_gap_strong`), its lift L (a limit with its departure price, `MarkLift.bottom` at
grid M), `L ≤ W = Y_* < Z v` so `L ≤ v`, and `W' + b_M ≤ L`; `gap_bottom_walk` from `𝒞(v, n)`. The landing
precision q satisfies `q + s₀ ≥ 2M + 2` and pays the new lag: `s(α, β) + m_B ≤ q`. -/
theorem rise_above {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (βγ : fr.cB.stage ≤ γ.val) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (sm : s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1)
    (gW : EnxLimit.Grid ((fr.cA.stage + Zw) / 2) (k + 1))
    (hY : v < (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) (lt : s0 < R0.s) :
    ∃ q c, Reach v n R0.Y q c ∧ 2 * M v n + 2 ≤ q + s0 ∧
      R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ q := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hMd : M v n = hmax v + 1 + n := rfl
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have ZP : Zw ≤ P := ZB.trans (Bv.trans data.cut)
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have v0 : 0 < v := by linarith [data.band]
  have tZ := top_lt_Z data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB hY hv
  have fW : IsFusible ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.1
  have hWM : hmax ((fr.cA.stage + Zw) / 2) ≤ M v n :=
    Leaf_abovev2.window_hmax data.fv v0 fW hY tZ.le (gUp gW kM) (by omega)
  have pr₁ : S3Project.Projection R0.b fr.cA.stage R0.s R0.N := by rw [← hα]; exact R0.proj
  obtain ⟨E, bp, xE, EY, gEx, gap⟩ := next_edge_gap_strong data.ih fα pr0 ZP αP pr₁ lt
  have Lm := S3Link.markLift data.ih fα pr0 ZP
  have top := Lm.top
  have deep := Lm.deep
  have gE : EnxLimit.Grid E (M v n - s0) := gUp gEx (by omega)
  obtain ⟨lL, gL, price⟩ := Lm.bottom bp xE EY (by omega) gE
  rw [show M v n - s0 + s0 = M v n by omega] at gL price
  have LW := S3Amplify.up_le (s := s0) (Y := (fr.cA.stage + Zw) / 2) EY
  have Lv := Leaf_abovev2.limit_le_v data.fv lL.1 lL.2.1 lL.2.2 (lt_of_le_of_lt LW tZ)
  obtain ⟨gb, -⟩ := stage_grid fr.cB
  have gb' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
    rw [R0b.trans fr.cB.run]; exact gb
  have gy := Leaf_smalledge.new_mid_grid data.ih fα (by linarith) pr₁ gb'
  have hαW : hmax fr.cA.stage + 1 ≤ hmax ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.2.1
  have sα := Leaf_smalledge.lag_le_height data.ih fα (by linarith) pr₁.1
  have cB := Leaf_rowcases.clock_le k fr.cB.p fr.cB.i
  have fit : max (hmax fr.cA.stage + 1) (R0.s + 1 + (S3Core.clock k fr.cB.p fr.cB.i - 1)) + s0 ≤
      2 * (hmax v + 1 + n) + 2 := by
    rcases le_total (hmax fr.cA.stage + 1)
      (R0.s + 1 + (S3Core.clock k fr.cB.p fr.cB.i - 1)) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have bM : bit (M v n) ≤ bit (hmax fr.cA.stage + 1) := Theorem6.bit_le (by omega)
  have RY : R0.Y = (fr.cA.stage + R0.N) / 2 := by
    show (R0.a + R0.N) / 2 = _
    rw [hα]
  have fy : IsFusible ((fr.cA.stage + R0.N) / 2) := by rw [← RY]; exact R0.fusY
  have y1 : 1 < (fr.cA.stage + R0.N) / 2 := by rw [← RY]; exact R0.one_lt
  obtain ⟨d, m, tr, pp⟩ := Leaf_smalledge.gap_bottom_walk data.fv n lL
    (fun p hp hp' => price p hp hp') gL Lv (by omega) fy gy fit (by linarith)
  refine ⟨hmax ((fr.cA.stage + R0.N) / 2) + 1 + m, d, ?_, by omega, by omega⟩
  rw [RY]
  exact ⟨d, m, tr.lower (by linarith), le_rfl, le_rfl⟩

/-- **Reach and rows from field 1 and topLag at `e ≤ 0`** (`Leaves15.below_rows` without field 5). -/
theorem trace_of_field1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (e0 : e ≤ 0) (f1 : Field1 fr n)
    (tl : ∀ {G : ℕ → VFrame}, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
      (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
      fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  by_cases hc : f1.R0.b.val ≤ fr.cA.core
  · let q : Leaves14.Col33Q fr n :=
      ⟨f1, G, hGa, hGb, tl hGa hGb, PSum.inl (order1_larger data hk fr f1 hc)⟩
    exact col33U_rows data hk fr
      (⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q), Or.inl e0⟩ : Col33U fr n D e)
  · have cr : fr.cA.core < f1.R0.b.val := not_le.mp hc
    let q : Leaves14.Col33Q fr n :=
      ⟨f1, G, hGa, hGb, tl hGa hGb, PSum.inl (order1_cross data fr f1 cr)⟩
    exact col33U_rows data hk fr
      (⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q), Or.inl e0⟩ : Col33U fr n D e)

/-- **Field 1 from a reach of R0 from v** ('s packing at R0): x = v, g = M, E = R0, the Chain of the
actual trace, nil lowering; topLag from the lag floor `s(α, β) + m_B ≤ q`. -/
theorem trace_of_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (e0 : e ≤ 0) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    {q c : ℕ} (re : Reach v n R0.Y q c) (hq : M v n ≤ q)
    (fl : R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ q) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach data.fv (by linarith [data.band]) R0.fusY
    R0.one_lt.le re
  let f1 : Field1 fr n :=
    { x := v, g := M v n, E := R0, p0 := K', d0 := d', fx := data.fv,
      x1 := by linarith [data.band], xv := le_rfl,
      gx := Splits.gridF data.fv (by unfold M; omega), gM := le_rfl, chain := ch,
      R0 := R0, R0a := R0a, R0b := R0b, q1 := K', c1 := d', lower := JWalk.nil _ _ _,
      hq1 := hq.trans qK }
  exact trace_of_field1 data hk fr e0 f1 (fun hGa hGb =>
    col33T_topLag hk fr R0a R0b (hq.trans qK) (LWalk.nil R0 K' d') (Or.inl (by omega)) hGa hGb)

/-- **The closed case**: carry at most zero and the top `R0 = (α, β)` at or below v. -/
def LowCase {r : ℚ} {n D l : ℕ} (_data : Integration.Local P v X V r n D l H) (fr : Frame P v X V H k)
    (e : ℤ) : Prop :=
  e ≤ 0 ∧ ∃ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j ∧ R0.b.val = Splits.sj fr.cB.core fr.cB.j ∧ R0.Y ≤ v

/-- **TraceRows in the closed case** (no input): the entry lemma's witness (`entry_frame`), then the lowering by its
four branches (entry at or below v: lowering's own; above v at fixed lag: `align_above`; above v with a
lag rise: `rise_above`), then `trace_of_field1`. -/
theorem trace_lowCase {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (lc : LowCase data fr e) : ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  obtain ⟨e0, R0, R0a, R0b, hv⟩ := lc
  obtain ⟨γ, Zw, s0, E, βγ, -, pr0, ZB, -, sm, Ea, Eb, Es, EY, gE, -, sle⟩ :=
    entry_frame data hk fr R0 R0a R0b
  by_cases easy : E.Y ≤ v ∨ s0 = R0.s
  · obtain ⟨o⟩ := lowerOut_low data hk fr R0 R0a R0b γ s0 E βγ sm Ea Eb Es gE sle he Zw pr0 ZB EY
      hv easy
    exact trace_of_field1 data hk fr e0 (o.field1 R0a R0b) (o.topLag hk R0a R0b)
  · push_neg at easy
    obtain ⟨above, ne⟩ := easy
    have hY : v < (fr.cA.stage + Zw) / 2 := by rw [← EY]; exact above
    obtain ⟨q, c, re, hq, fl⟩ := rise_above data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB sm
      (by rw [← EY]; exact gE) hY hv (lt_of_le_of_ne sle ne)
    have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
    exact trace_of_reach data hk fr e0 R0 R0a R0b re (by omega) fl

end Low2

/-- **`TraceRowsRest`**: `TraceRows` asked only outside the closed case, that is at carry one or with the
top `R0 = (α, β)` above v. Strictly weaker than `TraceRows`. -/
def TraceRowsRest : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → ¬ LowCase data fr e →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

theorem traceRows_of_rest (h : TraceRowsRest) : TraceRows := by
  intro P v X V r n D l H data k hk fr e he hY
  by_cases lc : LowCase data fr e
  · exact trace_lowCase data hk fr he lc
  · exact h data hk fr e he hY lc

/-! ## 4. Column walk factored through RowCasesH (Leaves15.walk_leaves15 with `rowCasesH_of_in hin` replaced) -/

theorem walk_of_rowCases (hrc : RowCasesH) : Leaf_exithead.WalkH := by
  have split : Leaf_limitsplit.LimitCellSplit := Leaf_changedwitness.limitCellSplit
  have land : Leaf_jointmove.JointLanding := Leaf_jointtrace.jointLanding
    (Leaf_limittrace.smallerFirst_split Leaf_changedwitness.fixedTrace
      (Leaf_resetsplit.resetSplit Leaf_largerwitness.resetGain))
    Leaf_jointsmall.pairAmp Leaf_jointsmall.witness Leaf_jointsmall.noRun
    Leaf_jointsmall.shortRun Leaf_rectremoval.threeShifts
  have one : Leaf_jointmove.OneMoveAt := Leaves5.oneMoveAt (Leaves7.oneLimitAt_of_split split)
  have col : Leaf_exithead.ColumnWalkH := Leaf_exithead.columnWalkH_leaves
    (Leaf_initialwalk.initialWalk
      (headWalk_of_jalign Leaf_headlaggeo.headRow (jAlignRows_of_H hrc)))
    Leaf_limitmove.succStage (Leaf_limitmove.limitMove (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.oneMove_of_at one) (Leaf_jointmove.jointMove land)
    (Leaf_limitmove.headLimit (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.headDouble one (Leaf_jointmove.jointMoveAt land))
  intro P v X V r n D l H data
  exact Leaf_exithead.walk_provedH col data

theorem walk_of_trace (h : TraceRows) : Leaf_exithead.WalkH := walk_of_rowCases (rowCasesH_of_trace h)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves16

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.chain_of_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.chain_of_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.plan_of_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.rowCasesH_of_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.walk_of_rowCases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.walk_of_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.traceRows_of_rowCasesH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.traceRows_of_headIn
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.top_lt_Z
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.align_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.next_edge_gap_strong
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.lowerOut_low
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.rise_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.trace_of_field1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.trace_of_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.trace_lowCase
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves16.traceRows_of_rest
