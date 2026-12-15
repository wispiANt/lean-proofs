-- CarryBelow at k + 1 = M on the constructed walk.
module

public import Fusible.Leaves20

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves21
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15 Leaves16 Leaves17 Leaves18 Leaves19 Leaves20
noncomputable section

/-! ## 1. The actual joined visit, and the cases that need nothing more

`base_reach` is the visit of the frame that `rows_e1_of_field1` builds from field 1 (both orders, the
resets of `LeafResetReach`), read through `col33T_facts`: its count keeps field 1's own `c1` (`col33C_of_Q`
copies `q.f1.c1`), and both base margins are nonnegative. With at least one positive run outside the
premises of `GeoIn.twoCore`, every field of `GeoIn` is vacuous (`geoIn_off`). -/

section Base
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_entry

/-- **The joined visit from field 1**: a reach of the frame at K with count at least
`c1 + j_B + j_A`, `K ≥ M + j_B` (order 1) and `K ≥ s + m_B + j_A` (order 2). -/
theorem base_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (f1 : Field1 fr n)
    (tl : ∀ {G : ℕ → VFrame}, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
      (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
      fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ M v n + fr.cB.j ≤ K ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j ≤ K ∧ f1.c1 + fr.cB.j + fr.cA.j ≤ d := by
  classical
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have key : ∀ ord : PSum (Leaves14.Order1 fr n) (f1.R0.b.val ≤ fr.cA.core),
      ∃ K d : ℕ, Reach v n fr.Y K d ∧ M v n + fr.cB.j ≤ K ∧
        fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j ≤ K ∧ f1.c1 + fr.cB.j + fr.cA.j ≤ d := by
    intro ord
    let q : Leaves14.Col33Q fr n := ⟨f1, G, hGa, hGb, tl hGa hGb, ord⟩
    let T := col33T_of_C data hk fr (Leaves14.col33C_of_Q data hk fr q)
    obtain ⟨re, p1, a2, -, lag, o1⟩ := col33T_facts data hk fr T
    have hK1 : k1 T ≤ jointK T := le_max_left _ _
    have hK2 : k2 T ≤ jointK T := le_max_right _ _
    have hc : T.c1 = f1.c1 := rfl
    exact ⟨jointK T, T.c1 + fr.cB.j + fr.cA.j, re, by omega, by omega, by omega⟩
  by_cases hc : f1.R0.b.val ≤ fr.cA.core
  · exact key (PSum.inr hc)
  · exact key (PSum.inl (order1_cross data fr f1 (not_le.mp hc)))

/-- **`GeoIn` off both families**: some run is positive, and the premises of `twoCore` fail. -/
theorem geoIn_off {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0)
    (h0 : ¬ (fr.cA.j = 0 ∧ fr.cB.j = 0))
    (h2 : ¬ (1 ≤ fr.cA.j ∧ fr.cA.j ≤ fr.cB.j ∧ S3Core.clock k fr.cA.p fr.cA.i = M v n ∧
      ¬ HasLeftRank 2 fr.cA.core ∧ ¬ HasLeftRank 2 fr.cB.core)) :
    GeoIn data hk fr c :=
  ⟨fun a b c' d e => absurd ⟨a, b, c', d, e⟩ h2, fun a b _ => absurd ⟨a, b⟩ h0,
    fun a b _ => absurd ⟨a, b⟩ h0, fun a b _ => absurd ⟨a, b⟩ h0⟩

end Base

/-! ## 2. The two families, as exact residual types

* `TwoBelow` (`Y_* ≤ v`): under the premises of `GeoIn.twoCore`, one more reach of the frame
  with (C). Joined with `base_reach` it gives the rows (`rows_of_bounds`).
* `NoRunsBelow`: `j_A = j_B = 0`, the reach and rows of the frame. -/

/-- **(C) below v** (with both runs, `Y_* ≤ v`). -/
def TwoBelow : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (_data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → k + 1 = M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → R0.Y ≤ v →
    1 ≤ fr.cA.j → fr.cA.j ≤ fr.cB.j → S3Core.clock k fr.cA.p fr.cA.i = M v n →
    ¬ HasLeftRank 2 fr.cA.core → ¬ HasLeftRank 2 fr.cB.core →
    ∃ K c : ℕ, Reach v n fr.Y K c ∧ (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K)

/-- **No runs at carry one off the bottom**. -/
def NoRunsBelow : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (_data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → k + 1 = M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → R0.Y ≤ v →
    fr.cA.j = 0 → fr.cB.j = 0 →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **`CarryBelow` from the two families**: the bottom column as in `carryBelow_of_top`; off it, no runs
by `NoRunsBelow`, the twoCore premises by `TwoBelow` joined with `base_reach`, and every other case by
`rows_e1_of_field1` with the vacuous `geoIn_off`. -/
theorem carryBelow_of_parts (h2 : TwoBelow) (h0 : NoRunsBelow) : CarryBelow := by
  intro P v X V r n D l H data k hk fr e he hY e1 R0 R0a R0b hv
  obtain ⟨f1, f1R, tl, lag1⟩ := field1_below data hk fr he R0 R0a R0b hv
  rcases Leaf_headlevel.column data hk he with ⟨kM2, hD, -⟩ | ⟨kM1, -, -⟩
  · refine rows_e1_of_field1 data hk fr e1 f1 tl (fun c cR cq => ?_)
    refine geoIn_bottom data hk fr kM2 hD c (fun _ jb => ?_)
    have s := top_s_of_j0 data hk fr R0 R0a R0b jb
    have := lag1 kM2
    rw [cq]
    omega
  by_cases n0 : fr.cA.j = 0 ∧ fr.cB.j = 0
  · exact h0 data hk fr e he hY e1 kM1 R0 R0a R0b hv n0.1 n0.2
  by_cases t2 : 1 ≤ fr.cA.j ∧ fr.cA.j ≤ fr.cB.j ∧ S3Core.clock k fr.cA.p fr.cA.i = M v n ∧
      ¬ HasLeftRank 2 fr.cA.core ∧ ¬ HasLeftRank 2 fr.cB.core
  · obtain ⟨ja, jab, mA, ra, rb⟩ := t2
    obtain ⟨K3, c3, r3, hC⟩ := h2 data hk fr e he hY e1 kM1 R0 R0a R0b hv ja jab mA ra rb
    obtain ⟨K, d, re, hM, hB, hd⟩ := base_reach data hk fr f1 tl
    have j := reach_join (toV fr).fusY re r3
    have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
    have m1 := le_max_left K K3
    have m2 := le_max_right K K3
    have m3 := le_max_left d c3
    refine ⟨_, _, j, rows_of_bounds fr e1 kM1 ?_ ?_ ?_ (fun r => absurd r ra)
      (fun r => absurd r rb) ?_⟩
    · omega
    · omega
    · rcases hC with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · omega
  · exact rows_e1_of_field1 data hk fr e1 f1 tl (fun c _ _ => geoIn_off data hk fr c n0 t2)

/-! ## 3. Both runs below v (`Y_* ≤ v`)

Anchor the top `R0 = (α, β)` at the **actual** precision Q of field 1's reach (`reach_actual`): R0 lies on
grid Q, and so do the corners U (order 1's, `(a + N)/2`) and `V′ = (α, b)` at a fixed lag (`half_grid`,
`fixed_grid`, `cross_L_grid`). Order 2 runs from R0 at Q (`srun_reach`). Then:
* slack `s(α,β) + m_B + 1 ≤ Q` or a lag change `s(α,β) < s` (Δ > 0): order 2 alone gives the B margin
  (`srun_lag_rise`);
* otherwise `Q = s + m_B` with one lag. A limit top departs onto U (`gain_seg_p`), then order 1's second run:
  `K ≥ Q + 1 + j_B`. A successor top has `U ≠ V′`, since equal corners make the top a limit
  (`top_rank_of_corners`, the parity argument of Leaves19 without its last step at `Sv`). `U < V′`: depart V′
  onto U, then order 1. `V′ < U`: visit U from R0 (`visit_seg`), depart it onto V′, then order 2. -/

section Two
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2
open Leaf_legcross (pairY pairY_fus pairY_stepL xsj_lt proj_low frame_cross_low)

/-- **A grid visit**: every occupied target `z ∈ [1, y]` on a grid at most p is visited from any
cell over y of precision at least p, with precision at least p. -/
theorem visit_seg {y z : ℚ} {p G : ℕ} (fy : IsFusible y) (fz : IsFusible z) (z1 : 1 ≤ z)
    (zy : z ≤ y) (gz : EnxLimit.Grid z G) (hG : G ≤ p) : Seg y p z p 0 := by
  intro n hn
  obtain ⟨d, m, tr, prec, -⟩ := grid_visit_trace fz fy (by linarith) zy n G gz (by omega)
  exact ⟨d, m, tr.lower (by linarith), Nat.zero_le _, by omega⟩

/-- **A reach at its actual precision**: the visited cell's precision, on whose grid the point lies. -/
theorem reach_actual {v y : ℚ} {n p d : ℕ} (fy : IsFusible y) (h : Reach v n y p d) :
    ∃ Q, p ≤ Q ∧ EnxLimit.Grid y Q ∧ Reach v n y Q d := by
  obtain ⟨d', m, t, hd, hp⟩ := h
  exact ⟨hmax y + 1 + m, hp, Splits.gridF fy (by omega), d', m, t, hd, le_rfl⟩

/-- **Equal corners at a fixed lag make the top a limit** (Leaves19 `topParity`
up to its use of `Sv`): `U = V′` forces `h(α) = s + h(β)`, and either `x = T^s α` is a limit
(`midpoint_rank`) or x and β are successors of one height whose fusion is a limit (`fuse_lb`), lifted to
the top (`rank_iff`). -/
theorem top_rank_of_corners {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) (hs : R0.s = fr.s)
    (hU : (fr.cA.core + R0.N) / 2 = yA fr fr.cA.j) : HasLeftRank 1 ((R0.a + R0.N) / 2) := by
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have fα : IsFusible R0.a := by rw [hα]; exact fr.cA.lag.1
  have αP : R0.a + 1 ≤ P := by rw [hα]; have := fr.cA.stage_le; linarith [data.cut]
  have NP : R0.N ≤ P := by
    have := Leaf_rowcases.vN_le R0; rw [hα] at this; linarith
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have VY : (G 0).Y = yA fr fr.cA.j := stage_Y data hk fr hGa hGb
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have dG := disp_formula (G 0)
  have Ga : (G 0).a = R0.a := (hGa 0 (Nat.zero_le _)).trans hα.symm
  have Gb : (G 0).b.val = fr.cB.core := by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]
  have Gs : (G 0).s = R0.s := foot.trans hs.symm
  rw [Ga, Gb, Gs] at dG
  have key : R0.a - fr.cA.core = (R0.b.val - fr.cB.core) / 2 ^ R0.s := by
    have hUV : (fr.cA.core + R0.N) / 2 = (G 0).Y := by rw [hU, VY]
    rw [dG] at hUV
    have e3' : (R0.b.val - fr.cB.core) / 2 ^ R0.s =
        (R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ R0.s - (fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ R0.s := by
      rw [div_sub_div_same]; congr 1; ring
    have e1' : (R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ (R0.s + 1) =
        ((R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ R0.s) / 2 := by rw [pow_succ, div_div]
    have e2' : (fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ (R0.s + 1) =
        ((fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ R0.s) / 2 := by rw [pow_succ, div_div]
    have dR := disp_formula R0
    have RY : R0.Y = (R0.a + R0.N) / 2 := rfl
    linarith
  have lhs : R0.a - fr.cA.core = bit (hmax fr.cA.core) - bit (hmax fr.cA.core + fr.cA.j) := by
    rw [R0a]; exact sj_sub_bits _ _
  have rhs : (R0.b.val - fr.cB.core) / 2 ^ R0.s =
      bit (R0.s + hmax fr.cB.core) - bit (R0.s + hmax fr.cB.core + fr.cB.j) := by
    rw [R0b, sj_sub_bits]
    simp only [bit, pow_add]
    field_simp
  have hE := bits_exact (by omega) (by omega) (lhs.symm.trans (key.trans rhs))
  have hαh : hmax R0.a = hmax fr.cA.core + fr.cA.j := by rw [R0a]; exact hmax_sj fa0 _
  have hβh : hmax R0.b.val = hmax fr.cB.core + fr.cB.j := by rw [R0b]; exact hmax_sj fb0 _
  have b1 : 1 ≤ R0.b.val := by
    rw [R0b]; linarith [S3Core.sj_ge fr.cB.core fr.cB.j, WalkAdapter.core_one fr.cB]
  obtain ⟨fx, -, hx⟩ := Leaf_smalledge.iterate_height data.ih fα (by linarith) R0.s
    (fun i hi => by have := R0.proj.1.2 i hi; linarith)
  have xb : R0.b.val ≤ T^[R0.s] R0.a := R0.proj.2.2.2.1
  have hxq : hmax (T^[R0.s] R0.a) = hmax R0.b.val := by omega
  by_cases sx : IsSucc (T^[R0.s] R0.a)
  · have sβ : IsSucc R0.b.val := by
      have h := Theorem6.run_point_succ' fb0 (fr.cB.j - 1)
      rw [show fr.cB.j - 1 + 1 = fr.cB.j by omega, ← R0b] at h
      exact h
    obtain ⟨m, hm⟩ : ∃ m, hmax R0.b.val = m + 1 := ⟨hmax R0.b.val - 1, by omega⟩
    have exactG : ∀ z : ℚ, IsFusible z → IsSucc z → hmax z = m + 1 →
        EnxLimit.Grid z (m + 1) ∧ ¬ EnxLimit.Grid z m := by
      intro z fz sz hz
      obtain ⟨p, fp, ep⟩ := sz
      refine ⟨Splits.gridF fz (by omega), fun g => ?_⟩
      have c := succ_choice fp m (by rw [← ep]; omega)
      rw [← ep] at c
      exact c g
    obtain ⟨gx, nx⟩ := exactG _ fx sx (hxq.trans hm)
    obtain ⟨gβ, nβ⟩ := exactG _ R0.b.2.1 sβ hm
    have gsum := odd_add_grid gx nx gβ nβ
    have gw : EnxLimit.Grid ((T^[R0.s] R0.a + R0.b.val + 1) / 2) (m + 1) :=
      plan_div_grid (gAdd gsum (gOne m)) 1
    have legx : |T^[R0.s] R0.a - R0.b.val| < 1 := S3Link.leg R0.proj
    obtain ⟨fw, hw, -⟩ := Splits.fuse_lb fx R0.b.2.1 legx rfl
    have nsw : ¬ IsSucc ((T^[R0.s] R0.a + R0.b.val + 1) / 2) := by
      intro sw
      obtain ⟨p, fp, ep⟩ := sw
      have c := succ_choice fp (m + 1) (by rw [← ep]; omega)
      rw [← ep] at c
      exact c gw
    have lw : Limit ((T^[R0.s] R0.a + R0.b.val + 1) / 2) := ⟨fw, by linarith, nsw⟩
    have lift := S3Link.strict_lift data.ih fα R0.proj NP
    exact (rank_iff lift data.ih (by linarith [R0.proj.2.1.1, NP]) 1).mpr (Limit.hasLeftRank lw)
  · have lx : Limit (T^[R0.s] R0.a) := ⟨fx, by linarith, sx⟩
    have r := S3Link.midpoint_rank (m := 1) (k := 0) data.ih fα R0.proj NP (Limit.hasLeftRank lx)
      R0.b.2.1
    simpa using r

/-- **(C) below v from order 1's corner** (`Y_* ≤ v`): U enters as data (value, occupancy,
not a successor, strictly below the top, on every grid of the top at least M, order 1's second run from
any reach of U, and the parity conclusion at equal corners). -/
theorem below_two_core {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (kM : k + 1 = M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hv : R0.Y ≤ v)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j)
    (U : ℚ) (fU : IsFusible U) (U1 : 1 ≤ U) (Uns : ¬ IsSucc U) (UR : U < R0.Y)
    (gU : ∀ g, M v n ≤ g → EnxLimit.Grid R0.Y g → EnxLimit.Grid U g)
    (ord1 : ∀ p c, Reach v n U p c → ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c')
    (par : R0.s = fr.s → U = yA fr fr.cA.j → HasLeftRank 1 ((R0.a + R0.N) / 2)) :
    ∃ K c : ℕ, Reach v n fr.Y K c ∧ (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K) := by
  classical
  have fv := data.fv
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have hB1 := runB_height fr jb
  have gM1 : 1 ≤ gMate fr := by rcases gMate_spec fr with h | ⟨h, -⟩ <;> omega
  have gL1 : 1 ≤ gLarger fr := by rcases gLarger_spec fr with h | ⟨h, -⟩ <;> omega
  -- field 1: the top at q1 ≥ M with its lag, anchored at its actual precision Q
  obtain ⟨f1, f1R, tl, -⟩ := field1_below data hk fr he R0 R0a R0b hv
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  have hq1 := f1.hq1
  have lagq : R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1 := by
    by_cases vN : v < fr.N
    · have t := top_lag_of_vN data hk fr hGa hGb vN
      rw [GR] at t
      omega
    · have t := tl hGa hGb (not_lt.mp vN)
      rwa [GR] at t
  have re0 : Reach v n R0.Y f1.q1 f1.c1 := by rw [← f1R]; exact field1_reach fv f1
  obtain ⟨Q, qQ, gR, reR⟩ := reach_actual R0.fusY re0
  -- order 2 from the top at Q, with its lag accounting
  have run2 := srun_reach data fr hGa hGb fα αP (Or.inl rfl) (by rw [GR]; exact reR)
  have psQ : Q ≤ posPrec fr.cB.j Q (updS fr G 0) 0 := srun_floor fr (G := G) hGb le_rfl 0
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have sR : R0.s ≤ fr.s := by
    have := lag_anti fr hGa hGb fr.cB.j 0 (by omega)
    rw [Nat.zero_add, GR] at this
    omega
  have rise := srun_lag_rise fr (G := G) (A := fr.cA.stage) (j := fr.cB.j)
    (mB := Q - R0.s) (q := Q) hGa hGb (by rw [GR]; omega) 0 (Nat.zero_le _)
  rw [foot, GR] at rise
  -- V′ = G 0, a limit (mate b)
  have VY : (G 0).Y = yA fr fr.cA.j := stage_Y data hk fr hGa hGb
  have Vns : ¬ IsSucc (G 0).Y := by
    have NP : (G 0).N ≤ P := by
      have := Leaf_rowcases.vN_le (G 0); rw [hGa 0 (Nat.zero_le _)] at this; linarith
    exact (S3Link.limit_midpoint data.ih (by rw [hGa 0 (Nat.zero_le _)]; exact fα) (G 0).proj NP
      (by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]; exact fr.cB.limit)).2.2
  -- order 2's second run from any reach of V′
  have yA0 : yA fr 0 = fr.Y := by
    obtain ⟨F, F0, hF⟩ := larger_frames data hk fr
    obtain ⟨Fa, -, FN⟩ := hF 0 (Nat.zero_le _)
    have h : (F 0).Y = yA fr 0 := by unfold VFrame.Y yA; rw [Fa, FN]
    rw [← h, F0, toV_Y]
  have ord2 : ∀ p c, Reach v n (yA fr fr.cA.j) p c →
      ∃ K, p + gLarger fr * fr.cA.j ≤ K ∧ Reach v n fr.Y K 0 := by
    intro p c rv
    have h := arun_reach2 data hk fr (gLarger_spec fr) rv 0 (Nat.zero_le _)
    have g := arun_gain2 data hk fr (le_refl p) (gLarger_spec fr) 0 (Nat.zero_le _)
    rw [yA0] at h
    exact ⟨_, by simpa using g, h⟩
  have rV : Reach v n (yA fr fr.cA.j) (posPrec fr.cB.j Q (updS fr G 0) 0) 0 := by
    rw [← VY]; exact run2 0 (Nat.zero_le _)
  -- order 1 from U at precision above Q: the A margin
  have viaU : ∀ p c, Q + 1 ≤ p → Reach v n U p c → ∃ K c : ℕ, Reach v n fr.Y K c ∧
      (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
        fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K) := by
    intro p c hp re
    obtain ⟨K, c', hK, rK⟩ := ord1 p c re
    refine ⟨K, c', rK, Or.inl ?_⟩
    have := Nat.le_mul_of_pos_left fr.cB.j gM1
    omega
  have gUQ : EnxLimit.Grid U Q := gU Q (by omega) gR
  by_cases slack : R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ Q ∨ R0.s < fr.s
  · obtain ⟨K, hK, rK⟩ := ord2 _ _ rV
    refine ⟨K, 0, rK, Or.inr ?_⟩
    have := Nat.le_mul_of_pos_left fr.cA.j gL1
    have h1 := rise.1
    rcases slack with h | h
    · omega
    · have h2 := rise.2 h
      omega
  have sl : Q ≤ R0.s + S3Core.clock k fr.cB.p fr.cB.i := by omega
  have hs : R0.s = fr.s := by omega
  by_cases sY : IsSucc R0.Y
  swap
  · -- a limit top departs onto U
    have sg := gain_seg_p R0.fusY (by linarith [R0.one_lt]) sY fU U1 UR gUQ le_rfl
    exact viaU _ _ le_rfl (reR.seg sg)
  have ne : U ≠ yA fr fr.cA.j := fun h => (S3Core.limit_of_rank_one (par hs h)).2.2 sY
  rcases lt_or_gt_of_ne ne with h | h
  · -- U < V′: depart V′ onto U, then order 1
    rw [← VY] at h
    have sg := gain_seg_p (G 0).fusY (by linarith [(G 0).one_lt]) Vns fU U1 h gUQ psQ
    exact viaU _ _ (by omega) ((run2 0 (Nat.zero_le _)).seg sg)
  · -- V′ < U: visit U from the top, depart it onto V′ (on grid Q at one lag), then order 2
    rw [← VY] at h
    have hsq : ∀ i < fr.cB.j, (G (i + 1)).s = (G i).s := by
      intro i hi
      have a1 := run_mono fr hGa hGb hi
      have a2 := lag_anti fr hGa hGb i 0 (by omega)
      have a3 := lag_anti fr hGa hGb (fr.cB.j - (i + 1)) (i + 1) (by omega)
      rw [show i + 1 + (fr.cB.j - (i + 1)) = fr.cB.j by omega, GR] at a3
      simp only [Nat.zero_add] at a2
      omega
    have hc : ∀ i < fr.cB.j, cutS fr G i ≤ Q := by
      intro i hi
      have a2 := lag_anti fr hGa hGb i 0 (by omega)
      simp only [Nat.zero_add] at a2
      unfold cutS
      omega
    have gV := fixed_grid fr hGa hGb hsq hc (by rw [GR]; exact gR) 0 (Nat.zero_le _)
    have sU := visit_seg R0.fusY fU U1 UR.le gUQ le_rfl
    have sg := gain_seg_p fU (by linarith) Uns (G 0).fusY (G 0).one_lt.le h gV le_rfl
    have rV' := (reR.seg sU).seg sg
    rw [VY] at rV'
    obtain ⟨K, hK, rK⟩ := ord2 _ _ rV'
    refine ⟨K, 0, rK, Or.inr ?_⟩
    have := Nat.le_mul_of_pos_left fr.cA.j gL1
    omega

/-- **No crossing** (`β ≤ a`): U is the mate frame `(a, β)`, at the top's witness. -/
theorem two_below_noncross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (kM : k + 1 = M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hv : R0.Y ≤ v)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) (hc : R0.b.val ≤ fr.cA.core) :
    ∃ K c : ℕ, Reach v n fr.Y K c ∧ (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K) := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have hA1 := runA_height fr ja
  have aP : fr.cA.core + 1 ≤ P := by
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  obtain ⟨L, hL⟩ := beta_frames data fr R0 R0a hc
  have hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i := fun i hi => (hL i hi).1
  have hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b := fun i hi => (hL i hi).2.1
  have hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N := fun i hi => (hL i hi).2.2
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← R0b]; exact hc
  obtain ⟨Hm, Hm0, hm⟩ := mate_frames data hk fr le_rfl crossB
  have hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core := fun i hi => (hm i hi).1
  have hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i := fun i hi => (hm i hi).2
  have L0e : L 0 = Hm fr.cB.j :=
    vframe_eq (by rw [hLa 0 (Nat.zero_le _), hHa _ le_rfl, Leaf_runarith.sj_zero])
      (by rw [hLb 0 (Nat.zero_le _), hHb _ le_rfl, R0b])
  have LY : ∀ t ≤ fr.cA.j, (L t).Y = (Splits.sj fr.cA.core t + R0.N) / 2 := fun t ht => by
    show ((L t).a + (L t).N) / 2 = _
    rw [hLa t ht, hLN t ht]
  have RY : R0.Y = (Splits.sj fr.cA.core fr.cA.j + R0.N) / 2 := by
    show (R0.a + R0.N) / 2 = _
    rw [R0a]
  have UY : (Hm fr.cB.j).Y = (Splits.sj fr.cA.core 0 + R0.N) / 2 := by
    rw [← L0e, LY 0 (Nat.zero_le _)]
  have gU : ∀ g, M v n ≤ g → EnxLimit.Grid R0.Y g → EnxLimit.Grid (Hm fr.cB.j).Y g := by
    intro g hg gR
    rw [UY]
    exact half_grid (a := fr.cA.core) (N := R0.N) (j := fr.cA.j) (g := g) (by omega)
      (by rw [← RY]; exact gR) 0 (Nat.zero_le _)
  have UR : (Hm fr.cB.j).Y < R0.Y := by
    rw [UY, RY]
    have := sj_lt_sj fa0 ja
    linarith
  have NPU : (Hm fr.cB.j).N ≤ P := by
    have h1 := Leaf_rowcases.vN_le (Hm fr.cB.j)
    rw [hHa _ le_rfl] at h1
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  have Uns : ¬ IsSucc (Hm fr.cB.j).Y :=
    smaller_not_succ data.ih (Hm fr.cB.j) (by rw [hHa _ le_rfl]; exact fr.cA.limit) NPU
  have gl : gMate fr = 0 ∨ (gMate fr = 1 ∧ Limit fr.cA.core) ∨
      (gMate fr = 2 ∧ HasLeftRank 2 fr.cA.core) := by
    rcases gMate_spec fr with h | h
    · exact Or.inr (Or.inl ⟨h, fr.cA.limit⟩)
    · exact Or.inr (Or.inr h)
  have ord1 : ∀ p c, Reach v n (Hm fr.cB.j).Y p c →
      ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c' := by
    intro p c re
    have h := srun_reach2 data fr (G := Hm) (A := fr.cA.core) (j := fr.cB.j) hHa hHb fa0 aP gl re 0
      (Nat.zero_le _)
    have g := srun_gain2 data fr hHa hHb (le_refl p) (gMate_spec fr) 0 (Nat.zero_le _)
    rw [Hm0, toV_Y] at h
    exact ⟨_, 0, by simpa using g, h⟩
  exact below_two_core data hk fr he kM R0 R0a R0b hv ja jb (Hm fr.cB.j).Y (Hm _).fusY
    (Hm _).one_lt.le Uns UR gU ord1
    (fun hs h => top_rank_of_corners data hk fr R0 R0a R0b ja jb hs
      (by rw [← h, UY, Leaf_runarith.sj_zero]))

/-- **The crossing** (`a < β`): U is `pairY a β`, order 1's second run is `cross_walk_gain`. -/
theorem two_below_cross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (kM : k + 1 = M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hv : R0.Y ≤ v)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) (cross : fr.cA.core < R0.b.val) :
    ∃ K c : ℕ, Reach v n fr.Y K c ∧ (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K) := by
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have crossB : fr.cA.core < Splits.sj fr.cB.core fr.cB.j := by rw [← R0b]; exact cross
  obtain ⟨-, ba, hY⟩ := frame_cross_low data fr crossB
  have aP : fr.cA.core + 1 ≤ P := by
    have h1 := fr.cA.stage_le
    have h2 := Leaf_headrow.core_le_stage fr.cA
    have h3 := data.cut
    linarith
  have lowR : R0.a < R0.b.val + 1 := by
    rw [R0a, R0b]; have := xsj_lt fr.cA.core fr.cA.j; linarith
  have NPR : R0.N ≤ P := by
    have h1 := Leaf_rowcases.vN_le R0
    rw [hα] at h1
    have h2 := fr.cA.stage_le
    linarith [data.cut]
  obtain ⟨-, βα, hR0⟩ := proj_low data.ih R0.proj NPR lowR
  have R0Y : R0.Y = pairY (Splits.sj fr.cA.core fr.cA.j) (Splits.sj fr.cB.core fr.cB.j) := by
    show (R0.a + R0.N) / 2 = _
    rw [hR0, R0a, R0b]
  have R0N : R0.N = Splits.sj fr.cB.core fr.cB.j + 1 := by
    have h : (R0.a + R0.N) / 2 = pairY R0.a R0.b.val := hR0
    unfold pairY at h
    rw [← R0b]
    linarith
  have hA1 := runA_height fr ja
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have gU : ∀ g, M v n ≤ g → EnxLimit.Grid R0.Y g →
      EnxLimit.Grid (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) g :=
    fun g hg gR => cross_L_grid (a := fr.cA.core) (j := fr.cA.j)
      (c := Splits.sj fr.cB.core fr.cB.j) (g := g) (by omega) (by rw [← R0Y]; exact gR) 0
      (Nat.zero_le _)
  have β1 := xsj_lt fr.cB.core fr.cB.j
  have legU : |Splits.sj fr.cB.core fr.cB.j - fr.cA.core| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have UP : (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 ≤ P := by linarith
  have lU := S3Core.limit_midpoint data.ih UP (InteriorPrefix.nil _) legU (fus_sj fb0 fr.cB.j)
    fr.cA.limit
  have eU : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) =
      (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 := by
    rw [Leaf_runarith.sj_zero]; unfold pairY; ring
  have fU : IsFusible (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) := by
    rw [eU]; exact lU.1
  have Uns : ¬ IsSucc (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) := by
    rw [eU]; exact lU.2.2
  have a1 := WalkAdapter.core_one fr.cA
  have U1 : 1 ≤ pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) := by
    rw [eU]; linarith
  have UR : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) < R0.Y := by
    rw [R0Y]
    have := sj_lt_sj fa0 ja
    unfold pairY
    linarith
  have ord1 : ∀ p c, Reach v n (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) p c →
      ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c' := by
    intro p c re
    obtain ⟨P1, hP1, c1, re1⟩ := cross_walk_gain (g := gMate fr) data.ih fr.cA.limit fb0 a1 ba
      crossB aP (gMate_spec fr) re
    rw [← hY] at re1
    exact ⟨P1, c1, hP1, re1⟩
  exact below_two_core data hk fr he kM R0 R0a R0b hv ja jb _ fU U1 Uns UR gU ord1
    (fun hs h => top_rank_of_corners data hk fr R0 R0a R0b ja jb hs (by rw [← h, eU, R0N]; ring))

/-- **`TwoBelow` holds** (below v). -/
theorem twoBelow : TwoBelow := by
  intro P v X V r n D l H data k hk fr e he _ _ kM R0 R0a R0b hv ja jab _ _ _
  have jb : 0 < fr.cB.j := by omega
  by_cases cr : fr.cA.core < R0.b.val
  · exact two_below_cross data hk fr he kM R0 R0a R0b hv ja jb cr
  · exact two_below_noncross data hk fr he kM R0 R0a R0b hv ja jb (not_lt.mp cr)

end Two

/-! ## 4. No runs, the top at the core of v (equality case)

`j_A = j_B = 0`, the frame `Y = (a + N)/2` is the limit y with `v = S^w y`, `w ≥ 1` (`Y ≠ v`). Put
`p = h(y)`, `R = b_p = 2 g_y`. The displacement identity gives `R ≤ λ + ρ < 2R` (`eq_disp`). The
projection of `Sa` keeps N and lands at `y + g_a/2`, a limit above y, so `h(a) + 2 ≤ p` (`sa_land`).
* `λ > 0` (`eq_lam`): `λ ≥ g_a/2` (`lam_edge`) puts the landing in `[y + R, y + 2R)`, so it is the run end
  `Z y`, which has no rank two: b is eligible. `m_A ≤ k` (`clock_lt_of_lam_pos`).
* `λ = 0` (`eq_rho`): `transport` on grid `p − 1` (`N = 2y − a`, `ρ < 2R`, `4ρ ≤ N − a`) gives B's
  interior prefix and image `b + 1 + 2^s ρ`, hence `s + m_B ≤ k` and `g_b/2 ≤ 2^s ρ` (as `fund_pos`);
  the projection of a at base `Sb` (or of `Sa` at base b when `a = b`, s = 0) lands at
  `y + g_b/2^{s+1} ∈ [y + R, y + 2R)`, so on `Z y`: a is eligible (as `eligible_a_pos`,
  `eligible_a_of_s_zero`). -/

section Eq
variable {P v X V r : ℚ} {n D l H : ℕ}
open Leaf_headwalk Leaf_headrow Leaf_headlevel Leaf_headparts Leaf_rhopos

/-- A power of two in `[2^{-p}, 2^{1-p})` is `2^{-p}`. -/
theorem bit_squeeze {e p : ℕ} (h1 : bit p ≤ bit e) (h2 : bit e < 2 * bit p) : bit e = bit p := by
  rcases lt_trichotomy e p with h | h | h
  · exfalso
    have b := Theorem6.bit_le (show e + 1 ≤ p by omega)
    rw [Theorem6.bit_succ] at b
    linarith
  · rw [h]
  · exfalso
    have := Theorem6.bit_lt h
    linarith

/-- **`R ≤ λ + ρ < 2R` at the core of v** (`λ + ρ = 2R − 2m`, `w ≥ 1`). -/
theorem eq_disp (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (kM : k + 1 = M v n) (jA : fr.cA.j = 0) {w : ℕ} (hw : Splits.sj fr.Y w = v) (w₁ : 1 ≤ w) :
    (fr.A - 1 - fr.cA.stage) + (fr.B - fr.N) < 2 * bit (hmax fr.Y) ∧
      bit (hmax fr.Y) ≤ (fr.A - 1 - fr.cA.stage) + (fr.B - fr.N) := by
  have nb : D + 2 ≠ M v n := by
    rcases column data hk he with ⟨k2, -, -⟩ | ⟨-, nb, -⟩
    · omega
    · exact nb
  have h := star_eq data hk fr he fr.N
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  unfold t0 at h
  rw [if_neg nb, e1, αa] at h
  push_cast at h
  have z : (2 : ℚ) * (1 - 1) * Integration.width v n = 0 := by ring
  have y : (fr.cA.core + fr.N) / 2 = fr.Y := rfl
  have fy : IsFusible fr.Y := (toV fr).fusY
  have hs := sj_sub_bits fr.Y w
  rw [hw] at hs
  have hv : hmax v = hmax fr.Y + w := by have := hmax_sj fy w; rwa [hw] at this
  have gv : gapOf v = bit (hmax fr.Y + w + 1) := by rw [gap_bit, hv]
  have b1 : bit (hmax fr.Y + w + 1) = bit (hmax fr.Y + w) / 2 := Theorem6.bit_succ _
  have b2 : bit (hmax fr.Y + w) ≤ bit (hmax fr.Y + 1) := Theorem6.bit_le (by omega)
  have b3 : bit (hmax fr.Y + 1) = bit (hmax fr.Y) / 2 := Theorem6.bit_succ _
  have bp := Theorem6.bit_pos (hmax fr.Y + w)
  have bp0 := Theorem6.bit_pos (hmax fr.Y)
  rw [y] at h
  rw [αa]
  constructor <;> linarith

/-- **The projection of `Sa` at no runs** (A side): it keeps the first point N and lands at
`Y + g_a/2`, a limit (mate b), of rank two if b has rank two. -/
theorem sa_land (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) :
    fr.cA.core + 2 * gapOf fr.cA.core ≤ fr.Y ∧ Limit (fr.Y + gapOf fr.cA.core / 2) ∧
      (HasLeftRank 2 fr.cB.core → HasLeftRank 2 (fr.Y + gapOf fr.cA.core / 2)) ∧
      HasLeftRank 2 fr.Y := by
  have NB := N_le_B data hk fr
  have la := fr.cA.limit
  have lb := fr.cB.limit
  obtain ⟨-, -, -, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have NP : fr.N ≤ P := NB.trans BP
  have y : (fr.cA.core + fr.N) / 2 = fr.Y := rfl
  have r2 := S3Link.midpoint_rank_two data.ih la.1 fr.proj NP (Or.inl ⟨la, lb⟩)
  rw [y] at r2
  have lY : Limit fr.Y := S3Core.limit_of_rank_one r2.pred
  have aN := fr.proj.2.1.1
  have aY : fr.cA.core < fr.Y := by rw [← y]; linarith
  have Za := MD.run_end_le la.1 lY aY
  rw [Z_two] at Za
  have g : gapOf fr.cA.core = 1 / 2 ^ (hmax fr.cA.core + 1) := rfl
  have sa : Splits.sj fr.cA.core 1 = fr.cA.core + gapOf fr.cA.core := by
    rw [Splits.sj_c, Splits.two_gap, g]; ring
  have gpos := gapOf_pos fr.cA.core
  have saN : Splits.sj fr.cA.core 1 < fr.N := by rw [sa]; linarith
  have fsa := (Splits.sj_fus la.1 1).1
  have bsa : (baseOf fr.cB).val ≤ Splits.sj fr.cA.core 1 :=
    (core_order data hk fr).1.trans (lt_sj_one _).le
  obtain ⟨s', N', pr', N'B⟩ := S3Project.projection data.ih (baseOf fr.cB) fsa bsa
    (saN.trans_le NB) BP (Leaf_headrow.witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB))
  have fst : S3Project.First (baseOf fr.cB) (Splits.sj fr.cA.core 1) fr.N :=
    ⟨saN, fr.proj.2.1.2.1, fun z hz wz =>
      fr.proj.2.1.2.2 z ((lt_sj_one fr.cA.core).trans hz) wz⟩
  have NN : N' = fr.N := pr'.2.1.unique fst
  rw [NN] at pr'
  have L : (Splits.sj fr.cA.core 1 + fr.N) / 2 = fr.Y + gapOf fr.cA.core / 2 := by
    rw [sa, ← y]; ring
  have lim' := S3Link.limit_midpoint data.ih fsa pr' NP lb
  rw [L] at lim'
  refine ⟨Za, lim', fun rb => ?_, r2⟩
  have := S3Link.midpoint_rank_two data.ih fsa pr' NP (Or.inr (Or.inr rb))
  rwa [L] at this

/-- **`h(a) + 2 ≤ h(y)` at no runs** (A side: a limit above y is at least `y + R`). -/
theorem ha_two (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) : hmax fr.cA.core + 2 ≤ hmax fr.Y := by
  obtain ⟨-, lim, -, r2⟩ := sa_land data hk fr
  have lY : Limit fr.Y := S3Core.limit_of_rank_one r2.pred
  have gpos := gapOf_pos fr.cA.core
  have lo := MD.run_end_le lY.1 lim (by linarith)
  rw [Z_two] at lo
  have e1 : 2 * gapOf fr.Y = bit (hmax fr.Y) := Splits.two_gap _
  have e2 : gapOf fr.cA.core / 2 = bit (hmax fr.cA.core + 2) := by
    rw [gap_bit, show hmax fr.cA.core + 2 = hmax fr.cA.core + 1 + 1 by omega,
      Theorem6.bit_succ (hmax fr.cA.core + 1)]
  by_contra h
  have := Theorem6.bit_lt (show hmax fr.Y < hmax fr.cA.core + 2 by omega)
  linarith

/-- **The A side at the core of v**: `λ > 0` makes b eligible and `m_A ≤ k`. -/
theorem eq_lam (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (kM : k + 1 = M v n) (jA : fr.cA.j = 0) {w : ℕ} (hw : Splits.sj fr.Y w = v) (w₁ : 1 ≤ w)
    (pos : 0 < fr.A - 1 - fr.cA.stage) :
    S3Core.Eligible fr.cB.core ∧ S3Core.clock k fr.cA.p fr.cA.i ≤ k := by
  refine ⟨?_, clock_lt_of_lam_pos fr.cA pos⟩
  obtain ⟨-, lim, rk, r2⟩ := sa_land data hk fr
  have lY : Limit fr.Y := S3Core.limit_of_rank_one r2.pred
  obtain ⟨hi, -⟩ := eq_disp data hk fr he e1 kM jA hw w₁
  have NB := N_le_B data hk fr
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have edge := lam_edge fr.cA pos
  rw [αa] at edge
  have gpos := gapOf_pos fr.cA.core
  have lo := MD.run_end_le lY.1 lim (by linarith)
  rw [Z_two] at lo
  have e1' : 2 * gapOf fr.Y = bit (hmax fr.Y) := Splits.two_gap _
  have e2 : gapOf fr.cA.core / 2 = bit (hmax fr.cA.core + 2) := by
    rw [gap_bit, show hmax fr.cA.core + 2 = hmax fr.cA.core + 1 + 1 by omega,
      Theorem6.bit_succ (hmax fr.cA.core + 1)]
  have sq := bit_squeeze (e := hmax fr.cA.core + 2) (p := hmax fr.Y) (by linarith) (by linarith)
  have eq : fr.Y + gapOf fr.cA.core / 2 = fr.Y + 2 * gapOf fr.Y := by linarith
  rw [S3Core.eligible_iff fr.cB.limit]
  intro rb
  have := rk rb
  rw [eq] at this
  exact run_top_not_left_rank_two lY.1 this

/-- **The B side at the core of v**: `λ = 0` gives `s + m_B ≤ k` and a eligible. -/
theorem eq_rho (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (kM : k + 1 = M v n) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0) {w : ℕ}
    (hw : Splits.sj fr.Y w = v) (w₁ : 1 ≤ w) (lam0 : fr.A - 1 - fr.cA.stage = 0) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k ∧ S3Core.Eligible fr.cA.core := by
  obtain ⟨hi, lo⟩ := eq_disp data hk fr he e1 kM jA hw w₁
  rw [lam0, zero_add] at hi lo
  obtain ⟨Za, -, -, r2⟩ := sa_land data hk fr
  have lY : Limit fr.Y := S3Core.limit_of_rank_one r2.pred
  have hA2 := ha_two data hk fr
  have la := fr.cA.limit
  have lb := fr.cB.limit
  have fb := lb.1
  have y : (fr.cA.core + fr.N) / 2 = fr.Y := rfl
  have NB := N_le_B data hk fr
  obtain ⟨-, -, Av, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have pr := fr.proj
  have bp := Theorem6.bit_pos (hmax fr.Y)
  -- transport on grid `p − 1`
  obtain ⟨m, hm⟩ : ∃ m, hmax fr.Y = m + 1 := ⟨hmax fr.Y - 1, by omega⟩
  have gN : EnxLimit.Grid fr.N m := by
    obtain ⟨z, ez⟩ : EnxLimit.Grid fr.Y (m + 1) := Splits.gridF lY.1 (by omega)
    have g2 : EnxLimit.Grid (2 * fr.Y) m := ⟨z, by rw [ez, pow_succ]; field_simp⟩
    have ga : EnxLimit.Grid fr.cA.core m := Splits.gridF la.1 (by omega)
    have eN : fr.N = 2 * fr.Y - fr.cA.core := by rw [← y]; ring
    rw [eN]; exact gSub g2 ga
  have bm : bit m = 2 * bit (hmax fr.Y) := by rw [hm, Theorem6.bit_succ]; ring
  have BNg : fr.B - fr.N < bit m := by linarith
  have hsv : fr.s + 1 + max (hmax (T^[fr.s] fr.cA.core)) (hmax fr.cB.core) ≤ hmax fr.Y := by
    have := pr.2.2.2.2.2.2.2; rw [y] at this; exact this
  have sg : fr.s ≤ m := by
    have := le_max_right (hmax (T^[fr.s] fr.cA.core)) (hmax fr.cB.core); omega
  have two : 2 * gapOf fr.cA.core = bit (hmax fr.cA.core) := Splits.two_gap _
  have b4 : bit (hmax fr.Y) * 4 ≤ bit (hmax fr.cA.core) := by
    have := Theorem6.bit_le (show hmax fr.cA.core ≤ hmax fr.Y - 2 by omega)
    have e4 : bit (hmax fr.Y - 2) = 4 * bit (hmax fr.Y) := by
      obtain ⟨t, ht⟩ : ∃ t, hmax fr.Y = t + 2 := ⟨hmax fr.Y - 2, by omega⟩
      rw [ht, show t + 2 - 2 = t by omega, show t + 2 = t + 1 + 1 by omega, Theorem6.bit_succ,
        Theorem6.bit_succ]; ring
    linarith
  have F1 : 4 * (fr.B - fr.N) ≤ fr.N - fr.cA.core := by
    have eN : fr.N = 2 * fr.Y - fr.cA.core := by rw [← y]; ring
    rw [eN]; linarith
  have wB := Leaf_headrow.witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB)
  obtain ⟨pre, val0, hiS0⟩ := transport data.ih (baseOf fr.cB) fr.s la.1 pr.1 pr.2.1
    pr.2.2.2.2.1 (by linarith) BP wB gN BNg sg F1
  have val : T^[fr.s] fr.B = fr.cB.core + 1 + 2 ^ fr.s * (fr.B - fr.N) := val0
  have hiS : ∀ i < fr.s, fr.cB.core + gapOf fr.cB.core + 1 ≤ T^[i] fr.cA.core := hiS0
  -- funding (`fund_pos`)
  have βb : fr.cB.stage = fr.cB.core := by rw [← fr.cB.run, jB, RunWords.sj_zero]
  have ρpos : 0 < 2 ^ fr.s * (fr.B - fr.N) := mul_pos (by positivity) (by linarith)
  have chart := fr.cB.lag.2.2
  have sp : fr.s ≤ fr.cB.p := by
    by_contra h
    push Not at h
    have f := (StrictCharts.first pre h).2
    rw [chart.to_trace.at_end] at f
    exact f (cell_bottom fr.cB.lag.1 _)
  obtain ⟨d, hd⟩ : ∃ d, fr.cB.p = fr.s + d := ⟨fr.cB.p - fr.s, by omega⟩
  rw [hd] at chart
  have tail := (StrictCharts.split chart).2
  have wS : StrictLag (T^[fr.s] fr.B) d fr.cB.stage fr.cB.i :=
    ⟨fr.cB.lag.1, fr.cB.lag.2.1, tail⟩
  rw [βb] at wS tail
  have edge0 := lam_edge_lag wS (by rw [val]; linarith) (by rw [val]; linarith)
  have edge : gapOf fr.cB.core / 2 ≤ 2 ^ fr.s * (fr.B - fr.N) := by rw [val] at edge0; linarith
  have fund : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k := by
    have ipos : d = 0 → 0 < fr.cB.i := by
      intro d0
      rw [d0] at tail
      have e := prefix_zero tail
      by_contra hi0
      have i0 : fr.cB.i = 0 := by omega
      rw [i0, BottomTransport.cellR_zero] at e
      linarith
    have pk := fr.cB.lag_le
    unfold S3Core.clock
    rcases Nat.eq_zero_or_pos d with d0 | dp
    · have := ipos d0
      split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨fund, ?_⟩
  -- a eligible: a landing in `[y + R, y + 2R)` is the run end `Z y`
  have gb := gapOf_pos fr.cB.core
  have land : ∀ L : ℚ, L = fr.Y + gapOf fr.cB.core / 2 ^ fr.s / 2 → HasLeftRank 2 L → False := by
    intro L eL rL
    have lL : Limit L := S3Core.limit_of_rank_one rL.pred
    have off : gapOf fr.cB.core / 2 ^ fr.s / 2 = bit (hmax fr.cB.core + fr.s + 2) := by
      rw [gap_bit, bit_eq, bit_eq, div_div, div_div, ← pow_succ, ← pow_add,
        show hmax fr.cB.core + 1 + (fr.s + 1) = hmax fr.cB.core + fr.s + 2 by omega]
    have up : gapOf fr.cB.core / 2 ^ fr.s / 2 ≤ fr.B - fr.N := by
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have o2 : 0 < gapOf fr.cB.core / 2 ^ fr.s / 2 := by positivity
    have lo' := MD.run_end_le lY.1 lL (by rw [eL]; linarith)
    rw [Z_two] at lo'
    have e1' : 2 * gapOf fr.Y = bit (hmax fr.Y) := Splits.two_gap _
    have sq := bit_squeeze (e := hmax fr.cB.core + fr.s + 2) (p := hmax fr.Y)
      (by rw [← off]; linarith) (by rw [← off]; linarith)
    have eq : L = fr.Y + 2 * gapOf fr.Y := by rw [eL, off, sq, e1']
    rw [eq] at rL
    exact run_top_not_left_rank_two lY.1 rL
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have Aeq : fr.A = fr.cA.core + 1 := by rw [αa] at lam0; linarith
  have AP : fr.cA.core + 1 ≤ P := by rw [← Aeq]; exact Av.trans data.cut
  have fSb : IsFusible (fr.cB.core + gapOf fr.cB.core) := (succ_eq fb).1
  have one : 1 ≤ fr.cB.core + gapOf fr.cB.core := by
    linarith [WalkAdapter.core_one fr.cB]
  let c : OmegaBase := ⟨fr.cB.core + gapOf fr.cB.core, fSb, one⟩
  have cv : c.val = fr.cB.core + gapOf fr.cB.core := rfl
  rw [S3Core.eligible_iff la]
  intro r2a
  rcases Nat.eq_zero_or_pos fr.s with s0 | s1
  · -- lag zero: `N = b + 1`
    have eqN := pr.2.2.2.2.1
    rw [s0] at eqN
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at eqN
    have Neq : fr.N = fr.cB.core + 1 := by
      have : fr.N - fr.cA.core = fr.cB.core + 1 - fr.cA.core := eqN
      linarith
    have l1 := pr.1.1
    rw [s0] at l1
    simp only [Function.iterate_zero, id_eq] at l1
    have low : fr.cA.core < fr.cB.core + 1 := l1
    have ba := (core_order data hk fr).1
    rcases lt_or_ge fr.cA.core (fr.cB.core + gapOf fr.cB.core) with aS | Sa
    · -- `a = b`: the projection of `Sa` at base b
      have ab : fr.cA.core = fr.cB.core := by
        by_contra hne
        exact (succ_eq fb).2 _ la.1 ⟨lt_of_le_of_ne ba (Ne.symm hne), aS⟩
      have g : gapOf fr.cA.core = 1 / 2 ^ (hmax fr.cA.core + 1) := rfl
      have sa : Splits.sj fr.cA.core 1 = fr.cA.core + gapOf fr.cA.core := by
        rw [Splits.sj_c, Splits.two_gap, g]; ring
      have fsa := (Splits.sj_fus la.1 1).1
      have bsa : (baseOf fr.cB).val ≤ Splits.sj fr.cA.core 1 := ba.trans (lt_sj_one _).le
      have g2 : gapOf fr.cB.core ≤ 1 / 2 := by
        rw [gap_bit]
        exact (Theorem6.bit_le (show 1 ≤ hmax fr.cB.core + 1 by omega)).trans
          (by rw [bit_eq]; norm_num)
      have saB : Splits.sj fr.cA.core 1 < fr.B := by rw [sa, ab]; linarith
      obtain ⟨s', N', pr', N'B⟩ := S3Project.projection data.ih (baseOf fr.cB) fsa bsa saB BP
        (Leaf_headrow.witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB))
      have N'P : N' ≤ P := N'B.trans BP
      have N'eq : N' = fr.cB.core + 1 :=
        S3Project.first_low data.ih pr'.2.1 N'P (by show _ < fr.cB.core + 1; rw [sa, ab]; linarith)
      have rb : HasLeftRank 2 (baseOf fr.cB).val := by
        show HasLeftRank 2 fr.cB.core; rw [← ab]; exact r2a
      have rk := S3Link.midpoint_rank_two data.ih fsa pr' N'P (Or.inr (Or.inr rb))
      have eL : (Splits.sj fr.cA.core 1 + N') / 2 = fr.Y + gapOf fr.cB.core / 2 ^ fr.s / 2 := by
        rw [sa, N'eq, s0, pow_zero, div_one, ← y, Neq, ab]; ring
      exact land _ eL rk
    · -- `Sb ≤ a`: the projection of a at base Sb
      have wit : OrderedOmegaDerivative c (fr.cB.core + gapOf fr.cB.core + 1) :=
        orderedOmegaDerivative_translate c fSb le_rfl
      have aW : fr.cA.core < fr.cB.core + gapOf fr.cB.core + 1 := by linarith
      have WP : fr.cB.core + gapOf fr.cB.core + 1 ≤ P := by linarith
      obtain ⟨s', N', pr', N'W⟩ := S3Project.projection data.ih c la.1 Sa aW WP wit
      have N'P : N' ≤ P := N'W.trans WP
      have N'eq : N' = fr.cB.core + gapOf fr.cB.core + 1 :=
        S3Project.first_low data.ih pr'.2.1 N'P aW
      have rk := S3Link.midpoint_rank_two data.ih la.1 pr' N'P (Or.inr (Or.inl r2a))
      have eL : (fr.cA.core + N') / 2 = fr.Y + gapOf fr.cB.core / 2 ^ fr.s / 2 := by
        rw [N'eq, s0, pow_zero, div_one, ← y, Neq]; ring
      exact land _ eL rk
  · -- positive lag (`eligible_a_pos`): the lag of a at base Sb is s
    have h0 := hiS 0 s1
    simp only [Function.iterate_zero, id_eq] at h0
    have lagc : S3Project.Lag c fr.cA.core fr.s := by
      refine ⟨?_, fun i hi => hiS i hi⟩
      have h1 : T^[fr.s] fr.cA.core < fr.cB.core + 1 := pr.1.1
      show _ < fr.cB.core + gapOf fr.cB.core + 1
      linarith
    have ca : c.val ≤ fr.cA.core := by rw [cv]; linarith
    have wit : OrderedOmegaDerivative c (fr.cA.core + 1) :=
      orderedOmegaDerivative_translate c la.1 ca
    obtain ⟨s', N', pr', N'W⟩ :=
      S3Project.projection data.ih c la.1 ca (by linarith) AP wit
    have ss : s' = fr.s := S3Project.Lag.unique pr'.1 lagc
    have N'P : N' ≤ P := N'W.trans AP
    have d1 : N' - fr.cA.core = (c.val + 1 - T^[s'] fr.cA.core) / 2 ^ s' := pr'.2.2.2.2.1
    have d2 : fr.N - fr.cA.core = (fr.cB.core + 1 - T^[fr.s] fr.cA.core) / 2 ^ fr.s :=
      pr.2.2.2.2.1
    rw [ss] at d1
    have dN : N' - fr.N = gapOf fr.cB.core / 2 ^ fr.s := by
      have e' : N' - fr.N = (N' - fr.cA.core) - (fr.N - fr.cA.core) := by ring
      rw [e', d1, d2, cv]
      ring
    have rk := S3Link.midpoint_rank_two data.ih la.1 pr' N'P (Or.inr (Or.inl r2a))
    have eL : (fr.cA.core + N') / 2 = fr.Y + gapOf fr.cB.core / 2 ^ fr.s / 2 := by
      rw [← y]; linarith
    exact land _ eL rk

end Eq

/-! ## 5. No runs at carry one off the bottom

The top is the frame (`R0 = toV fr`). Follow the entry lemma's top `E = (a, γ)` (lag `s₀`, grid `k + 1`):
* `Y_* = E.Y > v` is impossible: E is a limit (mate a) at most `Sv` (`star_eq`), so at most v;
* a lag rise `s₀ < s`: the reset from E pays `K − s ≥ M − s₀ + 4` (`rise_seg`);
* `γ > b` at a fixed lag: E is a limit visited at its actual precision Q, the top lies on grid Q
  (`fixed_top_grid`), and departing E gains one (`gain_seg_p`): `K ≥ M + 1`, `K − s ≥ M − s₀ + 1`;
* `E = R0`, the top below the core `y` of v (`v = S^w y`): departing y gains one;
* the top is y: `K = M`, count at least one (`reach_pos`, `Y ≠ v`), and the A or B side.
(The top cannot lie strictly between y and v: no limit inside a run.) -/

section NoRuns
variable {P v X V r : ℚ} {n D l H : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_headwalk

/-- **A reach of a point other than v takes a step** (the cells over distinct occupied bases
are disjoint). -/
theorem reach_pos {v y : ℚ} {n p d : ℕ} (fv : IsFusible v) (fy : IsFusible y) (yv : y ≠ v)
    (h : Reach v n y p d) : Reach v n y p 1 := by
  obtain ⟨d', m, t, hd, hp⟩ := h
  refine ⟨d', m, t, ?_, hp⟩
  rcases Nat.eq_zero_or_pos d' with h0 | h0
  · exfalso
    subst h0
    have e := t.at_end
    simp only [Function.iterate_zero, id_eq] at e
    have a1 := BottomTransport.cellR_lt v n
    have a2 := BottomTransport.cellR_lt y m
    have b1 := CWStart.cell_ge v n
    have b2 := CWStart.cell_ge y m
    rcases lt_or_gt_of_ne yv with h | h
    · exact absurd (le_v_of_lt_Sv fy fv (by linarith)) (not_le.mpr h)
    · exact absurd (le_v_of_lt_Sv fv fy (by linarith)) (not_le.mpr h)
  · omega

/-- **A fixed-lag lowering stays on the grid of the source's height** (`fixed_seg`'s computation). -/
theorem fixed_top_grid {f g : VFrame} {ν : ℕ} (ha : g.a = f.a) (hs : g.s = f.s)
    (gb : EnxLimit.Grid g.b.val ν) : EnxLimit.Grid g.Y (max (hmax f.Y) (ν + f.s + 1)) := by
  have hB := frame_hB f
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have G1 : hmax f.Y ≤ max (hmax f.Y) (ν + f.s + 1) := le_max_left _ _
  have G2 : ν + f.s + 1 ≤ max (hmax f.Y) (ν + f.s + 1) := le_max_right _ _
  have gfb : EnxLimit.Grid f.b.val (max (hmax f.Y) (ν + f.s + 1) - f.s - 1) :=
    Splits.gridF f.b.2.1 (by omega)
  have ggb : EnxLimit.Grid g.b.val (max (hmax f.Y) (ν + f.s + 1) - f.s - 1) := gUp gb (by omega)
  have q := Leaf_smalledge.grid_div (gSub gfb ggb) (f.s + 1)
  rw [show max (hmax f.Y) (ν + f.s + 1) - f.s - 1 + (f.s + 1) = max (hmax f.Y) (ν + f.s + 1) by
    omega] at q
  have gfY : EnxLimit.Grid f.Y (max (hmax f.Y) (ν + f.s + 1)) := Splits.gridF f.fusY G1
  have eY : g.Y = f.Y - (f.b.val - g.b.val) / 2 ^ (f.s + 1) := by
    rw [disp_formula f, disp_formula g, ha, hs]; ring
  rw [eY]; exact gSub gfY q

/-- **`NoRunsBelow` holds**. -/
theorem noRunsBelow : NoRunsBelow := by
  intro P v X V r n D l H data k hk fr e he hY e1 kM R0 R0a R0b hv jA jB
  have fv := data.fv
  have v1 : 1 ≤ v := by linarith [data.band]
  have v0 : 0 < v := by linarith
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have la := fr.cA.limit
  have lb := fr.cB.limit
  have R0V : R0 = toV fr :=
    vframe_eq (by rw [R0a, jA, Leaf_runarith.sj_zero]; rfl) (by rw [R0b, jB, Leaf_runarith.sj_zero]; rfl)
  have RY : R0.Y = fr.Y := by rw [R0V]; rfl
  have Rs : R0.s = fr.s := by rw [R0V]; rfl
  have fY : IsFusible fr.Y := (toV fr).fusY
  have Y1 : 1 < fr.Y := (toV fr).one_lt
  -- the rows from a reach at K ≥ M with the level facts at K
  have fin : ∀ K d, Reach v n fr.Y K d → M v n ≤ K →
      fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ K →
      (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ K ∨ fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ K) →
      (HasLeftRank 2 fr.cA.core → S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ K) →
      (HasLeftRank 2 fr.cB.core → fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ K) →
      ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
    intro K d re hM hB hAB hra hrb
    refine ⟨K, 1, reach_pos fv fY hY re, rows_of_bounds fr e1 kM (by omega) (by omega) ?_
      (fun r => by have := hra r; omega) (fun r => by have := hrb r; omega) (by omega)⟩
    rcases hAB with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have gain : ∀ K d, Reach v n fr.Y K d → M v n + 1 ≤ K →
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ K →
      ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := fun K d re h1 h2 =>
    fin K d re (by omega) (by omega) (Or.inr h2) (fun _ => by omega) (fun _ => h2)
  -- the entry lemma's top
  obtain ⟨γ, Zw, s0, E, βγ, -, pr0, ZB, -, sm, Ea, Eb, Es, EY, gE, -, sle⟩ :=
    Leaf_lowering.entry_frame data hk fr R0 R0a R0b
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  have haE : R0.a = E.a := hα.trans Ea.symm
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
  obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
  have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
  have bγ : R0.b.val ≤ E.b.val := by rw [hβ, Eb]; exact βγ
  have Ens : ¬ IsSucc E.Y := by
    have NP : E.N ≤ P := by have := Leaf_rowcases.vN_le E; rw [Ea] at this; linarith
    exact smaller_not_succ data.ih E (by rw [Ea, αa]; exact la) NP
  have nb : D + 2 ≠ M v n := by
    rcases Leaf_headlevel.column data hk he with ⟨k2, -, -⟩ | ⟨-, nb, -⟩
    · omega
    · exact nb
  -- `Y_* ≤ v`: a limit at most `Sv`
  have ev : E.Y ≤ v := by
    have st := star_eq data hk fr he fr.B
    have l0 := lam_nonneg fr
    have ee : (e : ℚ) = 1 := by rw [e1]; norm_num
    unfold t0 at st
    rw [if_neg nb, ee] at st
    have z : (2 : ℚ) * (1 - 1) * Integration.width v n = 0 := by ring
    have gv := gapOf_pos v
    have hE : E.Y < v + 2 * gapOf v := by rw [EY]; linarith
    exact Leaf_abovev2.limit_le_v fv E.fusY (by linarith [E.one_lt]) Ens hE
  have reE : Reach v n E.Y (M v n) 0 :=
    reach_entry fv n E.fusY E.one_lt.le ev gE (by omega) (Chain.nil _ _)
  rcases sle.eq_or_lt with eq | lt
  swap
  · -- a lag rise: the smaller reset from E
    have sg := rise_seg (p := M v n) data.ih (f := E) (g := R0) (by rw [Ea]; exact fr.cA.lag.1)
      (by rw [Ea]; exact αP) haE (by rw [Es]; exact lt) gβ' (by rw [Es]; omega)
    have re := reE.seg sg
    rw [RY] at re
    exact gain _ _ re (by rw [Es]; omega) (by rw [Es, ← Rs]; omega)
  by_cases bb : R0.b.val = E.b.val
  swap
  · -- `γ > b` at a fixed lag: depart the limit E at its actual precision
    have lt' : R0.b.val < E.b.val := lt_of_le_of_ne bγ bb
    have YE : R0.Y < E.Y := Y_lt_of_b haE lt'
    obtain ⟨d', m, t, -, hp⟩ := reE
    have reQ : Reach v n E.Y (hmax E.Y + 1 + m) 0 := ⟨d', m, t, Nat.zero_le _, le_rfl⟩
    have gR := fixed_top_grid (f := E) (g := R0) haE (by rw [Es]; exact eq.symm) gβ'
    have sg := gain_seg_p E.fusY (by linarith [E.one_lt]) Ens R0.fusY R0.one_lt.le YE gR
      (show max (hmax E.Y) (S3Core.clock k fr.cB.p fr.cB.i - 1 + E.s + 1) ≤ hmax E.Y + 1 + m by
        rw [Es]; omega)
    have re := reQ.seg sg
    rw [RY] at re
    exact gain _ _ re (by omega) (by rw [← Rs, ← eq]; omega)
  -- `E = R0`: the top is the entry lemma's top, on grid M
  have ER : E = R0 := vframe_eq haE.symm bb.symm
  have gY : EnxLimit.Grid fr.Y (M v n) := by rw [← RY, ← ER]; exact gUp gE (by omega)
  have reY : Reach v n fr.Y (M v n) 0 := by rw [← RY, ← ER]; exact reE
  have sM : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n := by rw [← Rs, ← eq]; omega
  -- the core y of v
  obtain ⟨c, w, lc, hcw⟩ := S3Core.core_exists fv v1
  have cv : c ≤ v := by rw [← hcw]; exact S3Core.sj_ge c w
  have hvc : hmax v = hmax c + w := by have := hmax_sj lc.1 w; rwa [hcw] at this
  have lY : Limit fr.Y := S3Core.limit_of_rank_one (sa_land data hk fr).2.2.2.pred
  rcases lt_trichotomy fr.Y c with h | h | h
  · -- the top below the core: depart y
    have c1 : 1 ≤ c := by linarith
    have rc : Reach v n c (M v n) 0 :=
      reach_entry fv n lc.1 c1 cv (Splits.gridF lc.1 le_rfl) (by unfold M; omega) (Chain.nil _ _)
    have sg := gain_seg_p lc.1 (by linarith) lc.2.2 fY Y1.le h gY le_rfl
    exact gain _ _ (rc.seg sg) le_rfl (by omega)
  · -- the top is the core: the equality case
    subst h
    have w₁ : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with w₀ | w₀
      · exfalso; rw [w₀, Leaf_runarith.sj_zero] at hcw; exact hY hcw
      · exact w₀
    rcases (lam_nonneg fr).lt_or_eq with pos | lam0
    · obtain ⟨elb, mA⟩ := eq_lam data hk fr he e1 kM jA hcw w₁ pos
      have nrb : ¬ HasLeftRank 2 fr.cB.core := (S3Core.eligible_iff lb).mp elb
      exact fin _ _ reY le_rfl sM (Or.inl (by omega)) (fun _ => by omega) (fun r => absurd r nrb)
    · obtain ⟨fund, ela⟩ := eq_rho data hk fr he e1 kM jA jB hcw w₁ lam0.symm
      have nra : ¬ HasLeftRank 2 fr.cA.core := (S3Core.eligible_iff la).mp ela
      exact fin _ _ reY le_rfl sM (Or.inr (by omega)) (fun r => absurd r nra) (fun _ => by omega)
  · -- strictly inside the run of the core: impossible
    exfalso
    have hs := sj_sub_bits c w
    rw [hcw] at hs
    have two := Splits.two_gap c
    have bp := Theorem6.bit_pos (hmax c + w)
    exact Theorem6.run_has_no_limit lc.1 ⟨fY, by linarith, lY.2.2⟩ h (by
      have := (show fr.Y ≤ v by rw [← RY]; exact hv)
      linarith)

end NoRuns

/-- **`CarryBelow` holds**. -/
theorem carryBelow : CarryBelow := carryBelow_of_parts twoBelow noRunsBelow

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves21

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.base_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.geoIn_off
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.carryBelow_of_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.visit_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.reach_actual
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.top_rank_of_corners
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.below_two_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.two_below_noncross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.two_below_cross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.twoBelow
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.bit_squeeze
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.eq_disp
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.sa_land
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.ha_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.eq_lam
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.eq_rho
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.reach_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.fixed_top_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.noRunsBelow
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves21.carryBelow
