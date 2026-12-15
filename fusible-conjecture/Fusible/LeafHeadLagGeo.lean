-- `LeafHeadLagGeo`: `LeafHeadParts`'s open input `HeadLagPos`,
-- proved by excluding a lag increase geometrically (-12-13 3a).
module

public import Fusible.LeafRhoPos
public import Fusible.LeafEntryWitness

@[expose] public section

/-! **No lag increase at the head.** At a first-column frame with `Y = v`, the frame's lag
`s = s(b, a)` equals the entry lemma's lag `s₀ = s(γ, α)`, so `s ≤ p_B + [i_B > 0]` and `s + m_B ≤ k+1`.

The argument goes directly from the entry lemma's γ to b (read as geometry):
* Every stage-b point above a is at least the frame's first point N, and `N > Y = v`.
* The entry lemma's `Y_* = (α+Z)/2` is at most `Z_run v = v + 2m` (`Leaf_headrow.star_le_Zv`).
* `(v, Z_run v]` holds no infinite point (`no_infinite_run`: successors, then the run end, which
  has no left rank two). So no stage-b point lies in `(a, Y_*]`.
* Lowering the base γ → b with no stage-b point in `(α, Y_*]` keeps the lag (`lower_base`): a lag
  increase would put the next window edge E, a stage-b bottom, at most `(x + Sz + 1)/2`, whose
  lift is at most `Y_*` ("x < E ≤ (x+Sz+1)/2 ≤ (x+b+1)/2").
* Removing the larger run α → a keeps the lag (`lag_iff_of_no_witness`, larger-run witness
  stability).

Nothing of the imported modules is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart
open S3Project (Projection Lag First)
noncomputable section

/-! ## The window of a point -/

/-- A fusible above z is at least `Sz = z + gap(z)`. -/
theorem fus_succ_le {z w : ℚ} (fz : IsFusible z) (fw : IsFusible w) (zw : z < w) :
    z + gapOf z ≤ w := by
  by_contra h
  push Not at h
  exact (succ_eq fz).2 w fw ⟨zw, h⟩

/-- The window edges: `E_n = Sz + 1 − b_{h(z)+1+n}`. -/
theorem hl_edge_form (z : ℚ) (n : ℕ) :
    Theorem6.edge z n = z + gapOf z + 1 - bit (hmax z + 1 + n) := by
  rw [Theorem6.edge_eq]; unfold Theorem6.Z gapOf bit; ring

/-- `2E_{n+1} − E_n = Sz + 1`: the upper edge lies halfway between the lower edge and `Sz + 1`. -/
theorem hl_edge_double (z : ℚ) (n : ℕ) :
    2 * Theorem6.edge z (n+1) - Theorem6.edge z n = z + gapOf z + 1 := by
  have b2 : bit (hmax z + 1 + (n+1)) = bit (hmax z + 1 + n) / 2 := by
    rw [show hmax z + 1 + (n+1) = (hmax z + 1 + n) + 1 by omega]; exact Theorem6.bit_succ _
  rw [hl_edge_form, hl_edge_form, b2]; ring

/-- The window of `x ≥ 1`: base `z ≤ x − 1`, `E_n ≤ x < E_{n+1}`, and `E_{n+1} < x + 1`. -/
theorem hl_window {x : ℚ} (fx : IsFusible x) (x1 : 1 ≤ x) :
    IsFusible (base x) ∧ base x ≤ x - 1 ∧ Theorem6.edge (base x) (idx x) ≤ x ∧
      x < Theorem6.edge (base x) (idx x + 1) ∧ Theorem6.edge (base x) (idx x + 1) < x + 1 := by
  have iv := strip_spec x1
  have bs := base_spec x1
  have fz : IsFusible (base x) := iv.1
  have lo : Theorem6.edge (base x) (idx x) ≤ x := by
    simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x < Theorem6.edge (base x) (idx x + 1) := by
    simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
  have zx : base x ≤ x - 1 := bs.2.1
  have sz := fus_succ_le fz fx (by linarith)
  have e := hl_edge_form (base x) (idx x + 1)
  have bp := bit_pos (hmax (base x) + 1 + (idx x + 1))
  exact ⟨fz, zx, lo, hi, by linarith⟩

/-! ## Lowering the base keeps the lag without a witness -/

/-- **Lowering the base γ to b keeps the threshold lag** when no stage-b point lies in
`(x, x + (γ+1−T^s x)/2^{s+1}]`, i.e. in `(x, (x+Z)/2]` for the first stage-γ point Z above x
(case 2 read as geometry). At lag 0 with `x ≥ b+1`, the upper window edge E of x
is a stage-b bottom with `x < E ≤ (x + Sz + 1)/2 ≤ (x+γ+1)/2`. Above `γ+1`, T is affine on the
window, stages pull back (`window_iff`), and a pulled-back point past E would put E itself in
the empty range. -/
theorem lower_base {P : ℚ} (ih : IH P) (b γ : OmegaBase) (bγ : b.val ≤ γ.val) :
    ∀ (s : ℕ) {x : ℚ}, IsFusible x → γ.val ≤ x → x + 1 ≤ P → Lag γ x s →
      (∀ y, x < y → y ≤ x + (γ.val + 1 - T^[s] x) / 2 ^ (s+1) →
        ¬ OrderedOmegaDerivative b y) → Lag b x s := by
  intro s
  induction s with
  | zero =>
    intro x fx γx xP lag none
    have xγ : x < γ.val + 1 := by simpa using lag.1
    by_cases low : x < b.val + 1
    · exact (Leaf_largerwitness.lag_low low).mpr rfl
    exfalso
    push Not at low
    have x1 : 1 ≤ x := by linarith [b.2.2]
    obtain ⟨fz, zx, lo, hi, -⟩ := hl_window fx x1
    have bz : b.val ≤ base x := (base_spec x1).2.2 _ b.2.1 (by linarith)
    have sz : base x + gapOf (base x) ≤ γ.val := fus_succ_le fz γ.2.1 (by linarith)
    have dbl := hl_edge_double (base x) (idx x)
    refine none _ hi ?_ (orderedOmegaDerivative_bottom b (idx x + 1) fz bz)
    simp only [Function.iterate_zero, id_eq, zero_add, pow_one]
    linarith
  | succ t ihs =>
    intro x fx γx xP lag none
    have γ1 : γ.val + 1 ≤ x := by simpa using lag.2 0 (by omega)
    have low : b.val + 1 ≤ x := by linarith
    rw [Leaf_largerwitness.lag_succ low]
    have lag' := (Leaf_largerwitness.lag_succ γ1).mp lag
    have x1 : 1 ≤ x := by linarith [b.2.2]
    obtain ⟨fz, zx, lo, hi, Ex⟩ := hl_window fx x1
    have γz : γ.val ≤ base x := (base_spec x1).2.2 _ γ.2.1 (by linarith)
    have bz : b.val ≤ base x := bγ.trans γz
    have iva := Theorem6.iv_of_edges fz lo hi
    have Ta : T x = ref x (base x) (idx x) := T_eq iva
    have aff : ∀ z, ref z (base x) (idx x) = ref x (base x) (idx x) + 2 * (z - x) := fun z => by
      unfold ref partner; ring
    have good := ih x fx (by linarith)  (base x) _ (idx x) iva
    have fTa : IsFusible (T x) := by rw [Ta]; exact good.1
    have γTa : γ.val ≤ T x := by
      have tl := Leaf_amplifyexit.T_lower x1
      have g : gapOf (base x) ≤ 1/2 := by
        have p : (2:ℚ) ≤ 2 ^ (hmax (base x) + 1) := by
          calc (2:ℚ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (hmax (base x) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        show (1:ℚ) / 2 ^ (hmax (base x) + 1) ≤ 1/2
        exact one_div_le_one_div_of_le (by norm_num) p
      linarith
    have TP : T x + 1 ≤ P := by linarith [T_lt x1]
    refine ihs fTa γTa TP lag' fun y ly hy w => ?_
    -- pull y back into the window of x
    set z := x + (y - T x) / 2 with hz
    have xz : x < z := by rw [hz]; linarith
    have iter : T^[t+1] x = T^[t] (T x) := Function.iterate_succ_apply T t x
    have zle : z ≤ x + (γ.val + 1 - T^[t+1] x) / 2 ^ (t+1+1) := by
      rw [iter, pow_succ, ← div_div, hz]; linarith
    by_cases zE : Theorem6.edge (base x) (idx x + 1) ≤ z
    · exact none _ hi (zE.trans zle) (orderedOmegaDerivative_bottom b (idx x + 1) fz bz)
    push Not at zE
    have rz : ref z (base x) (idx x) = y := by rw [aff, ← Ta, hz]; ring
    have wz := (orderedOmegaDerivative_window_iff b ih fz (lo.trans_lt xz) zE
      (by linarith)).mpr (by rw [rz]; exact w)
    exact none _ xz zle wz

/-! ## No infinite point in the head's run -/

/-- **`(v, Z_run v]` holds no infinite point** for any fusible v: below the end the fusibles are
the successors `S^j v`, and the end `v + 2m` has no left rank two. -/
theorem no_infinite_run {v y : ℚ} (fv : IsFusible v) (vy : v < y) (yr : y ≤ v + 2 * gapOf v)
    (r : InfiniteLeftRank y) : False := by
  rcases yr.lt_or_eq with lt | eq
  · have lt' : y < v + 1 / 2 ^ hmax v := by rw [← two_gapOf]; exact lt
    obtain ⟨j, ej, -⟩ := run_char fv (r 0).fusible vy.le lt'
    cases j with
    | zero =>
      have : y = v := by rw [ej]; norm_num
      linarith
    | succ j =>
      have e : y = Splits.sj v (j+1) := ej
      exact HasLeftRank.no_succ (r 1) (by rw [e]; exact Theorem6.run_point_succ' fv j)
  · exact run_top_not_left_rank_two fv (by rw [← eq]; exact r 2)

/-! ## The head lag -/

section Head
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- **At `Y = v` the frame's lag is the entry lemma's**. For every first-column
frame whose projection is the head, `s ≤ p_B + [i_B>0]` and `s + m_B ≤ k+1`, at every lag. -/
theorem frame_lag (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (hY : fr.Y = v) :
    fr.s ≤ fr.cB.p + (if 0 < fr.cB.i then 1 else 0) ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 := by
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  obtain ⟨ba, αB⟩ := Leaf_headrow.core_order data hk fr
  have gB : EnxLimit.Grid fr.B k := by
    rcases fr.sides with ⟨-, hB⟩ | ⟨-, hB⟩ <;> rw [hB] <;> exact (roof_spec _ k).1
  obtain ⟨γ, Zw, s0, βγ, γα, pr0, ZB, -, sle, sm⟩ :=
    Leaf_entrywitness.entry_core data.ih fr.cA fr.cB fr.order αB BP gB
  -- Y_* ≤ Z_run v
  have kl : k0 v n D ≤ k ∧ k ≤ l := by
    refine ⟨hk.ge, ?_⟩
    have := data.start; rw [hk]; unfold k0; omega
  obtain ⟨e, e1, ce⟩ := carry_val data kl.1 kl.2
  have he : ((e : ℤ) : ℚ) = carry v X V r n H k := by rw [ce]; norm_cast
  have e01 : (e : ℤ) = 0 ∨ (e : ℤ) = 1 := by omega
  have star := Leaf_headrow.star_le_Zv data hk fr he e01 ZB
  rw [Leaf_headlevel.Z_two] at star
  -- every stage-b point above a is at least N > v
  have aN : fr.cA.core < fr.N := fr.proj.2.1.1
  have vN : v < fr.N := by
    have : fr.Y = (fr.cA.core + fr.N) / 2 := rfl
    linarith
  have none : ∀ y, fr.cA.core < y → y ≤ (fr.cA.stage + Zw) / 2 →
      ¬ OrderedOmegaDerivative (baseOf fr.cB) y := fun y ay yY w =>
    no_infinite_run data.fv (vN.trans_le (fr.proj.2.1.2.2 y ay w)) (yY.trans star) w.infinite
  have aα := Leaf_headrow.core_le_stage fr.cA
  have αZ : fr.cA.stage < Zw := pr0.2.1.1
  have αP : fr.cA.stage + 1 ≤ P := by
    linarith [Leaf_headwalk.lam_nonneg fr, data.cut]
  -- lowering γ to b at α keeps the lag
  have bγ : (baseOf fr.cB).val ≤ γ.val := (Leaf_headrow.core_le_stage fr.cB).trans βγ
  have form : Zw - fr.cA.stage = (γ.val + 1 - T^[s0] fr.cA.stage) / 2 ^ s0 := pr0.2.2.2.2.1
  have lagα : Lag (baseOf fr.cB) fr.cA.stage s0 :=
    lower_base data.ih (baseOf fr.cB) γ bγ s0 (Leaf_headrow.stage_fus fr.cA) γα αP pr0.1
      fun y ay yy => none y (aα.trans_lt ay) (by
        rw [pow_succ, ← div_div, ← form] at yy; linarith)
  -- removing the larger run keeps the lag
  have lagA : Lag (baseOf fr.cB) fr.cA.stage fr.s := by
    rcases aα.lt_or_eq with lt | eq
    · exact (Leaf_largerwitness.lag_iff_of_no_witness data.ih (baseOf fr.cB) fr.s
        fr.cA.limit.1 ba lt (by linarith) fun y ay yα => none y ay (by linarith)).mp fr.proj.1
    · rw [← eq]; exact fr.proj.1
  have ss := S3Project.Lag.unique lagA lagα
  rw [ss]
  exact ⟨sle, sm⟩

end Head

/-- **`LeafHeadParts`'s `HeadLagPos`**, with no hypothesis. -/
theorem headLagPos : Leaf_headparts.HeadLagPos := by
  intro P v X V r n D l H data k hk fr hY _
  exact (frame_lag data hk fr hY).2

/-- HeadLag at every lag. -/
theorem headLag : Leaf_headlevel.HeadLag :=
  Leaf_headparts.headLag_of_pos headLagPos

/-- **The head level with no open input** (at Y = v): `LeafHeadRow`'s `HeadLevel` via `LeafHeadParts`'s `headLevel_of_pos` from
`headLagPos` here and `LeafRhoPos`'s `rhoSidePos`. -/
theorem headLevel : Leaf_headrow.HeadLevel :=
  Leaf_headparts.headLevel_of_pos headLagPos Leaf_rhopos.rhoSidePos

/-- The head row, for `Leaf_movedwalk.headWalk_of_rows`. -/
theorem headRow : Leaf_headwalk.HeadRow :=
  Leaf_headparts.headRow_of_pos headLagPos Leaf_rhopos.rhoSidePos

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.fus_succ_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.hl_edge_double
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.hl_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.lower_base
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.no_infinite_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.frame_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.headLagPos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.headLag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.headLevel
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo.headRow

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlaggeo
