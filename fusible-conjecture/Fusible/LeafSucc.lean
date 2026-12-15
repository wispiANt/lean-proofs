-- `LeafLimitMove`: `SuccLag` proved, hence
-- `CWSingle.SuccStage`.
module

public import Fusible.LeafLimitMove

@[expose] public section

/-! **The successor stage.** The roof A on grid k has a strict lag of p steps to the cell
`C(α,i)`, `α = S^j a`, j > 0. Lower A by half a tick, `b_{k+1}`:
* the half tick stays inside every strict window and doubles at each step (`carry`, from
  `StrictProof.stripTick`; "It stays inside at all previous steps and doubles in each
  image"), so the lowered roof reaches `C(α,i) − b_{k+1−p}` in p interior steps;
* at `i = 0` this is `α + 1 − b_{k+1−p}`, a positive-index cell of the predecessor
  `α⁻ = S^{j−1} a` (`α = S α⁻`);
* at `i > 0` the point lies inside window `i−1` of α, and one more step gives
  `α + 1 − b_{k−p}`, again a positive-index cell of `α⁻`.
In both cases the clock on grid k+1 equals the old clock on grid k ("A successor
stage drops to its predecessor at unchanged effective column"). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitmove
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
noncomputable section

theorem bit_two (m : ℕ) : bit (m+1) * 2 = bit m := by
  rw [bit_eq, bit_eq, pow_succ]; field_simp

theorem cell_low (y : ℚ) (E : ℕ) : y + gapOf y + 1 - bit (hmax y + 1 + E) = cellR y E := by
  unfold cellR gapOf; rw [bit_eq, pow_add]; ring

theorem cell_zero (y : ℚ) : cellR y 0 = y + 1 := by unfold cellR; rw [pow_zero, div_one]; ring

theorem cell_edge (y : ℚ) (n : ℕ) : cellR y n = Theorem6.edge y n := by
  unfold cellR Theorem6.edge Theorem6.S; ring

theorem gap_bit (y : ℚ) : gapOf y = bit (hmax y + 1) := by
  unfold gapOf; rw [bit_eq]

/-- `S^{j+1} a = S (S^j a)`. -/
theorem sj_succ {a : ℚ} (fa : IsFusible a) (j0 : ℕ) :
    Splits.sj a (j0+1) = Splits.sj a j0 + gapOf (Splits.sj a j0) := by
  rw [gap_bit, (Splits.sj_fus fa j0).2]
  unfold Splits.sj
  rw [bit_eq]
  have e1 : (2:ℚ)^(j0+1) = 2^j0 * 2 := pow_succ 2 j0
  have e2 : (2:ℚ)^(hmax a + j0 + 1) = 2^(hmax a + 1) * 2^j0 := by
    rw [show hmax a + j0 + 1 = (hmax a + 1) + j0 by ring, pow_add]
  rw [e1, e2]
  field_simp
  ring

/-- **Half a tick inside a strict window.** -/
theorem half_inside {q : ℚ} {g : ℕ} (q2 : 2 ≤ q) (nb : ¬ Bottom q) (gq : EnxLimit.Grid q g) :
    2 ≤ q - bit (g+1) ∧ ¬ Bottom (q - bit (g+1)) ∧ EnxLimit.Grid (T q) (g-1) ∧
      T (q - bit (g+1)) = T q - bit g ∧ 2 ≤ g := by
  obtain ⟨hb, -, gT, -⟩ := StrictProof.stripTick q2 nb gq
  obtain ⟨-, lo2, -, eqT⟩ := StrictProof.stripTick q2 nb (gUp gq (Nat.le_succ g))
  refine ⟨lo2, ?_, gT, eqT, by omega⟩
  have iv := strip_spec (show 1 ≤ q by linarith)
  have fx := iv.1
  have lo : Theorem6.edge (base q) (idx q) ≤ q := by
    simpa [Theorem6.edge, Theorem6.S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : q < Theorem6.edge (base q) (idx q + 1) := by
    simpa [Theorem6.edge, Theorem6.S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.2
  have gL : EnxLimit.Grid (Theorem6.edge (base q) (idx q)) g := by
    rw [← cell_edge, ← cell_low, gap_bit]
    exact gSub (gAdd (gAdd (gUp (Splits.gridF fx le_rfl) (by omega)) (gPow _ _ (by omega)))
      (gOne g)) (gPow _ _ (by omega))
  have ne : Theorem6.edge (base q) (idx q) ≠ q := fun e => nb (bottom_iff.mpr ⟨_, _, fx, e.symm⟩)
  have st := gStep gL gq (lt_of_le_of_ne lo ne)
  have hlt : bit (g+1) < 1 / 2 ^ g := by
    rw [← bit_eq, ← bit_two g]; linarith [bit_pos (g+1)]
  have lt' : Theorem6.edge (base q) (idx q) < q - bit (g+1) := by linarith
  intro bot
  obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
  have l1 := window_labels fx lt'.le (by linarith [bit_pos (g+1)])
  have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
  have hw : w = base q := l2.1.symm.trans l1.1
  have hn : n' = idx q := l2.2.symm.trans l1.2
  rw [e, hw, hn] at lt'
  exact lt_irrefl _ lt'

/-- **Carry the half tick through a strict prefix.** -/
theorem carry {q z : ℚ} {p : ℕ} (w : InteriorPrefix q p z) :
    ∀ {g : ℕ}, EnxLimit.Grid q g → p ≤ g ∧ EnxLimit.Grid z (g - p) ∧
      InteriorPrefix (q - bit (g+1)) p (z - bit (g+1-p)) := by
  induction w with
  | nil x =>
    intro g gq
    exact ⟨Nat.zero_le _, by simpa using gq, by simpa using InteriorPrefix.nil (x - bit (g+1))⟩
  | @step q d z above inside tail ih =>
    intro g gq
    obtain ⟨lo2, nb2, gT, eqT, g2⟩ := half_inside above inside gq
    obtain ⟨hd, gz, tail'⟩ := ih gT
    refine ⟨by omega, by rwa [show g - (d+1) = g - 1 - d by omega], ?_⟩
    refine .step lo2 nb2 ?_
    have e1 : bit g = bit (g - 1 + 1) := by congr 1; omega
    have e2 : g + 1 - (d+1) = g - 1 + 1 - d := by omega
    rw [eqT, e1, e2]
    exact tail'

/-- **`SuccLag`, proved.** -/
theorem succLag : SuccLag := by
  intro P v X V r n D l H k data hk kl x xarm hx A c hA hj
  obtain ⟨j0, hj0⟩ : ∃ j0, c.j = j0 + 1 := ⟨c.j - 1, by omega⟩
  rw [show c.j - 1 = j0 by omega]
  have fa := c.limit.1
  have a1 : 1 ≤ c.core := WalkAdapter.core_one c
  have fzm := Splits.sj_fus fa j0
  have zm1 : 1 ≤ Splits.sj c.core j0 := le_trans a1 (S3Core.sj_ge _ _)
  have zS : c.stage = Splits.sj c.core j0 + gapOf (Splits.sj c.core j0) := by
    rw [← c.run, hj0, sj_succ fa]
  have hz : hmax c.stage = hmax c.core + c.j := by rw [← c.run]; exact (Splits.sj_fus fa c.j).2
  have fz : IsFusible c.stage := c.lag.1
  have z1 : 1 ≤ c.stage := c.lag.2.1
  have gA : EnxLimit.Grid A k := hA ▸ (CWStart.roof_spec x k).1
  obtain ⟨hpk, gC, w'⟩ := carry c.lag.2.2 gA
  have rc := c.run_clock (by omega)
  unfold S3Core.clock at rc
  rcases Nat.eq_zero_or_pos c.i with hi0 | hi0
  · -- index zero: `α + 1 − b_{k+1−p}` is a cell of the predecessor
    rw [if_neg (by omega)] at rc
    refine ⟨c.p, k - c.p - hmax (Splits.sj c.core j0), ⟨fzm.1, zm1, ?_⟩, ?_⟩
    · have e : cellR c.stage c.i - bit (k+1-c.p) =
          cellR (Splits.sj c.core j0) (k - c.p - hmax (Splits.sj c.core j0)) := by
        rw [hi0, cell_zero, zS, ← cell_low,
          show k + 1 - c.p = hmax (Splits.sj c.core j0) + 1 +
            (k - c.p - hmax (Splits.sj c.core j0)) by omega]
      rw [← e]
      exact w'
    · unfold S3Core.clock
      rw [if_pos (by omega), if_neg (by omega)]
      omega
  · -- positive index: one more step through window i−1 of α
    rw [if_pos hi0] at rc
    obtain ⟨i0, hi⟩ : ∃ i0, c.i = i0 + 1 := ⟨c.i - 1, by omega⟩
    -- the cell C(α,i) is on grid k−p, so its index is resolved there
    have hz1 : hmax c.stage + 1 + c.i ≤ k - c.p := by
      by_contra hlt
      have g1 : EnxLimit.Grid (c.stage + gapOf c.stage + 1) (k - c.p) := by
        rw [gap_bit]
        exact gAdd (gAdd (gUp (Splits.gridF fz le_rfl) (by omega)) (gPow _ _ (by omega))) (gOne _)
      have g2 : EnxLimit.Grid (bit (hmax c.stage + 1 + c.i)) (k - c.p) := by
        have := gSub g1 gC
        rwa [← cell_low, sub_sub_cancel] at this
      rw [bit_eq, show hmax c.stage + 1 + c.i = (hmax c.stage + c.i) + 1 by ring] at g2
      exact Splits.not_grid_half _ (gUp g2 (by omega))
    have hb : bit (k+1-c.p) ≤ bit (hmax c.stage + 1 + c.i + 1) := Theorem6.bit_le (by omega)
    have w₂ := bit_two (hmax c.stage + 1 + c.i)
    have w₁ := bit_two (hmax c.stage + 1 + i0)
    have bp := bit_pos (hmax c.stage + 1 + c.i + 1)
    set q1 := cellR c.stage c.i - bit (k+1-c.p) with hq1
    have cz := cell_low c.stage c.i
    have cz0 := cell_low c.stage i0
    rw [hi] at cz w₂ hb bp
    have lo : Theorem6.edge c.stage i0 < q1 := by
      rw [← cell_edge, hq1, hi, ← cz, ← cz0]
      rw [show hmax c.stage + 1 + (i0+1) = hmax c.stage + 1 + i0 + 1 by ring] at w₂ hb ⊢
      linarith [bit_pos (hmax c.stage + 1 + i0 + 1 + 1)]
    have up : q1 < Theorem6.edge c.stage (i0+1) := by
      rw [← cell_edge, hq1, hi]; linarith [bit_pos (k+1-c.p)]
    have q2 : 2 ≤ q1 := by
      have := CWStart.cell_ge c.stage i0
      rw [cell_edge] at this
      linarith
    have nb : ¬ Bottom q1 := by
      intro bot
      obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
      have l1 := window_labels fz lo.le up
      have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
      have hw : w = c.stage := l2.1.symm.trans l1.1
      have hn : n' = i0 := l2.2.symm.trans l1.2
      rw [e, hw, hn] at lo
      exact lt_irrefl _ lo
    have hzm : hmax (Splits.sj c.core j0) + 1 + (k - c.p - 1 - hmax (Splits.sj c.core j0)) =
        k - c.p := by omega
    have e3 : bit (k - c.p) = bit (k + 1 - c.p) * 2 := by
      rw [show k + 1 - c.p = (k - c.p) + 1 by omega, bit_two]
    have E1 : (2:ℚ) ^ (hmax c.stage + 1 + (i0 + 1)) = 2 ^ (hmax c.stage + 1) * 2 ^ i0 * 2 := by
      rw [show hmax c.stage + 1 + (i0 + 1) = (hmax c.stage + 1 + i0) + 1 by ring,
        pow_succ (2:ℚ) (hmax c.stage + 1 + i0), pow_add (2:ℚ) (hmax c.stage + 1) i0]
    have Tq : T q1 = cellR (Splits.sj c.core j0) (k - c.p - 1 - hmax (Splits.sj c.core j0)) := by
      rw [T_eq (Theorem6.iv_of_edges fz lo.le up), ← cell_low, hzm, ← zS, e3, hq1, hi, ← cz]
      unfold partner
      simp only [bit_eq, Theorem6.S, gapOf]
      rw [E1]
      field_simp
      ring
    refine ⟨c.p + 1, k - c.p - 1 - hmax (Splits.sj c.core j0), ⟨fzm.1, zm1, ?_⟩, ?_⟩
    · exact StrictCharts.append w' (.step q2 nb (Tq ▸ .nil _))
    · unfold S3Core.clock
      rw [if_pos (by omega), if_pos (by omega)]
      omega

/-- **`CWSingle.SuccStage`, proved**. -/
theorem succStage : CWSingle.SuccStage := succStage_of succLag

/-- `ColumnWalk2.walk_leaves` with SuccStage proved and LimitMove, HeadLimit from `LimitMoveCell`. -/
theorem walk_leaves3 (iw : CWStart.InitialWalk) (cell : LimitMoveCell)
    (one : CWDouble.OneMove) (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble)
    (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  walk_leaves2 iw succLag cell one joint hd atL

theorem columnWalk_leaves3 (iw : CWStart.InitialWalk) (cell : LimitMoveCell)
    (one : CWDouble.OneMove) (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble)
    (atL : ColumnWalk2.HeadAtL) : WalkAdapter.ColumnWalk :=
  columnWalk_leaves2 iw succLag cell one joint hd atL

#print axioms sj_succ
#print axioms half_inside
#print axioms carry
#print axioms succLag
#print axioms succStage
#print axioms walk_leaves3
#print axioms columnWalk_leaves3

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitmove
