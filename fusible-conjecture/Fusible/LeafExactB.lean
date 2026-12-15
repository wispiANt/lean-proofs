-- `LeafExactB`: the leaf ExactB of `BoundVisit`.
module

public import Fusible.BoundVisit

@[expose] public section

/-! Visit B: the indicated limit Z is the actual stage of V.

in B the p charts are strict for V−u and reach the translate on
Z−b_{H−p}. For V an upper equality can only be last: the old affine image would be the
translate of the chart base z, whereas the next closed chart on a strictly smaller z' ends
strictly below Sz'+1 ≤ z+1. Thus p = p_*, and Z is the actual stage, also when V terminates
at a positive edge.

`ExactB` in BoundVisit.lean takes `StrictLag (V-bit H) p a i` with a, i unconstrained (that is
all `Integration.VisitB` carries). The argument uses a = Z−b_{H−p}, i = 0. Without
that datum nothing in the antecedent bounds V's stage above by Z. `ExactBT` is ExactB with the
datum; it is proved here outright. `VisitBT`/`BoundVisitT` show it plugs into the consumer.

* `lift`: a strict path from x shifted up by 0 < d ≤ one tick of x stays in its charts; an
  upper equality can only occur at the last step (`top_last`), and then the path ends at a
  positive edge of the base c with c+1 the shifted end.
* `exact_of_translate`: from the datum, V reaches Z+1 = cellR Z 0, or a positive edge of Z;
  `lag_stage` then makes Z the exact stage.
-/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ)
open Integration (Normal tail VisitA VisitB)
noncomputable section
set_option maxHeartbeats 1600000

/-- A point strictly inside a window over a base at least one is an interior point. -/
theorem inside_interior {a q : ℚ} {i : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i < q) (hi : q < Theorem6.edge a (i+1)) : 2 ≤ q ∧ ¬ Bottom q :=
  edge_interior (r := ref q a i) ⟨a, i, fa, one, lo, hi, rfl⟩

/-- Raise a strict path by 0 < d ≤ one tick of its start. Each step stays in its
closed chart with the affine image doubled shift. An upper equality before the last step is
impossible: its affine image is the chart base plus one, above the top of the next chart
(`top_last`), while the next shifted point is within one tick of that chart. -/
theorem lift {x z d : ℚ} {p k : ℕ} (w : InteriorPrefix x p z) (g : LeastGrid x k)
    (pos : 0 < d) (le : d ≤ bit k) :
    InteriorPrefix (x+d) p (z+2^p*d) ∨
      ∃ (c : ℚ) (i m : ℕ), m+1 = p ∧ StrictLag (x+d) m c (i+1) ∧ c+1 = z+2^p*d := by
  induction w generalizing k d with
  | nil y => left; simpa using InteriorPrefix.nil (y+d)
  | @step q n z above inside tail ih =>
    have e : StrictRankEdge (T q) q := of_interior above inside
    obtain ⟨-, -, right⟩ := chart_room e g.1
    obtain ⟨kpos, grid⟩ := interior_grid_step above inside g
    have dbl : 2*d ≤ bit (k-1) := by
      have hb := bit_succ (k-1)
      rw [Nat.sub_add_cancel kpos] at hb
      linarith
    have lo : Theorem6.edge e.base e.idx < q+d := by linarith [e.lower]
    have img : ref (q+d) e.base e.idx = T q + 2*d := by rw [affine, e.reference]
    have hi : q+d ≤ Theorem6.edge e.base (e.idx+1) := by linarith
    rcases hi.lt_or_eq with lt | top
    · obtain ⟨two, nb⟩ := inside_interior e.occupied e.one lo lt
      have Tq : T (q+d) = T q + 2*d := (half_open e.occupied lo.le lt).trans img
      rcases ih grid (by positivity) dbl with w' | ⟨c, i, m, hm, lag, hc⟩
      · left
        refine .step two nb ?_
        rw [Tq]
        have eq : z+2^(n+1)*d = z+2^n*(2*d) := by ring
        rw [eq]
        exact w'
      · right
        refine ⟨c, i, m+1, by omega, ⟨lag.1, lag.2.1, .step two nb (by rw [Tq]; exact lag.2.2)⟩, ?_⟩
        rw [hc, pow_succ]
        ring
    · cases tail with
      | nil =>
        right
        refine ⟨e.base, e.idx, 0, rfl, ⟨e.occupied, e.one, ?_⟩, ?_⟩
        · rw [top]
          exact .nil _
        · have h := affine_top e.base e.idx
          rw [← top, img] at h
          norm_num
          linarith
      | step two' nb' _ =>
        exfalso
        have f : StrictRankEdge (T (T q)) (T q) := of_interior two' nb'
        have hl := top_last e f
        rw [← top, img] at hl
        obtain ⟨-, -, right'⟩ := chart_room f grid.1
        linarith

theorem cell_zero (y : ℚ) : cellR y 0 = y+1 := by
  unfold cellR
  rw [pow_zero, div_one]
  ring

/-- With the datum. If V−b_H has strict lag p to the translate on
Z−b_{H−p} (index 0) and V is on a grid l ≤ H, then Z is the exact stage of V. -/
theorem exact_of_translate {P V Z : ℚ} {H l p : ℕ} (ih : IH P) (vp : V ≤ P)
    (gv : EnxLimit.Grid V l) (lH : l ≤ H) (lag : StrictLag (V-bit H) p (Z-bit (H-p)) 0)
    (b : OmegaBase) (hb : b.val = Z) : ExactOrderedOmegaDerivative b V := by
  classical
  have gH : EnxLimit.Grid (V-bit H) H := gSub (gUp gv lH) (gPow H H le_rfl)
  have ex : ∃ m, EnxLimit.Grid (V-bit H) m := ⟨H, gH⟩
  have g : LeastGrid (V-bit H) (Nat.find ex) :=
    ⟨Nat.find_spec ex, fun j lt => Nat.find_min ex lt⟩
  have kH : Nat.find ex ≤ H := Nat.find_min' ex gH
  have pk := (lag_grid lag g).1
  have fz : IsFusible Z := hb ▸ b.2.1
  have z1 : 1 ≤ Z := hb ▸ b.2.2
  have endpoint : cellR (Z-bit (H-p)) 0 + 2^p*bit H = cellR Z 0 := by
    rw [tick_scale (pk.trans kH)]
    rw [cell_zero, cell_zero]
    ring
  rcases lift lag.2.2 g (bit_pos H) (bit_le kH) with w | ⟨c, i, m, -, lagc, hc⟩
  · rw [sub_add_cancel, endpoint] at w
    exact (lag_stage ⟨fz, z1, w⟩ ih vp b).mpr hb.symm
  · rw [sub_add_cancel] at lagc
    rw [endpoint] at hc
    have cz : c = Z := by
      rw [cell_zero] at hc
      linarith
    exact (lag_stage lagc ih vp b).mpr (cz.trans hb.symm)

/-! ## The leaf with the datum, and its consumer -/

/-- ExactB with the datum: the strict lag of V−u ends at the translate on
Z−b_{H−p}, index 0. Otherwise word for word `L_boundvisit.ExactB`. -/
def ExactBT : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  ∀ {Z : ℚ} {p s k : ℕ} {b : OmegaBase},
    StrictLag (V-bit (hmax g)) p (Z-bit (hmax g-p)) 0 → Limit Z → b.val = Z →
    OrderedOmegaDerivative b V →
    CellTrace 1 (ref P v n-θ) s (cellR Z k) → hmax g-p < hmax Z+1+k →
    s+1+(hmax Z+1+k) < hmax g →
    ExactOrderedOmegaDerivative b V

/-- The leaf, proved. Only V on grid l < H (Normal), V < P and IH P are used. -/
theorem exactBT_proved : ExactBT := by
  intro C n K l D P v F g θ X V z h _ _ _ Z p s k b lag _ hb _ _ _ _
  exact exact_of_translate h.failed.ih z.belowV.le z.gridV (by have := z.deep; omega) lag b hb

/-- `Integration.VisitB` with the datum a = Z−b_{H−p}, i = 0 (Cut case 2
after removing δ = ξ). -/
def VisitBT (V R : ℚ) (H : ℕ) : Prop :=
  ∃ (Z : ℚ) (p s k : ℕ) (b : OmegaBase), StrictLag (V-bit H) p (Z-bit (H-p)) 0 ∧
    Limit Z ∧ b.val = Z ∧ OrderedOmegaDerivative b V ∧
    CellTrace 1 R s (cellR Z k) ∧ H-p < hmax Z+1+k ∧ s+1+(hmax Z+1+k) < H

theorem visitB_of_T {V R : ℚ} {H : ℕ} (h : VisitBT V R H) : VisitB V R H := by
  obtain ⟨Z, p, s, k, b, lag, lim, hb, st, tr, prec, time⟩ := h
  exact ⟨Z, Z-bit (H-p), p, 0, s, k, b, lag, lim, hb, st, tr, prec, time⟩

/-- `Integration.BoundVisit` with `VisitBT` in place of `VisitB`; conclusion unchanged. -/
def BoundVisitT : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  let R := ref P v n-θ
  VisitA (V-bit (hmax g)) R ∨ VisitBT V R (hmax g) →
  ∃ (Z b : ℚ) (p q k s i : ℕ), (∃ a j, StrictLag (V-bit (hmax g)) p a j) ∧
    1 < Z ∧ (∃ B : OmegaBase, B.val = Z ∧ ExactOrderedOmegaDerivative B V) ∧
    StrictLag R q b k ∧ CellTrace 2 (cellR b k) s (cellR Z i) ∧
    hmax g+1 ≤ hmax Z+1+i+p ∧ q+s+(hmax Z+1+i)+2 ≤ hmax g

/-- The consumer: BoundVisit_proved's own proof with ExactB replaced by the proved ExactBT.
Only VisitAStage (a sibling leaf) is left. -/
theorem boundVisitT_of (exactB : ExactBT) (visitA : L_boundvisit.VisitAStage) : BoundVisitT := by
  intro C n K l D P v F g θ X V z h eq fin lt R visit
  have ih : IH P := h.failed.ih
  have lH : l < hmax g := by have := z.deep; omega
  obtain ⟨a, p, j, lag, B, ex, b1, t, i, tr, prec, time⟩ :
      ∃ (a : ℚ) (p j : ℕ), StrictLag (V-bit (hmax g)) p a j ∧
        ∃ B : OmegaBase, ExactOrderedOmegaDerivative B V ∧ 1 < B.val ∧
        ∃ t i, CellTrace 1 R t (cellR B.val i) ∧ hmax g-p < hmax B.val+1+i ∧
          t+1+(hmax B.val+1+i) < hmax g := by
    rcases visit with vA | ⟨Z, p, s, k, b, lag, lim, hb, stage, tr, prec, time⟩
    · obtain ⟨a, i, m, p, t, lag, -⟩ := id vA
      obtain ⟨B, ex⟩ := L_boundvisit.stage_exists ih z.belowV z.infiniteV
      have b1 := L_boundvisit.stage_gt_one ih z.belowV z.gridV lH lag ex
      exact ⟨a, p, i, lag, B, ex, b1, visitA z h eq fin lt vA lag ex b1⟩
    · have ex := exactB z h eq fin lt lag lim hb stage tr prec time
      have b1 := L_boundvisit.stage_gt_one ih z.belowV z.gridV lH lag ex
      subst hb
      exact ⟨_, p, 0, lag, b, ex, b1, s, k, tr, prec, time⟩
  obtain ⟨b, q, k, s, lagR, walk, rfl⟩ := L_boundvisit.reset_lag tr B.2.1 B.2.2
  exact ⟨B.val, b, p, q, k, s, i, ⟨a, j, lag⟩, b1, ⟨B, rfl, ex⟩, lagR, walk,
    by omega, by omega⟩

theorem boundVisitT_proved (visitA : L_boundvisit.VisitAStage) : BoundVisitT :=
  boundVisitT_of exactBT_proved visitA

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb.lift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb.exact_of_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb.exactBT_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb.visitB_of_T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exactb.boundVisitT_proved
