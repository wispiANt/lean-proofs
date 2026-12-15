-- `BoundVisit`: the `Integration` slot BoundVisit, proved under
-- two named hypotheses.
module

public import Fusible.Integration
public import Fusible.ExactOmegaHeight

@[expose] public section

/-! The common visit bound (21).

What is proved here, for both exits of (Visit A, Visit B):
* the strict lag p of V−u is the one the visit carries;
* V has an exact ordered stage, and every exact stage of V is above 1 (stage 1 would make V exact omega and V−u finite, ExactOmegaHeight, using that V is on
  grid l < H);
* "reset q to the strict lag of R": any trace of R above 1 that reaches a pure cell over a base
  at least 1 splits into R's strict lag q to a pure cell (b,k) and a floor-2 walk of s steps
  from that cell, with q+s the trace length;
* the arithmetic of (21) from M₁ > H−p and t+1+M₁ < H, with t = q+s.

This module takes two hypotheses.
* `ExactB`: in Visit B the indicated limit Z is V's exact stage.
* `VisitAStage`: in Visit A, R visits the exact stage Z of V at precision
  M₁ > H−p, at a step t with t+1+M₁ < H. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open Integration (Normal tail VisitA VisitB)
noncomputable section
set_option maxHeartbeats 1600000

/-! ## Named hypotheses -/

/-- In Visit B the p charts of V−u reach the
translate on Z−b_{H−p}; for V an upper equality can only be last, so V descends to the pure
cell on Z and Z is the *actual* stage of V. Integration's `VisitB` keeps only the ordered stage
`OrderedOmegaDerivative b V`; this hypothesis asks that it be exact. -/
def ExactB : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  ∀ {Z a : ℚ} {p i s k : ℕ} {b : OmegaBase},
    StrictLag (V-bit (hmax g)) p a i → Limit Z → b.val = Z → OrderedOmegaDerivative b V →
    CellTrace 1 (ref P v n-θ) s (cellR Z k) → hmax g-p < hmax Z+1+k →
    s+1+(hmax Z+1+k) < hmax g →
    ExactOrderedOmegaDerivative b V

/-- In Visit A pull (20) back to the first pure
base of V−u; with j = H−p the cell is Z+1−b_j. At a successor stage Z = S a the positive-index
visit to a comes via Z at precision M₁ > j; at a limit stage a skip over Z or a departure from Z
at precision ≤ j lands at or below a at index zero, so Z is visited at M₁ > j, and erasure on
grid j (CellErasure) with (20) gives H = p+j > t+1+M₁. Here Z is the exact stage of V
(already shown above 1) and p the strict lag of V−u. -/
def VisitAStage : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  VisitA (V-bit (hmax g)) (ref P v n-θ) →
  ∀ {a : ℚ} {p j : ℕ} {B : OmegaBase},
    StrictLag (V-bit (hmax g)) p a j → ExactOrderedOmegaDerivative B V → 1 < B.val →
    ∃ t i, CellTrace 1 (ref P v n-θ) t (cellR B.val i) ∧ hmax g-p < hmax B.val+1+i ∧
      t+1+(hmax B.val+1+i) < hmax g

/-! ## Traces above one -/

/-- T decreases above one, so a trace above one ends at its least value. -/
theorem bv_end_le {f x z : ℚ} {d : ℕ} (f1 : 1 ≤ f) (w : CellTrace f x d z) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step hx _ ih => exact ih.trans (T_lt (f1.trans hx)).le

/-- A trace above one that ends at or above two stays at or above two. -/
theorem bv_two {x z : ℚ} {d : ℕ} (w : CellTrace 1 x d z) (z2 : 2 ≤ z) :
    CellTrace 2 x d z := by
  revert z2
  induction w with
  | nil => intro _; exact .nil _
  | step hx tail ih =>
    intro z2
    have e := bv_end_le le_rfl tail
    have lt := T_lt hx
    exact .step (by linarith) (ih z2)

theorem bv_split {f x z : ℚ} {q s : ℕ} (w : CellTrace f x (q+s) z) :
    CellTrace f x q (T^[q] x) ∧ CellTrace f (T^[q] x) s z := by
  induction q generalizing x with
  | zero => exact ⟨.nil _, by simpa using w⟩
  | succ q ih =>
    rw [Nat.succ_add] at w
    cases w with
    | step hx tail =>
      obtain ⟨head, rest⟩ := ih tail
      rw [Function.iterate_succ_apply]
      exact ⟨.step hx head, rest⟩

theorem bv_cell_ge (y : ℚ) (n : ℕ) : y+1 ≤ cellR y n := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
  unfold cellR
  linarith

/-- Reset q to the strict lag of R. A trace of R above one reaching a pure cell
over a base at least one first meets a bottom after its strict lag q, at a pure cell (b,k) with
b ≥ 1, and continues from there above two for the remaining s steps. -/
theorem reset_lag {R Z : ℚ} {t i : ℕ} (w : CellTrace 1 R t (cellR Z i)) (fz : IsFusible Z)
    (z1 : 1 ≤ Z) :
    ∃ (b : ℚ) (q k s : ℕ), StrictLag R q b k ∧ CellTrace 2 (cellR b k) s (cellR Z i) ∧
      q+s = t := by
  have c2 : 2 ≤ cellR Z i := by linarith [bv_cell_ge Z i]
  have w₂ := bv_two w c2
  have last : Bottom (T^[t] R) := by rw [w.at_end]; exact cell_bottom fz i
  have ex : ∃ d, Bottom (T^[d] R) := ⟨t, last⟩
  classical
  obtain ⟨q, hq, qmin⟩ : ∃ q, Bottom (T^[q] R) ∧ ∀ d < q, ¬ Bottom (T^[d] R) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun d h => Nat.find_min ex h⟩
  have qt : q ≤ t := le_of_not_gt fun lt => qmin t lt last
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le qt
  obtain ⟨head, rest⟩ := bv_split w₂
  have pre : InteriorPrefix R q (T^[q] R) := prefix_iff.mpr ⟨head, qmin⟩
  obtain ⟨b, k, fb, e⟩ := bottom_iff.mp hq
  have e' : T^[q] R = cellR b k := e
  have top : 2 ≤ T^[q] R := c2.trans (bv_end_le (by norm_num) rest)
  have b1 : 1 ≤ b := by
    by_contra! small
    have sb : S b ≤ 1 :=
      le_of_not_gt (fun above => (succ_eq fb).2 1 R2.one_fus ⟨small, above⟩)
    have val : T^[q] R = S b+1-gapOf b/2^k := e
    have pos : 0 < gapOf b/2^k := div_pos (gapOf_pos b) (by positivity)
    linarith
  rw [e'] at pre rest
  exact ⟨b, q, k, s, ⟨fb, b1, pre⟩, rest, rfl⟩

/-! ## The stage of V -/

/-- Under IH every Ω point below P has an exact ordered stage. -/
theorem stage_exists {P x : ℚ} (ih : IH P) (xp : x < P) (r : InfiniteLeftRank x) :
    ∃ B : OmegaBase, ExactOrderedOmegaDerivative B x := by
  obtain ⟨w, hw⟩ :=
    orderedOmegaDerivative_profile_exists (fun y fy lt => ih y fy (lt.trans xp)) r
  refine ⟨w, (hw w).mpr le_rfl, fun o => ?_⟩
  have le := (hw _).mp o
  have lt : w.val < (omegaBaseSucc w).val := lt_add_of_pos_right _ (gapOf_pos _)
  exact absurd le (not_le.mpr lt)

/-- An exact stage of V is above one. Stage one would make V
exact omega; V is on grid l < H, so V−b_H is a finer tick of V and has finite rank
(ExactOmegaHeight), against the strict lag of V−u. -/
theorem stage_gt_one {P V a : ℚ} {H l p j : ℕ} (ih : IH P) (vp : V < P)
    (gv : EnxLimit.Grid V l) (lH : l < H) (lag : StrictLag (V-bit H) p a j)
    {B : OmegaBase} (ex : ExactOrderedOmegaDerivative B V) : 1 < B.val := by
  have inf : InfiniteLeftRank (V-bit H) := by
    let A : OmegaBase := ⟨a, lag.1, lag.2.1⟩
    exact ((lag_stage lag ih (by linarith [bit_pos H]) A).mpr rfl).1.infinite
  rcases B.2.2.lt_or_eq with gt | one
  · exact gt
  exfalso
  have fV : IsFusible V := ex.1.infinite 0
  have v2 : 2 < V := by linarith [infinite_left_rank_ge_two inf, bit_pos H]
  have hB : B = omegaBaseOne := Subtype.ext one.symm
  have rank : ExactOmega V := by
    refine ⟨ex.1.infinite, fun acc => ex.2 ?_⟩
    rw [orderedOmegaDerivative_succ_iff]
    refine ⟨acc.1, fun t tv => ?_⟩
    obtain ⟨y, ty, yv, ry⟩ := acc.2 t tv
    refine ⟨y, ty, yv, ?_⟩
    rw [hB]
    exact (orderedOmegaDerivative_one_iff y).mpr ry
  obtain ⟨d, gd⟩ := least_exists fV
  have dl : d ≤ l := le_of_not_gt fun lt => gd.2 _ lt gv
  obtain ⟨r, -, no, -⟩ := earlier_exact_omega_finer_tick_rank (m := H) ih v2 vp rank gd (by omega)
  exact no (inf (r+1))

/-! ## The slot -/

/-- Integration's BoundVisit ((21)), from the two named hypotheses. -/
theorem BoundVisit_proved (exactB : ExactB) (visitA : VisitAStage) : Integration.BoundVisit := by
  intro C n K l D P v F g θ X V z h eq fin lt R visit
  have ih : IH P := h.failed.ih
  have lH : l < hmax g := by have := z.deep; omega
  -- One exit gives: the strict lag of V−u, an exact stage B > 1 of V, and a trace of R to B.
  obtain ⟨a, p, j, lag, B, ex, b1, t, i, tr, prec, time⟩ :
      ∃ (a : ℚ) (p j : ℕ), StrictLag (V-bit (hmax g)) p a j ∧
        ∃ B : OmegaBase, ExactOrderedOmegaDerivative B V ∧ 1 < B.val ∧
        ∃ t i, CellTrace 1 R t (cellR B.val i) ∧ hmax g-p < hmax B.val+1+i ∧
          t+1+(hmax B.val+1+i) < hmax g := by
    rcases visit with vA | ⟨Z, a, p, i, s, k, b, lag, lim, hb, stage, tr, prec, time⟩
    · obtain ⟨a, i, m, p, t, lag, -⟩ := id vA
      obtain ⟨B, ex⟩ := stage_exists ih z.belowV z.infiniteV
      have b1 := stage_gt_one ih z.belowV z.gridV lH lag ex
      exact ⟨a, p, i, lag, B, ex, b1, visitA z h eq fin lt vA lag ex b1⟩
    · have ex := exactB z h eq fin lt lag lim hb stage tr prec time
      have b1 := stage_gt_one ih z.belowV z.gridV lH lag ex
      subst hb
      exact ⟨a, p, i, lag, b, ex, b1, s, k, tr, prec, time⟩
  obtain ⟨b, q, k, s, lagR, walk, rfl⟩ := reset_lag tr B.2.1 B.2.2
  exact ⟨B.val, b, p, q, k, s, i, ⟨a, j, lag⟩, b1, ⟨B, rfl, ex⟩, lagR, walk,
    by omega, by omega⟩

end

end FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit.BoundVisit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit.reset_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit.stage_gt_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_boundvisit.stage_exists
