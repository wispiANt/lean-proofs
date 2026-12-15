-- `LeafRunArith`: base arithmetic of the run walk.
module

public import Fusible.LeafRunWalk

@[expose] public section

/-! **The run walk's base arithmetic.**

`LeafRunWalk` reduced `MovedReach`/`MovedBounds` to `RunReach`/`RunRows`, whose removal
steps are equations on projections `f.Y − bit c = sj g.Y I`. This module derives those equations
from moves of the cores, as the argument states them:

* `disp_formula`: the fixed-lag displacement formula `Y = a + (b+1−T^s a)/2^(s+1)` from (10).
* `T_affine`, `iter_affine`: T has slope 2 inside one cell, so `T^s` has slope `2^s` while two
  points share cells along their first s iterates (`CellsAgree`). At lag 0 this is vacuous.
* `fixed_lag_shift`: at a fixed lag, with agreeing cells, a shift of the larger argument is halved
  in Y and a shift of the smaller one is divided by `2^(s+1)`.
* `CoreShift`: one bit removed from one core at fixed lag; `coreShift_Y` gives the Y drop.
  `sj_succ_sub` says each successor-run step of a core is one bit, so removing a run is a sequence
  of `CoreShift`s.
* `ShiftWalk`: core shifts chained with the Y-level side conditions (`ShiftOK`); `shiftWalk_run`
  compiles it into `LeafRunWalk`'s `RunWalk`. `shiftOK_fine` discharges the grid and gain conditions
  for a non-successor Y on the next coarser grid.
* `ShiftReach`/`ShiftRows`: RunReach/RunRows with the run walk given as core shifts; they imply
  RunReach/RunRows and hence MovedRows. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk
noncomputable section

/-! ## The displacement formula -/

/-- **Displacement formula** of (10): `Y = a + (b+1−x)/2^(s+1)` with `x = T^s a`. -/
theorem disp_formula (f : VFrame) :
    f.Y = f.a + (f.b.val + 1 - T^[f.s] f.a) / 2 ^ (f.s + 1) := by
  have hN : f.N - f.a = (f.b.val + 1 - T^[f.s] f.a) / 2 ^ f.s := f.proj.2.2.2.2.1
  unfold VFrame.Y
  rw [pow_succ, ← div_div, ← hN]
  ring

/-- T has slope 2 inside one cell: same base and same index. -/
theorem T_affine {x y : ℚ} (hb : base x = base y) (hi : idx x = idx y) :
    T x - T y = 2 * (x - y) := by
  unfold T
  rw [hi, hb]
  unfold partner
  ring

/-- x and y lie in the same cell at each of their first s iterates. -/
def CellsAgree (s : ℕ) (x y : ℚ) : Prop :=
  ∀ i < s, base (T^[i] x) = base (T^[i] y) ∧ idx (T^[i] x) = idx (T^[i] y)

theorem cellsAgree_zero (x y : ℚ) : CellsAgree 0 x y := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem cellsAgree_self (s : ℕ) (x : ℚ) : CellsAgree s x x := fun _ _ => ⟨rfl, rfl⟩

/-- `T^s` has slope `2^s` along agreeing cells. -/
theorem iter_affine : ∀ {s : ℕ} {x y : ℚ}, CellsAgree s x y →
    T^[s] x - T^[s] y = 2 ^ s * (x - y)
  | 0, x, y, _ => by simp
  | s + 1, x, y, h => by
    have h0 := h 0 (Nat.succ_pos s)
    have t : CellsAgree s (T x) (T y) := fun i hi => by
      have := h (i + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iter_affine t,
      T_affine (x := x) (y := y) h0.1 h0.2, pow_succ]
    ring

/-- **Fixed-lag shift**: at a fixed lag, with the larger arguments in agreeing
cells, a shift of the larger argument is halved in Y and a shift of the smaller one is divided
by `2^(s+1)`. -/
theorem fixed_lag_shift {f g : VFrame} (hs : f.s = g.s) (ca : CellsAgree g.s f.a g.a) :
    f.Y - g.Y = (f.a - g.a) / 2 + (f.b.val - g.b.val) / 2 ^ (g.s + 1) := by
  have hx : T^[g.s] f.a = T^[g.s] g.a + 2 ^ g.s * (f.a - g.a) := by
    have := iter_affine ca; linarith
  rw [disp_formula f, disp_formula g, hs, hx]
  have p : (0:ℚ) < 2 ^ g.s := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- At lag zero (order crossings) the shift needs no cell condition. -/
theorem lag_zero_shift {f g : VFrame} (hf : f.s = 0) (hg : g.s = 0) :
    f.Y - g.Y = (f.a - g.a) / 2 + (f.b.val - g.b.val) / 2 := by
  have h := fixed_lag_shift (hf.trans hg.symm) (by rw [hg]; exact cellsAgree_zero _ _)
  rw [hg] at h
  simpa using h

/-! ## One bit off one core -/

/-- **A core shift**: one bit `bit e` comes off the larger core (same
smaller core, same lag, agreeing cells) or off the smaller core (same larger core, same lag).
The index is the Y-level bit that comes off (`coreShift_Y`). -/
inductive CoreShift : VFrame → VFrame → ℕ → Prop
  | larger {f g : VFrame} {e : ℕ} (hb : f.b = g.b) (hs : f.s = g.s) (ca : CellsAgree g.s f.a g.a)
      (ha : f.a - g.a = bit e) : CoreShift f g (e + 1)
  | smaller {f g : VFrame} {e : ℕ} (ha : f.a = g.a) (hs : f.s = g.s)
      (hb : f.b.val - g.b.val = bit e) : CoreShift f g (e + g.s + 1)

/-- A core shift removes exactly one bit from Y. -/
theorem coreShift_Y {f g : VFrame} {c : ℕ} (h : CoreShift f g c) : f.Y - g.Y = bit c := by
  cases h with
  | larger hb hs ca ha =>
    rw [fixed_lag_shift hs ca, ha, hb, sub_self, zero_div, add_zero, Theorem6.bit_succ]
  | @smaller e ha hs hb =>
    rw [fixed_lag_shift hs (by rw [ha]; exact cellsAgree_self _ _), ha, hb, sub_self, zero_div,
      zero_add]
    rw [show e + g.s + 1 = e + (g.s + 1) by omega]
    simp only [bit, pow_add]
    field_simp

/-- **One step of a successor run is one bit**: `sj x (j+1) − sj x j = b_{h(x)+j+1}`.
So removing a run of a core is a sequence of `CoreShift`s. -/
theorem sj_succ_sub (x : ℚ) (j : ℕ) :
    Splits.sj x (j + 1) - Splits.sj x j = bit (hmax x + j + 1) := by
  unfold Splits.sj
  rw [show hmax x + j + 1 = (hmax x + 1) + j by omega]
  simp only [bit, pow_add, pow_succ]
  field_simp
  ring

theorem sj_zero (x : ℚ) : Splits.sj x 0 = x := by
  unfold Splits.sj; simp

/-! ## Side conditions and the removal step -/

/-- **Side conditions of a one-bit removal on Y**: Y on grid c, c within
precision, c the least grid if Y is a successor, and precision does not drop. -/
def ShiftOK (f g : VFrame) (p c : ℕ) : Prop :=
  EnxLimit.Grid f.Y c ∧ c ≤ p ∧ (IsSucc f.Y → ∀ j < c, ¬ EnxLimit.Grid f.Y j) ∧
    c ≤ hmax g.Y + 1

/-- A one-bit drop of Y with its side conditions is a removal step of one canonical step. -/
theorem removal_bit {f g : VFrame} {p c : ℕ} (hY : f.Y - g.Y = bit c) (ok : ShiftOK f g p c) :
    Removal f g p (hmax g.Y + 1 + (p - c)) 1 := by
  obtain ⟨gr, cp, ch, gain⟩ := ok
  exact ⟨c, 0, gr, cp, ch, by rw [sj_zero]; linarith, by omega, by omega, by omega⟩

/-- **Grid and gain for free off a successor**: if Y is not a successor and lies on the
next coarser grid c, dropping `bit (c+1)` meets every side condition; the landing has height
above c, so precision does not drop. -/
theorem shiftOK_fine {f g : VFrame} {p c : ℕ} (hY : f.Y - g.Y = bit (c + 1))
    (gc : EnxLimit.Grid f.Y c) (ns : ¬ IsSucc f.Y) (cp : c + 1 ≤ p) : ShiftOK f g p (c + 1) := by
  refine ⟨gUp gc (by omega), cp, fun h => absurd h ns, ?_⟩
  by_contra hlt
  have gg := Splits.gridF g.fusY (show hmax g.Y ≤ c by omega)
  have d := gSub gc gg
  rw [hY] at d
  exact Splits.not_grid_half c d

/-! ## Walks of core shifts -/

/-- **The run walk as core moves**: one-bit core shifts at fixed lag, each with its
Y-level side conditions, from f at precision p to g at precision q in d steps. -/
inductive ShiftWalk : VFrame → ℕ → VFrame → ℕ → ℕ → Prop
  | nil (f : VFrame) (p : ℕ) : ShiftWalk f p f p 0
  | step {f g h : VFrame} {p r d c : ℕ} (sh : CoreShift f g c) (ok : ShiftOK f g p c)
      (tail : ShiftWalk g (hmax g.Y + 1 + (p - c)) h r d) : ShiftWalk f p h r (d + 1)

/-- **Core shifts compile into the run walk.** -/
theorem shiftWalk_run {f g : VFrame} {p q d : ℕ} (w : ShiftWalk f p g q d) : RunWalk f p g q d := by
  induction w with
  | nil f p => exact .nil f p
  | step sh ok _ ih => exact .step (removal_bit (coreShift_Y sh) ok) ih

/-- Intermediate virtual frames exist (with (10)): any occupied `a ≥ b` below an
occupied stage-b witness `B ≤ P` has a virtual frame, under IH P (`S3Project.projection`). -/
theorem vframe_exists {P : ℚ} (ih : IH P) (b : OmegaBase) {a B : ℚ} (fa : IsFusible a)
    (ba : b.val ≤ a) (aB : a < B) (BP : B ≤ P) (wB : OrderedOmegaDerivative b B) :
    ∃ f : VFrame, f.a = a ∧ f.b = b ∧ f.N ≤ B := by
  obtain ⟨s, N, pr, NB⟩ := S3Project.projection ih b fa ba aB BP wB
  exact ⟨⟨a, b, b.2.2.trans ba, s, N, pr⟩, rfl, rfl, NB⟩

/-! ## The named inputs in core form and the main theorems -/

/-- **Named input `ShiftReach`**: `RunReach` with the run walk given as one-bit
core shifts at fixed lag (lower γ to β, remove the two successor runs), each with
its Y-level side conditions. The entry lemma's witness and the entry point are as in
`RunReach`. -/
def ShiftReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ ShiftWalk f p0 (toV fr) q d

/-- **Named input `ShiftRows`**: `ShiftReach` with the rows met at the tracked
precision and step count, as in `RunRows`. -/
def ShiftRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ ShiftWalk f p0 (toV fr) q d ∧
    Rows fr n D e q ((d0 + d : ℕ) : ℤ)

theorem runReach_of_shift (h : ShiftReach) : RunReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, shiftWalk_run w⟩

theorem runRows_of_shift (h : ShiftRows) : RunRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w, rows⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, shiftWalk_run w, rows⟩

/-- **MovedReach from core shifts**. -/
theorem movedReach_of_shift (h : ShiftReach) : MovedReach :=
  movedReach_of_run (runReach_of_shift h)

/-- **MovedRows from core shifts**. -/
theorem movedRows_of_shift (h : ShiftRows) : MovedRows :=
  movedRows_of_run (runRows_of_shift h)

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.disp_formula
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.T_affine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.iter_affine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.fixed_lag_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.lag_zero_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.coreShift_Y
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.sj_succ_sub
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.sj_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.removal_bit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.shiftOK_fine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.shiftWalk_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.vframe_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.runReach_of_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.runRows_of_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.movedReach_of_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith.movedRows_of_shift

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runarith
