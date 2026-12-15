-- `LeafRunWalk`: the run walk on virtual frames.
module

public import Fusible.LeafMovedRows
public import Fusible.LeafTwoArmWalk

@[expose] public section

/-! **The run walk on virtual frames.**

MovedRows (`LeafMovedRows`) splits into `MovedReach` and `MovedBounds`. Both come from the run walk: start at the entry lemma's witness, lower
γ to β and remove the two successor runs, visiting the intermediate projections `Y(γ', α')`.
Those projections are not walk states of any column, so this module gives them a carrier.

* `VFrame`: a **virtual frame**, two ordered cores `a ≥ b` with the projection (10)
  (`S3Project.Projection`), not tied to roofs. Every `Frame` gives one (`toV`) with the same Y.
* `Seg y p z q d`: a **walk segment** from the cell over y read at precision at least p to a cell
  over z at precision at least q, in at least d canonical steps with floor 2. Segments compose
  (`Seg.trans`) and weaken (`Seg.weaken`).
* `Removal f g p q`: **one removal step** between virtual frames, as arithmetic on the two
  projections (erase one binary unit `b_c` from `f.Y`, land on the run `sj g.Y I`, run down).
  `removal_step` proves it is a walk segment of at least one step with precision non-decreasing:
  it is `LeafTwoArmWalk`'s `one_segment`, walked by its `chain_walk`.
* `RunWalk f p g q d`: d removal steps chained from f to g (`runWalk_seg`).
* `run_visit`: grid visit from the head cell to an entry point at or below v, then a
  chain (the limit departure after a lag increase) and the run walk to the frame:
  a `Visit` with `K ≥ q` and time at least the step count.

The main theorems reduce `MovedReach` and `MovedBounds` to one arithmetic hypothesis each
(`RunReach`, `RunRows`): no `T`, no cells, no visits. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain chain_walk one_segment)
noncomputable section

/-! ## Virtual frames -/

/-- **A virtual frame**: a larger core `a ≥ 1` and a smaller core b
with the projection (10) at lag s and first point N. Unlike `Frame`, it is not tied to the
grid-k roofs, so it carries the intermediate projections `Y(γ', α')` of the run walk. -/
structure VFrame where
  a : ℚ
  b : OmegaBase
  a1 : 1 ≤ a
  s : ℕ
  N : ℚ
  proj : S3Project.Projection b a s N

namespace VFrame

/-- The projection `Y = (a+N)/2`. -/
def Y (f : VFrame) : ℚ := (f.a + f.N) / 2

theorem fusY (f : VFrame) : IsFusible f.Y := f.proj.2.2.2.2.2.1

theorem one_lt (f : VFrame) : 1 < f.Y := by
  have h := f.proj.2.1.1
  have := f.a1
  unfold Y; linarith

end VFrame

/-- The virtual frame of a column frame: same cores, lag and projection. -/
def toV {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) : VFrame :=
  ⟨fr.cA.core, baseOf fr.cB, WalkAdapter.core_one fr.cA, fr.s, fr.N, fr.proj⟩

theorem toV_Y {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) : (toV fr).Y = fr.Y := rfl

/-! ## Walk segments -/

/-- **A walk segment**: from the cell over y at any index with precision at least p, a
`CellTrace 2` of at least d steps reaches a cell over z with precision at least q. -/
def Seg (y : ℚ) (p : ℕ) (z : ℚ) (q d : ℕ) : Prop :=
  ∀ n, p ≤ hmax y + 1 + n →
    ∃ d' n', CellTrace 2 (cellR y n) d' (cellR z n') ∧ d ≤ d' ∧ q ≤ hmax z + 1 + n'

theorem Seg.refl (y : ℚ) (p : ℕ) : Seg y p y p 0 :=
  fun n hn => ⟨0, n, .nil _, le_rfl, hn⟩

theorem Seg.trans {x y z : ℚ} {p q r d e : ℕ} (h1 : Seg x p y q d) (h2 : Seg y q z r e) :
    Seg x p z r (d + e) := by
  intro n hn
  obtain ⟨d1, n1, t1, dd1, q1⟩ := h1 n hn
  obtain ⟨d2, n2, t2, dd2, q2⟩ := h2 n1 q1
  exact ⟨d1 + d2, n2, t1.append t2, by omega, q2⟩

theorem Seg.weaken {y z : ℚ} {p q d p' q' d' : ℕ} (h : Seg y p z q d) (pp : p ≤ p')
    (qq : q' ≤ q) (dd : d' ≤ d) : Seg y p' z q' d' := by
  intro n hn
  obtain ⟨d1, n1, t1, dd1, q1⟩ := h n (by omega)
  exact ⟨d1, n1, t1, by omega, by omega⟩

/-- Every arithmetic chain (`LeafTwoArmWalk`) is a walk segment. -/
theorem seg_of_chain {y z : ℚ} {p q d : ℕ} (ch : Chain y p z q d) : Seg y p z q d :=
  chain_walk ch

/-! ## One removal step -/

/-- **One removal step** from virtual frame f to g at precision p,
leaving precision q. Pure arithmetic on the projections: erase `b_c` from `f.Y` (c on its grid,
at most p, its last digit at a successor), landing on the run `sj g.Y I` above `g.Y`. The
precision carried is `hmax g.Y + I + 1 + (p − c)`; it does not drop (`c ≤ hmax g.Y + I + 1`).
The step takes `t = 1 + I` canonical steps (one erasure, I column moves). -/
def Removal (f g : VFrame) (p q t : ℕ) : Prop :=
  ∃ c I : ℕ, EnxLimit.Grid f.Y c ∧ c ≤ p ∧ (IsSucc f.Y → ∀ j < c, ¬ EnxLimit.Grid f.Y j) ∧
    f.Y - bit c = Splits.sj g.Y I ∧ c ≤ hmax g.Y + I + 1 ∧ q = hmax g.Y + I + 1 + (p - c) ∧
    t = 1 + I

/-- A removal step is a one-segment chain of `1 + I ≥ 1` steps (`one_segment`). -/
theorem removal_chain {f g : VFrame} {p q t : ℕ} (h : Removal f g p q t) :
    1 ≤ t ∧ Chain f.Y p g.Y q t ∧ p ≤ q := by
  obtain ⟨c, I, grid, cp, choice, shape, gain, rfl, rfl⟩ := h
  exact ⟨by omega, one_segment f.fusY grid cp choice g.fusY g.one_lt.le shape, by omega⟩

/-- **One removal step is a walk segment**: at least one canonical step, precision
non-decreasing ("precision does not drop"). -/
theorem removal_step {f g : VFrame} {p q t : ℕ} (h : Removal f g p q t) :
    Seg f.Y p g.Y q t ∧ 1 ≤ t ∧ p ≤ q := by
  obtain ⟨t1, ch, pq⟩ := removal_chain h
  exact ⟨seg_of_chain ch, t1, pq⟩

/-! ## The run walk -/

/-- **The run walk**: removal steps from virtual frame f at precision p to g at
precision q ("lower γ to β, then remove the two successor runs"), d being the total of their
canonical step counts (at least the number of removals, `runLen_walk`). -/
inductive RunWalk : VFrame → ℕ → VFrame → ℕ → ℕ → Prop
  | nil (f : VFrame) (p : ℕ) : RunWalk f p f p 0
  | step {f g h : VFrame} {p q r t d : ℕ} (rm : Removal f g p q t) (tail : RunWalk g q h r d) :
      RunWalk f p h r (d + t)

/-- **The run walk is a walk segment** of at least d steps, precision non-decreasing. -/
theorem runWalk_seg {f g : VFrame} {p q d : ℕ} (rw : RunWalk f p g q d) :
    Seg f.Y p g.Y q d ∧ p ≤ q := by
  induction rw with
  | nil f p => exact ⟨Seg.refl _ _, le_rfl⟩
  | step rm _ ih =>
    obtain ⟨s1, -, pq⟩ := removal_step rm
    obtain ⟨s2, qr⟩ := ih
    exact ⟨(s1.trans s2).weaken le_rfl le_rfl (by omega), pq.trans qr⟩

/-- **Counting**: a run walk of r removal steps takes at least r canonical steps. -/
inductive RunLen : VFrame → ℕ → VFrame → ℕ → ℕ → ℕ → Prop
  | nil (f : VFrame) (p : ℕ) : RunLen f p f p 0 0
  | step {f g h : VFrame} {p q r t d m : ℕ} (rm : Removal f g p q t) (tail : RunLen g q h r d m) :
      RunLen f p h r (d + t) (m + 1)

theorem runLen_walk {f g : VFrame} {p q d m : ℕ} (h : RunLen f p g q d m) :
    RunWalk f p g q d ∧ m ≤ d := by
  induction h with
  | nil f p => exact ⟨.nil f p, le_rfl⟩
  | step rm _ ih =>
    obtain ⟨t1, -, -⟩ := removal_chain rm
    exact ⟨.step rm ih.1, by omega⟩

/-! ## Entry and the visit -/

/-- **Grid visit from the head cell** ("on entry at or below v use grid visit from v")
to any fusible entry point `1 ≤ x ≤ v` on a grid at most M, at precision at least M. -/
theorem entry_visit {v x : ℚ} (fv : IsFusible v) (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v)
    (n : ℕ) {g : ℕ} (gx : EnxLimit.Grid x g) (gM : g ≤ M v n) :
    ∃ d m, CellTrace 2 (cellR v n) d (cellR x m) ∧ M v n ≤ hmax x + 1 + m := by
  obtain ⟨d, m, tr, hp, -⟩ :=
    grid_visit_trace fx fv (by linarith) xv n g gx (by unfold M at gM; omega)
  exact ⟨d, m, tr.lower (by linarith), by unfold M; omega⟩

/-- **The visit along the run walk.** Grid visit from the head cell to the entry x, a chain from
x at precision M to a virtual frame f (empty, or the limit departure after a lag increase), then the run walk from f to the frame: a visit to Y at precision at least q and
time at least the chain and run step counts. -/
theorem run_visit {P v X V : ℚ} {H k : ℕ} (fv : IsFusible v) (fr : Frame P v X V H k) (n : ℕ)
    {x : ℚ} {g : ℕ} {f : VFrame} {p0 d0 q d : ℕ} (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v)
    (gx : EnxLimit.Grid x g) (gM : g ≤ M v n) (ch : Chain x (M v n) f.Y p0 d0)
    (rw : RunWalk f p0 (toV fr) q d) :
    ∃ K dd : ℕ, Visit v (cellR v n) fr.Y K (dd : ℤ) ∧ q ≤ K ∧ d0 + d ≤ dd := by
  obtain ⟨d1, m, t1, hm⟩ := entry_visit fv fx x1 xv n gx gM
  have sg : Seg x (M v n) fr.Y q (d0 + d) := (seg_of_chain ch).trans (runWalk_seg rw).1
  obtain ⟨d2, n2, t2, dd2, q2⟩ := sg m hm
  exact ⟨hmax fr.Y + 1 + n2, d1 + d2,
    ⟨cellR v n, 0, d1 + d2, 0, n2, .nil _, t1.append t2, rfl, by simp, Or.inl rfl⟩,
    q2, by omega⟩

/-! ## The rows as arithmetic in (K, d₀) -/

/-- **MovedRows' conjuncts at precision K and time d₀**, written out
from `State.Level` and `State.τ` for the frame's fields. -/
def Rows {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) (K : ℕ)
    (d0 : ℤ) : Prop :=
  ((e ≤ (K : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e ≤ (K : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ)) ∨
    (e - 1 ≤ (K : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e ≤ (K : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ) ∧
      S3Core.Eligible fr.cA.core) ∨
    (e ≤ (K : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e - 1 ≤ (K : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ) ∧
      S3Core.Eligible fr.cB.core)) ∧
  (D ≤ hmax v + n → 1 ≤ d0 + (K : ℤ) - (k : ℕ) - (fr.cA.j : ℕ) - (fr.cB.j : ℕ)) ∧
  (hmax v + n < D →
    (e = 0 → 0 ≤ d0 + (K : ℤ) - (k : ℕ) - (fr.cA.j : ℕ) - (fr.cB.j : ℕ)) ∧
    (e = 1 → 2 ≤ d0 + (K : ℤ) - (k : ℕ) - (fr.cA.j : ℕ) - (fr.cB.j : ℕ)))

/-- `Rows` is exactly MovedRows' conjuncts for the state of any visit at (K, d₀). -/
theorem rows_state {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {R : ℚ} {n D K : ℕ}
    {d0 : ℤ} (w : Visit v R fr.Y K d0) (e : ℤ) :
    Rows fr n D e K d0 ↔
      ((fr.toState w).Level e ∧
        (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
        (hmax v + n < D → (e = 0 → 0 ≤ (fr.toState w).τ) ∧ (e = 1 → 2 ≤ (fr.toState w).τ))) :=
  Iff.rfl

/-- The rows only improve with precision and time. -/
theorem Rows.mono {P v X V : ℚ} {H k : ℕ} {fr : Frame P v X V H k} {n D : ℕ} {e : ℤ}
    {K K' : ℕ} {d0 d0' : ℤ} (h : Rows fr n D e K d0) (hK : K ≤ K') (hd : d0 ≤ d0') :
    Rows fr n D e K' d0' := by
  obtain ⟨lv, t1, t2⟩ := h
  refine ⟨?_, fun h => by have := t1 h; omega,
    fun h => ⟨fun h0 => by have := (t2 h).1 h0; omega, fun h1 => by have := (t2 h).2 h1; omega⟩⟩
  rcases lv with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)

/-! ## The named inputs and the main theorems -/

/-- **Named input `RunReach`**. Binders exactly those of `MovedReach`. There is an
entry point x with `1 ≤ x ≤ v` on a grid at most M (the first position at or below v of the run
walk from the entry lemma's witness `Y_* = (α+Z)/2`, after the ignored steps above v), a chain from x at precision M to a virtual frame f (empty, or the limit
departure after a lag increase), and a run walk from f to the frame's virtual frame. Pure
arithmetic on bases: no `T`, no cells, no visits. -/
def RunReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ RunWalk f p0 (toV fr) q d

/-- **Named input `RunRows`**. `RunReach` together with the count: the
precision q and step count `d₀ + d` tracked along that walk already meet the rows
("d₀ ≥ −1 + j_A + j_B − h₀, τ ≥ M−1−k+K−M−h₀" and the three margin bullets). -/
def RunRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ RunWalk f p0 (toV fr) q d ∧
    Rows fr n D e q ((d0 + d : ℕ) : ℤ)

theorem runReach_of_rows (h : RunRows) : RunReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, rw, -⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, rw⟩

/-- **MovedReach from the run walk**. -/
theorem movedReach_of_run (h : RunReach) : MovedReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, rw⟩ := h data hk fr e he hY
  obtain ⟨K, dd, w, -, -⟩ := run_visit data.fv fr n fx x1 xv gx gM ch rw
  exact ⟨K, dd, w⟩

/-- **MovedBounds from the run walk**. Any visit to Y is the run walk's visit
(`CWSingle.visit_det`), whose precision and time are at least the tracked q and `d₀ + d`. -/
theorem movedBounds_of_run (h : RunRows) : MovedBounds := by
  intro P v X V r n D l H data k hk fr e he hY K dd w
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, rw, rows⟩ := h data hk fr e he hY
  obtain ⟨K', dd', w', qK, ddd⟩ := run_visit data.fv fr n fx x1 xv gx gM ch rw
  obtain ⟨hK, hd⟩ := CWSingle.visit_det (fusY fr) w w' (by positivity) (by positivity)
  have hd' : dd = dd' := by exact_mod_cast hd
  subst hK hd'
  exact (rows_state fr w e).mp (rows.mono qK (by exact_mod_cast ddd))

/-- **MovedRows from the run walk**. -/
theorem movedRows_of_run (h : RunRows) : MovedRows :=
  movedRows_of_parts (movedReach_of_run (runReach_of_rows h)) (movedBounds_of_run h)

/-- **Plug-in:** HeadWalk from HeadRow and the run walk. -/
theorem headWalk_of_run (hr : HeadRow) (h : RunRows) : HeadWalk :=
  headWalk_split hr (movedReach_of_run (runReach_of_rows h)) (movedBounds_of_run h)

/-- **Plug-in:** `ColumnWalk2`'s walk with the moved rows from the run walk. -/
theorem walk_of_run (hr : HeadRow) (h : RunRows) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_split hr (movedReach_of_run (runReach_of_rows h)) (movedBounds_of_run h)
    succ lim one joint hl hd atL

/-! ## Sanity: the compiled grid case is an instance -/

/-- Moved-rows' grid case is the empty run walk: entry at Y itself. So `RunReach`
asks nothing beyond the argument where `LeafMovedRows` already proved reach. -/
theorem runReach_grid {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n : ℕ)
    (Yv : fr.Y ≤ v) {g : ℕ} (gY : EnxLimit.Grid fr.Y g) (gM : g ≤ M v n) :
    ∃ (x : ℚ) (g' : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
      IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g' ∧ g' ≤ M v n ∧
      Chain x (M v n) f.Y p0 d0 ∧ RunWalk f p0 (toV fr) q d :=
  ⟨fr.Y, g, toV fr, M v n, 0, M v n, 0, fusY fr, (Y_gt_one fr).le, Yv, gY, gM,
    Chain.nil _ _, RunWalk.nil _ _⟩

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.VFrame.fusY
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.VFrame.one_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.toV_Y
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.Seg.trans
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.Seg.weaken
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.seg_of_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.removal_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.removal_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.runWalk_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.runLen_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.entry_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.run_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.rows_state
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.Rows.mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.runReach_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.movedReach_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.movedBounds_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.movedRows_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.headWalk_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.walk_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk.runReach_grid

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_runwalk
