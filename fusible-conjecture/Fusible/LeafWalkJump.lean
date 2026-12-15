-- `LeafWalkJump` rebuilds PlanReach and PlanRows for walks with mid-walk lag jumps.
module

public import Fusible.LeafWalkPlan

@[expose] public section

/-! **Walks with lag jumps.**

`LeafWalkPlan` built the run walk as an `AWalk`: one-bit core shifts only, with one fixed
lag s₁ on the whole smaller run (its `lag` field). The argument allows a lag increase mid-walk
 and handles it by a reset: "Visit it from v … The resulting precision is
≥ 2M − s_current + 2", "At a lag increase use the separate reset bound above". This module:

* `Reach v n y p d`: the canonical walk from the head cell over v reaches the cell over y at
  precision at least p after at least d steps. `reach_entry` (grid visit + entry chain),
  `Reach.seg`, `reach_visit` (a Reach is a `Visit` at the head cell).
* `JWalk v n f p c g q c'`: `LeafRunWalk` steps from frame f (tracked precision p, count c) to g
  (precision q, count c'). Constructors: the two aligned one-bit shifts (as in `AWalk`, the
  alignment read at the tracked precision), **`jump`** (any `Seg` from the old cell: its
  precision and step count are carried), **`reset`** (a fresh `Reach` from v to the new frame:
  its own precision and count replace the old ones) and `drop` (weaken).
  `jwalk_reach` is the semantics. `awalk_jwalk` embeds every `AWalk` (with `L ≤ p`).
* `JAlignReach`/`JAlignRows`: the consumers' inputs with a `JWalk`; they give MovedReach,
  MovedBounds, MovedRows, HeadWalk and Integration.Walk. `jAlignRows_of_align` shows they ask no
  more than `AlignRows`.
* No fixed lag: `smaller_frames_free` builds the smaller run's frames `(α, S^i b)` each with its own
  lag; `lag_mono` shows the lag can only increase as the smaller core goes down, so a lag change
  on the run is exactly an increase (a jump point).
* `RunStep`: one step of either run is an aligned one-bit removal (same lag, last-digit erasure),
  a `jump`, or a `reset`. `WalkPlanJ` carries the steps and the explicit tracked
  precision/count sequences; `planJ_walk` builds the walk to the frame; `PlanReachJ`/`PlanRowsJ`
  and the plug-ins replace PlanReach/PlanRows. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan
noncomputable section

/-! ## 1. Reach from the head cell -/

/-- **Reach**: from the head cell over v (index n) a `CellTrace 2` of at least d steps reaches a
cell over y with precision at least p. -/
def Reach (v : ℚ) (n : ℕ) (y : ℚ) (p d : ℕ) : Prop :=
  ∃ d' m, CellTrace 2 (cellR v n) d' (cellR y m) ∧ d ≤ d' ∧ p ≤ hmax y + 1 + m

theorem Reach.weaken {v y : ℚ} {n p d p' d' : ℕ} (h : Reach v n y p d) (pp : p' ≤ p)
    (dd : d' ≤ d) : Reach v n y p' d' := by
  obtain ⟨d1, m, t, h1, h2⟩ := h
  exact ⟨d1, m, t, by omega, by omega⟩

theorem Reach.seg {v y z : ℚ} {n p d q t : ℕ} (h : Reach v n y p d) (sg : Seg y p z q t) :
    Reach v n z q (d + t) := by
  obtain ⟨d1, m, t1, h1, h2⟩ := h
  obtain ⟨d2, n2, t2, dd, qq⟩ := sg m h2
  exact ⟨d1 + d2, n2, t1.append t2, by omega, qq⟩

/-- **Entry**: grid visit from the head cell to x ≤ v on a grid at most M, then the
entry chain. -/
theorem reach_entry {v x y : ℚ} (fv : IsFusible v) (n : ℕ) {g p0 d0 : ℕ} (fx : IsFusible x)
    (x1 : 1 ≤ x) (xv : x ≤ v) (gx : EnxLimit.Grid x g) (gM : g ≤ M v n)
    (ch : Chain x (M v n) y p0 d0) : Reach v n y p0 d0 := by
  obtain ⟨d1, m, t1, hm⟩ := entry_visit fv fx x1 xv n gx gM
  have r0 : Reach v n x (M v n) 0 := ⟨d1, m, t1, Nat.zero_le _, hm⟩
  exact (r0.seg (seg_of_chain ch)).weaken le_rfl (by omega)

/-- A reach is a pure visit from the head cell (no prepended head). -/
theorem reach_visit {v Y : ℚ} {n q d : ℕ} (h : Reach v n Y q d) :
    ∃ K dd : ℕ, Visit v (cellR v n) Y K (dd : ℤ) ∧ q ≤ K ∧ d ≤ dd := by
  obtain ⟨d', m, t, dd, qq⟩ := h
  exact ⟨hmax Y + 1 + m, d', ⟨cellR v n, 0, d', 0, m, .nil _, t, rfl, by simp, Or.inl rfl⟩,
    qq, dd⟩

/-! ## 2. The walk with jumps -/

/-- **The run walk with lag jumps**. Tracked precision p and
step count c at f; q and c' at the end.
* `larger`/`smaller`: `AWalk`'s aligned one-bit shifts; the alignment is the visit bound or the
  tracked precision (a clock L ≤ p is the precision case, `awalk_jwalk`). Count +1.
* `jump`: any walk segment from the old cell (`Seg`), with its own precision and step count.
* `reset`: the new frame is reached afresh from the head cell (`Reach`), as the lag
  increase ("Visit it from v"); its precision and count replace the old ones.
* `drop`: tracked precision and count may be weakened. -/
inductive JWalk (v : ℚ) (n : ℕ) : VFrame → ℕ → ℕ → VFrame → ℕ → ℕ → Prop
  | nil (f : VFrame) (p c : ℕ) : JWalk v n f p c f p c
  | larger {f g h : VFrame} {p c r c' e : ℕ} (hb : f.b = g.b) (hN : f.N = g.N)
      (ha : f.a - g.a = bit e) (al : e ≤ hmax f.a + 1 ∨ e + 1 ≤ p)
      (rest : ShiftRest f g (e + 1))
      (tail : JWalk v n g (hmax g.Y + 1 + (p - (e + 1))) (c + 1) h r c') :
      JWalk v n f p c h r c'
  | smaller {f g h : VFrame} {p c r c' e : ℕ} (ha : f.a = g.a) (hs : f.s = g.s)
      (hb : f.b.val - g.b.val = bit e) (al : e ≤ hmax f.b.val + 1 ∨ e + g.s + 1 ≤ p)
      (rest : ShiftRest f g (e + g.s + 1))
      (tail : JWalk v n g (hmax g.Y + 1 + (p - (e + g.s + 1))) (c + 1) h r c') :
      JWalk v n f p c h r c'
  | jump {f g h : VFrame} {p c q t r c' : ℕ} (sg : Seg f.Y p g.Y q t)
      (tail : JWalk v n g q (c + t) h r c') : JWalk v n f p c h r c'
  | reset {f g h : VFrame} {p c q c0 r c' : ℕ} (re : Reach v n g.Y q c0)
      (tail : JWalk v n g q c0 h r c') : JWalk v n f p c h r c'
  | drop {f h : VFrame} {p c p' c0 r c' : ℕ} (pp : p' ≤ p) (cc : c0 ≤ c)
      (tail : JWalk v n f p' c0 h r c') : JWalk v n f p c h r c'

/-- **Semantics**: a reach of the start at (p, c) gives a reach of the end at (q, c'). -/
theorem jwalk_reach {v : ℚ} {n : ℕ} {f g : VFrame} {p c q c' : ℕ}
    (w : JWalk v n f p c g q c') : Reach v n f.Y p c → Reach v n g.Y q c' := by
  induction w with
  | nil => exact id
  | @larger f g h p c r c' e hb hN ha al rest tail ih =>
    intro hr
    obtain ⟨d1, m, t1, dd, pp⟩ := hr
    have vb := (visit_bound (f := f) (K := hmax f.Y + 1 + m) (by omega)).2.2
    have cp : e + 1 ≤ hmax f.Y + 1 + m := by rcases al with h1 | h1 <;> omega
    have hY : f.Y - g.Y = bit (e + 1) := by rw [sameWitness_Y hN, ha, Theorem6.bit_succ]
    obtain ⟨gr, ch, gain⟩ := rest
    have rm := removal_bit hY ⟨gr, cp, ch, gain⟩
    obtain ⟨sg, -, -⟩ := removal_step rm
    obtain ⟨d2, n2, t2, dd2, qq⟩ := sg m le_rfl
    exact ih ⟨d1 + d2, n2, t1.append t2, by omega, by omega⟩
  | @smaller f g h p c r c' e ha hs hb al rest tail ih =>
    intro hr
    obtain ⟨d1, m, t1, dd, pp⟩ := hr
    have vb := (visit_bound (f := f) (K := hmax f.Y + 1 + m) (by omega)).1
    have cp : e + g.s + 1 ≤ hmax f.Y + 1 + m := by rcases al with h1 | h1 <;> omega
    have hY : f.Y - g.Y = bit (e + g.s + 1) := coreShift_Y (CoreShift.smaller ha hs hb)
    obtain ⟨gr, ch, gain⟩ := rest
    have rm := removal_bit hY ⟨gr, cp, ch, gain⟩
    obtain ⟨sg, -, -⟩ := removal_step rm
    obtain ⟨d2, n2, t2, dd2, qq⟩ := sg m le_rfl
    exact ih ⟨d1 + d2, n2, t1.append t2, by omega, by omega⟩
  | jump sg _ ih => exact fun hr => ih (hr.seg sg)
  | reset re _ ih => exact fun _ => ih re
  | drop pp cc _ ih => exact fun hr => ih (hr.weaken pp cc)

/-- Walks with jumps compose. -/
theorem jwalk_append {v : ℚ} {n : ℕ} {f g : VFrame} {p c q c1 : ℕ}
    (w₁ : JWalk v n f p c g q c1) :
    ∀ {h : VFrame} {r c2 : ℕ}, JWalk v n g q c1 h r c2 → JWalk v n f p c h r c2 := by
  induction w₁ with
  | nil => exact fun w₂ => w₂
  | larger hb hN ha al rest _ ih => exact fun w₂ => .larger hb hN ha al rest (ih w₂)
  | smaller ha hs hb al rest _ ih => exact fun w₂ => .smaller ha hs hb al rest (ih w₂)
  | jump sg _ ih => exact fun w₂ => .jump sg (ih w₂)
  | reset re _ ih => exact fun w₂ => .reset re (ih w₂)
  | drop pp cc _ ih => exact fun w₂ => .drop pp cc (ih w₂)

/-- **Every aligned walk is a walk with jumps** (none used), from any count c: the clock case of
the alignment is the precision case since the tracked precision never drops below `L ≤ p`. -/
theorem awalk_jwalk {v : ℚ} {n L : ℕ} {f g : VFrame} {p q d : ℕ} (w : AWalk L f p g q d) :
    L ≤ p → ∀ c, JWalk v n f p c g q (c + d) := by
  induction w with
  | nil f p => intro _ c; rw [Nat.add_zero]; exact .nil f p c
  | @larger f g h p r d e hb hN ha al rest tail ih =>
    intro hL c
    have gain := rest.2.2
    have t := ih (by omega) (c + 1)
    rw [show c + 1 + d = c + (d + 1) by omega] at t
    refine .larger hb hN ha ?_ rest t
    rcases al with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)
    · exact Or.inr h1
  | @smaller f g h p r d e ha hs hb al rest tail ih =>
    intro hL c
    have gain := rest.2.2
    have t := ih (by omega) (c + 1)
    rw [show c + 1 + d = c + (d + 1) by omega] at t
    refine .smaller ha hs hb ?_ rest t
    rcases al with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)
    · exact Or.inr h1

/-! ## 3. The consumers on walks with jumps -/

/-- **The visit along a walk with jumps**: entry, then the walk. -/
theorem jalign_visit {P v X V : ℚ} {H k : ℕ} (fv : IsFusible v) (fr : Frame P v X V H k) (n : ℕ)
    {x : ℚ} {g : ℕ} {f : VFrame} {p0 d0 q d : ℕ} (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v)
    (gx : EnxLimit.Grid x g) (gM : g ≤ M v n) (ch : Chain x (M v n) f.Y p0 d0)
    (w : JWalk v n f p0 d0 (toV fr) q d) :
    ∃ K dd : ℕ, Visit v (cellR v n) fr.Y K (dd : ℤ) ∧ q ≤ K ∧ d ≤ dd :=
  reach_visit (jwalk_reach w (reach_entry fv n fx x1 xv gx gM ch))

/-- **Named input `JAlignReach`**: `AlignReach` with the walk a
`JWalk` (lag jumps and resets allowed). The count index is the total count. -/
def JAlignReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ JWalk v n f p0 d0 (toV fr) q d

/-- **Named input `JAlignRows`**: `JAlignReach` with the rows at the walk's final
tracked precision and count. -/
def JAlignRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ JWalk v n f p0 d0 (toV fr) q d ∧ Rows fr n D e q (d : ℤ)

theorem jAlignReach_of_rows (h : JAlignRows) : JAlignReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w, -⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w⟩

/-- `JAlignRows` asks no more than `LeafVisitAlign`'s `AlignRows`. -/
theorem jAlignRows_of_align (h : AlignRows) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, L, q, d, fx, x1, xv, gx, gM, ch, Lp, w, rows⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, q, d0 + d, fx, x1, xv, gx, gM, ch, awalk_jwalk w Lp d0, rows⟩

theorem movedReach_of_jalign (h : JAlignReach) : MovedReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w⟩ := h data hk fr e he hY
  obtain ⟨K, dd, w, -, -⟩ := jalign_visit data.fv fr n fx x1 xv gx gM ch w
  exact ⟨K, dd, w⟩

/-- **MovedBounds from the walk with jumps**, by determinism of the visit. -/
theorem movedBounds_of_jalign (h : JAlignRows) : MovedBounds := by
  intro P v X V r n D l H data k hk fr e he hY K dd w
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, jw, rows⟩ := h data hk fr e he hY
  obtain ⟨K', dd', w', qK, ddd⟩ := jalign_visit data.fv fr n fx x1 xv gx gM ch jw
  obtain ⟨hK, hd⟩ := CWSingle.visit_det (fusY fr) w w' (by positivity) (by positivity)
  have hd' : dd = dd' := by exact_mod_cast hd
  subst hK hd'
  exact (rows_state fr w e).mp (rows.mono qK (by exact_mod_cast ddd))

theorem movedRows_of_jalign (h : JAlignRows) : MovedRows :=
  movedRows_of_parts (movedReach_of_jalign (jAlignReach_of_rows h)) (movedBounds_of_jalign h)

theorem headWalk_of_jalign (hr : HeadRow) (h : JAlignRows) : HeadWalk :=
  headWalk_split hr (movedReach_of_jalign (jAlignReach_of_rows h)) (movedBounds_of_jalign h)

theorem walk_of_jalign (hr : HeadRow) (h : JAlignRows) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_split hr (movedReach_of_jalign (jAlignReach_of_rows h)) (movedBounds_of_jalign h)
    succ lim one joint hl hd atL

/-! ## 4. No fixed lag: the smaller run's frames with their own lags -/

/-- **The lag only increases as the smaller core goes down** ("a lag increase"): for
`b ≤ b'` at the same larger argument, `s(b') ≤ s(b)`. So a lag change along the smaller run
`S^{i+1} b → S^i b` is an increase, exactly the jump points. -/
theorem lag_mono {b b' : OmegaBase} {a : ℚ} {s s' : ℕ} (bb : b.val ≤ b'.val)
    (h : S3Project.Lag b a s) (h' : S3Project.Lag b' a s') : s' ≤ s := by
  by_contra hc
  have h1 := h'.2 s (by omega)
  have h2 := h.1
  linarith

/-- **The smaller run's frames, with no lag hypothesis**: every `(α, S^i b)`, `i ≤ j_B`,
has a virtual frame (its own lag and witness), from IH P and the roof B of exact stage β. -/
theorem smaller_frames_free {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k = k0 v n D) (fr : Frame P v X V H k) :
    ∃ G : ℕ → VFrame, ∀ i ≤ fr.cB.j,
      (G i).a = fr.cA.stage ∧ (G i).b.val = Splits.sj fr.cB.core i := by
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have αB : fr.cA.stage < fr.B := (Leaf_headrow.core_order data hk fr).2
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have b1 : 1 ≤ fr.cB.core := WalkAdapter.core_one fr.cB
  have fα : IsFusible fr.cA.stage := by rw [← fr.cA.run]; exact fus_sj fa0 _
  have α1 : 1 ≤ fr.cA.stage := by
    have := S3Core.sj_ge fr.cA.core fr.cA.j
    rw [fr.cA.run] at this
    linarith [WalkAdapter.core_one fr.cA]
  have fβ : IsFusible fr.cB.stage := by rw [← fr.cB.run]; exact fus_sj fb0 _
  have β1 : 1 ≤ fr.cB.stage := by
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    linarith
  have wβ : OrderedOmegaDerivative ⟨fr.cB.stage, fβ, β1⟩ fr.B :=
    ((fr.cB.exact_stage ⟨fr.cB.stage, fβ, β1⟩).mpr rfl).1
  have ex : ∀ i, ∃ f : VFrame, i ≤ fr.cB.j →
      f.a = fr.cA.stage ∧ f.b.val = Splits.sj fr.cB.core i := by
    intro i
    by_cases hi : i ≤ fr.cB.j
    · have biβ : Splits.sj fr.cB.core i ≤ fr.cB.stage := by
        rw [← fr.cB.run]; exact sj_le_sj _ hi
      let bi : OmegaBase := ⟨Splits.sj fr.cB.core i, fus_sj fb0 i,
        b1.trans (S3Core.sj_ge fr.cB.core i)⟩
      have wi : OrderedOmegaDerivative bi fr.B := wβ.mono biβ
      obtain ⟨s', N', pr, -⟩ :=
        S3Project.projection data.ih bi fα (biβ.trans fr.order) αB BP wi
      exact ⟨⟨fr.cA.stage, bi, α1, s', N', pr⟩, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨toV fr, fun h => absurd h hi⟩
  choose G hG using ex
  exact ⟨G, hG⟩

/-- Along the smaller run the lag never decreases downward: `s(α, S^{i+1} b) ≤ s(α, S^i b)`. -/
theorem smaller_lag_mono {G : ℕ → VFrame} {A b0 : ℚ} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj b0 i)
    {i : ℕ} (hi : i < j) : (G (i + 1)).s ≤ (G i).s := by
  have l1 := (G (i + 1)).proj.1
  have l0 := (G i).proj.1
  rw [hGa (i + 1) hi] at l1
  rw [hGa i (by omega)] at l0
  refine lag_mono ?_ l0 l1
  rw [hGb i (by omega), hGb (i + 1) hi]
  exact sj_le_sj _ (by omega)

/-! ## 5. Run steps and the plan with jumps -/

/-- **One run step** from y (tracked precision p, count c) to y' (q, c'): an aligned one-bit
removal at an unchanged lag (`same`), erasing the last digit c₀ of y; or a jump (`Seg`) from the
old cell; or a reset from the head cell. -/
def RunStep (v : ℚ) (n : ℕ) (y y' : ℚ) (c0 : ℕ) (same : Prop) (p c q c' : ℕ) : Prop :=
  (same ∧ EraseAt y c0 ∧ q ≤ hmax y' + 1 + (p - c0) ∧ c' ≤ c + 1) ∨
  (∃ t, Seg y p y' q t ∧ c' ≤ c + t) ∨
  Reach v n y' q c'

/-- A smaller-run step is a walk with jumps (alignment by the visit bound, gain by (10)). -/
theorem smaller_jstep {v : ℚ} {n : ℕ} {f g : VFrame} {e p c q c' : ℕ} (ha : f.a = g.a)
    (hb : f.b.val - g.b.val = bit e) (al : e ≤ hmax f.b.val + 1)
    (gain : e + g.s + 1 ≤ hmax g.Y + 1)
    (st : RunStep v n f.Y g.Y (e + g.s + 1) (f.s = g.s) p c q c') : JWalk v n f p c g q c' := by
  rcases st with ⟨hs, er, qq, cc⟩ | ⟨t, sg, cc⟩ | re
  · exact .smaller ha hs hb (Or.inl al) ⟨er.1, er.2, gain⟩ (.drop qq cc (.nil g q c'))
  · exact .jump sg (.drop le_rfl cc (.nil g q c'))
  · exact .reset re (.nil g q c')

/-- A larger-run step is a walk with jumps. -/
theorem larger_jstep {v : ℚ} {n : ℕ} {f g : VFrame} {e p c q c' : ℕ} (hb : f.b = g.b)
    (hN : f.N = g.N) (ha : f.a - g.a = bit e) (al : e ≤ hmax f.a + 1)
    (gain : e + 1 ≤ hmax g.Y + 1)
    (st : RunStep v n f.Y g.Y (e + 1) True p c q c') : JWalk v n f p c g q c' := by
  rcases st with ⟨-, er, qq, cc⟩ | ⟨t, sg, cc⟩ | re
  · exact .larger hb hN ha (Or.inl al) ⟨er.1, er.2, gain⟩ (.drop qq cc (.nil g q c'))
  · exact .jump sg (.drop le_rfl cc (.nil g q c'))
  · exact .reset re (.nil g q c')

/-- Steps chain into a walk along a run. -/
theorem jwalk_chain {v : ℚ} {n : ℕ} {Fr : ℕ → VFrame} {ps cs : ℕ → ℕ} {j : ℕ}
    (st : ∀ i < j, JWalk v n (Fr (i + 1)) (ps (i + 1)) (cs (i + 1)) (Fr i) (ps i) (cs i)) :
    ∀ i ≤ j, JWalk v n (Fr i) (ps i) (cs i) (Fr 0) (ps 0) (cs 0) := by
  intro i
  induction i with
  | zero => intro _; exact .nil _ _ _
  | succ i ih => intro hi; exact jwalk_append (st i (by omega)) (ih (by omega))

/-- **The walk plan with lag jumps**. As `WalkPlan`, but:
* the lowering γ → β is a `JWalk` (it may be one jump or a reset; no intermediate frames needed);
* no fixed lag: `G` are the smaller run's frames `(α, S^i b)` (unique, `smaller_frames_free`)
  with their own lags;
* each step of either run is a `RunStep`, with the tracked precision and count at every position
  given explicitly (`ps, cs` on the smaller run, `pa, ca` on the larger run). -/
structure WalkPlanJ {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n : ℕ) where
  x : ℚ
  g : ℕ
  E : VFrame
  top : VFrame
  p0 : ℕ
  d0 : ℕ
  q1 : ℕ
  c1 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  topA : top.a = fr.cA.stage
  topB : top.b.val = fr.cB.stage
  lower : JWalk v n E p0 d0 top q1 c1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  ps : ℕ → ℕ
  cs : ℕ → ℕ
  sTop : ps fr.cB.j ≤ q1 ∧ cs fr.cB.j ≤ c1
  sStep : ∀ i < fr.cB.j, RunStep v n (G (i + 1)).Y (G i).Y
    (hmax fr.cB.core + i + 1 + (G i).s + 1) ((G (i + 1)).s = (G i).s)
    (ps (i + 1)) (cs (i + 1)) (ps i) (cs i)
  pa : ℕ → ℕ
  ca : ℕ → ℕ
  aTop : pa fr.cA.j ≤ ps 0 ∧ ca fr.cA.j ≤ cs 0
  aStep : ∀ i < fr.cA.j, RunStep v n ((Splits.sj fr.cA.core (i + 1) + fr.N) / 2)
    ((Splits.sj fr.cA.core i + fr.N) / 2) (hmax fr.cA.core + i + 1 + 1) True
    (pa (i + 1)) (ca (i + 1)) (pa i) (ca i)

/-- **The plan is a walk with jumps to the frame**: lowering, then the smaller run
(at α), then the larger run (at b, the frame's witness), ending at `(pa 0, ca 0)`. -/
theorem planJ_walk {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (pl : WalkPlanJ fr n) :
    JWalk v n pl.E pl.p0 pl.d0 (toV fr) (pl.pa 0) (pl.ca 0) := by
  obtain ⟨F, F0, hF⟩ := larger_frames data hk fr
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  -- the smaller run
  have wG := jwalk_chain (v := v) (n := n) (Fr := pl.G) (ps := pl.ps) (cs := pl.cs)
    (j := fr.cB.j) (fun i hi => by
      have hb1 := pl.hGb (i + 1) hi
      have hb0 := pl.hGb i (by omega)
      have hf : hmax (pl.G (i + 1)).b.val = hmax fr.cB.core + (i + 1) := by
        rw [hb1]; exact hmax_sj fb0 _
      have hg : hmax (pl.G i).b.val = hmax fr.cB.core + i := by rw [hb0]; exact hmax_sj fb0 _
      have gB := frame_hB (pl.G i)
      have m := le_max_right (hmax (T^[(pl.G i).s] (pl.G i).a)) (hmax (pl.G i).b.val)
      exact smaller_jstep (e := hmax fr.cB.core + i + 1)
        ((pl.hGa (i + 1) hi).trans (pl.hGa i (by omega)).symm)
        (by rw [hb1, hb0]; exact Leaf_runarith.sj_succ_sub _ i) (by omega) (by omega)
        (pl.sStep i hi)) fr.cB.j le_rfl
  -- the larger run
  have wF := jwalk_chain (v := v) (n := n) (Fr := F) (ps := pl.pa) (cs := pl.ca)
    (j := fr.cA.j) (fun i hi => by
      obtain ⟨Fa1, Fb1, FN1⟩ := hF (i + 1) hi
      obtain ⟨Fa0, Fb0, FN0⟩ := hF i (by omega)
      have hf : hmax (F (i + 1)).a = hmax fr.cA.core + (i + 1) := by
        rw [Fa1]; exact hmax_sj fa0 _
      have hg : hmax (F i).a = hmax fr.cA.core + i := by rw [Fa0]; exact hmax_sj fa0 _
      have gA := frame_hA (F i)
      have y1 : (F (i + 1)).Y = (Splits.sj fr.cA.core (i + 1) + fr.N) / 2 := by
        unfold VFrame.Y; rw [Fa1, FN1]
      have y0 : (F i).Y = (Splits.sj fr.cA.core i + fr.N) / 2 := by
        unfold VFrame.Y; rw [Fa0, FN0]
      have st := pl.aStep i hi
      rw [← y1, ← y0] at st
      exact larger_jstep (e := hmax fr.cA.core + i + 1) (Fb1.trans Fb0.symm)
        (FN1.trans FN0.symm) (by rw [Fa1, Fa0]; exact Leaf_runarith.sj_succ_sub _ i)
        (by omega) (by omega) st) fr.cA.j le_rfl
  rw [F0] at wF
  -- the lowering ends at the top of the smaller run
  have topG : pl.top = pl.G fr.cB.j := by
    have ea : pl.top.a = (pl.G fr.cB.j).a := pl.topA.trans (pl.hGa _ le_rfl).symm
    have eb : pl.top.b = (pl.G fr.cB.j).b :=
      Subtype.ext (by rw [pl.topB, pl.hGb _ le_rfl, fr.cB.run])
    have l1 := pl.top.proj.1
    have f1 := pl.top.proj.2.1
    rw [ea, eb] at l1 f1
    exact vframe_ext ea eb (S3Project.Lag.unique l1 (pl.G fr.cB.j).proj.1)
      (S3Project.First.unique f1 (pl.G fr.cB.j).proj.2.1)
  -- the two runs meet at (α, b)
  have link : pl.G 0 = F fr.cA.j := by
    obtain ⟨Fa, Fb, FN⟩ := hF fr.cA.j le_rfl
    have ea : (pl.G 0).a = (F fr.cA.j).a := by
      rw [pl.hGa 0 (Nat.zero_le _), Fa, fr.cA.run]
    have eb : (pl.G 0).b = (F fr.cA.j).b := by
      rw [Fb]; apply Subtype.ext; rw [pl.hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]; rfl
    have l1 := (pl.G 0).proj.1
    have l2 := (F fr.cA.j).proj.1
    have f1 := (pl.G 0).proj.2.1
    have f2 := (F fr.cA.j).proj.2.1
    rw [ea, eb] at l1 f1
    exact vframe_ext ea eb (S3Project.Lag.unique l1 l2) (S3Project.First.unique f1 f2)
  rw [link] at wG
  have low := pl.lower
  rw [topG] at low
  exact jwalk_append low (.drop pl.sTop.1 pl.sTop.2
    (jwalk_append wG (.drop pl.aTop.1 pl.aTop.2 wF)))

/-! ## 6. PlanReach / PlanRows with jumps -/

/-- **Named input `PlanReachJ`**: every frame of a moved state with
`Y ≠ v` has a walk plan with jumps. -/
def PlanReachJ : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → Nonempty (WalkPlanJ fr n)

/-- **Named input `PlanRowsJ`**: a walk plan with jumps whose final
tracked precision and count meet the rows. -/
def PlanRowsJ : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ pl : WalkPlanJ fr n, Rows fr n D e (pl.pa 0) ((pl.ca 0 : ℕ) : ℤ)

theorem planReachJ_of_rows (h : PlanRowsJ) : PlanReachJ := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, -⟩ := h data hk fr e he hY
  exact ⟨pl⟩

theorem jAlignReach_of_planJ (h : PlanReachJ) : JAlignReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl⟩ := h data hk fr e he hY
  exact ⟨pl.x, pl.g, pl.E, pl.p0, pl.d0, pl.pa 0, pl.ca 0, pl.fx, pl.x1, pl.xv, pl.gx, pl.gM,
    pl.chain, planJ_walk data hk fr pl⟩

theorem jAlignRows_of_planJ (h : PlanRowsJ) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, rows⟩ := h data hk fr e he hY
  exact ⟨pl.x, pl.g, pl.E, pl.p0, pl.d0, pl.pa 0, pl.ca 0, pl.fx, pl.x1, pl.xv, pl.gx, pl.gM,
    pl.chain, planJ_walk data hk fr pl, rows⟩

/-- **Plug-in:** MovedRows from the plan with jumps. -/
theorem movedRows_of_planJ (h : PlanRowsJ) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_planJ h)

/-- **Plug-in:** HeadWalk from HeadRow and the plan with jumps. -/
theorem headWalk_of_planJ (hr : HeadRow) (h : PlanRowsJ) : HeadWalk :=
  headWalk_of_jalign hr (jAlignRows_of_planJ h)

/-- **Plug-in:** `ColumnWalk2`'s walk with the plan with jumps. -/
theorem walk_of_planJ (hr : HeadRow) (h : PlanRowsJ) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_of_jalign hr (jAlignRows_of_planJ h) succ lim one joint hl hd atL

/-! ## 7. The per-step grid conditions and the lowering -/

/-- **A smaller-run step at an unchanged lag is aligned from two grids** (`smallerErase_of_grid`
at the step's own lag): with α on grid `h(b)+s+1` and `T^s α` on grid `h(b)`, the step is the
first `RunStep` alternative at the exact tracked precision. -/
theorem smaller_runStep_of_grid {v : ℚ} {n : ℕ} {f g : VFrame} {b0 : ℚ} {i p c : ℕ}
    (fb0 : IsFusible b0) (ha : f.a = g.a) (hs : f.s = g.s)
    (hfb : f.b.val = Splits.sj b0 (i + 1))
    (gA : EnxLimit.Grid g.a (hmax b0 + g.s + 1)) (gT : EnxLimit.Grid (T^[g.s] g.a) (hmax b0)) :
    RunStep v n f.Y g.Y (hmax b0 + i + 1 + g.s + 1) (f.s = g.s) p c
      (hmax g.Y + 1 + (p - (hmax b0 + i + 1 + g.s + 1))) (c + 1) := by
  have er := smallerErase_of_grid fb0 gA gT i
  have hY : f.Y = smallY g.a b0 g.s (i + 1) := by
    rw [disp_formula f, ha, hs, hfb]; rfl
  rw [← hY] at er
  exact Or.inl ⟨hs, er, le_rfl, le_rfl⟩

/-- **A larger-run step is aligned from one grid** (`largerErase_of_grid`): with the witness N on
grid h(a), the step is the first `RunStep` alternative at the exact tracked precision. -/
theorem larger_runStep_of_grid {v : ℚ} {n : ℕ} {a0 N : ℚ} {i p c : ℕ} (fa0 : IsFusible a0)
    (gN : EnxLimit.Grid N (hmax a0)) :
    RunStep v n ((Splits.sj a0 (i + 1) + N) / 2) ((Splits.sj a0 i + N) / 2)
      (hmax a0 + i + 1 + 1) True p c
      (hmax ((Splits.sj a0 i + N) / 2) + 1 + (p - (hmax a0 + i + 1 + 1))) (c + 1) :=
  Or.inl ⟨trivial, largerErase_of_grid fa0 gN i, le_rfl, le_rfl⟩

/-- **The lowering at an unchanged lag moves Y by the core difference** ("lower γ to
β"): `Y(α,γ) − Y(α,β) = (γ − β)/2^(s+1)`. A one-segment chain needs this to be a single
erasure landing on a successor run; otherwise intermediate cores appear, which need not be
fusible. -/
theorem lower_disp {f g : VFrame} (ha : f.a = g.a) (hs : f.s = g.s) :
    f.Y - g.Y = (f.b.val - g.b.val) / 2 ^ (g.s + 1) := by
  rw [disp_formula f, disp_formula g, ha, hs]
  ring

/-- With γ = β the lowering is empty (the virtual frame is the same). -/
theorem lower_nil {v : ℚ} {n : ℕ} {f g : VFrame} {p c : ℕ} (ha : f.a = g.a) (hb : f.b = g.b) :
    JWalk v n f p c g p c := by
  have l1 := f.proj.1
  have f1 := f.proj.2.1
  rw [ha, hb] at l1 f1
  rw [vframe_ext ha hb (S3Project.Lag.unique l1 g.proj.1) (S3Project.First.unique f1 g.proj.2.1)]
  exact .nil g p c

/-! ## 8. The new plan asks no more than `LeafWalkPlan`'s plan -/

/-- Tracked precision after k removals down a run from position j, starting at precision p
(the same steps as `runPrec`, read from the top). -/
def downPrec (Y : ℕ → ℚ) (c : ℕ → ℕ) (j p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => hmax (Y (j - (k + 1))) + 1 + (downPrec Y c j p k - c (j - (k + 1)))

theorem runPrec_down (Y : ℕ → ℚ) (c : ℕ → ℕ) (j p : ℕ) :
    ∀ k ≤ j, runPrec Y c (j - k) (downPrec Y c j p k) = runPrec Y c j p := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    rw [show j - k = (j - (k + 1)) + 1 by omega] at h
    exact Eq.trans rfl h

theorem downPrec_full (Y : ℕ → ℚ) (c : ℕ → ℕ) (j p : ℕ) :
    downPrec Y c j p j = runPrec Y c j p := by
  have h := runPrec_down Y c j p j le_rfl
  rw [Nat.sub_self] at h
  exact h

theorem downPrec_self (Y : ℕ → ℚ) (c : ℕ → ℕ) (j p : ℕ) : downPrec Y c j p (j - j) = p := by
  simp [downPrec]

theorem downPrec_step (Y : ℕ → ℚ) (c : ℕ → ℕ) (j p : ℕ) {i : ℕ} (hi : i < j) :
    downPrec Y c j p (j - i) = hmax (Y i) + 1 + (downPrec Y c j p (j - (i + 1)) - c i) := by
  rw [show j - i = (j - (i + 1)) + 1 by omega]
  show hmax (Y (j - (j - (i + 1) + 1))) + 1 +
      (downPrec Y c j p (j - (i + 1)) - c (j - (j - (i + 1) + 1))) = _
  rw [show j - (j - (i + 1) + 1) = i by omega]

/-- **`LeafWalkPlan`'s plan is a plan with jumps** (every step the aligned one-bit alternative), with the
same final precision `planPrec` and count `d₀ + j_A + j_B + d₁`. -/
theorem planJ_of_plan {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (pl : WalkPlan fr n) :
    ∃ pj : WalkPlanJ fr n, pj.pa 0 = planPrec fr pl ∧
      pj.ca 0 = pl.d0 + (fr.cA.j + fr.cB.j + pl.d1) := by
  obtain ⟨G, hG⟩ := smaller_frames data hk fr pl.lag
  have hGY : ∀ i ≤ fr.cB.j, (G i).Y = smallY fr.cA.stage fr.cB.core pl.s1 i := by
    intro i hi
    obtain ⟨Ga, Gb, Gs⟩ := hG i hi
    rw [Leaf_runarith.disp_formula, Ga, Gb, Gs]
    rfl
  refine ⟨{
    x := pl.x, g := pl.g, E := pl.E, top := pl.top, p0 := pl.p0, d0 := pl.d0, q1 := pl.q1,
    c1 := pl.d0 + pl.d1, fx := pl.fx, x1 := pl.x1, xv := pl.xv, gx := pl.gx, gM := pl.gM,
    chain := pl.chain, topA := pl.topA, topB := pl.topB,
    lower := awalk_jwalk pl.lower pl.Lp pl.d0,
    G := G, hGa := fun i hi => (hG i hi).1, hGb := fun i hi => (hG i hi).2.1,
    ps := fun i => downPrec (smallY fr.cA.stage fr.cB.core pl.s1)
      (fun i => hmax fr.cB.core + i + 1 + pl.s1 + 1) fr.cB.j pl.q1 (fr.cB.j - i),
    cs := fun i => pl.d0 + pl.d1 + (fr.cB.j - i),
    sTop := ?_, sStep := ?_,
    pa := fun i => downPrec (fun i => (Splits.sj fr.cA.core i + fr.N) / 2)
      (fun i => hmax fr.cA.core + i + 1 + 1) fr.cA.j
      (downPrec (smallY fr.cA.stage fr.cB.core pl.s1)
        (fun i => hmax fr.cB.core + i + 1 + pl.s1 + 1) fr.cB.j pl.q1 (fr.cB.j - 0)) (fr.cA.j - i),
    ca := fun i => pl.d0 + pl.d1 + (fr.cB.j - 0) + (fr.cA.j - i),
    aTop := ?_, aStep := ?_ }, ?_, ?_⟩
  · exact ⟨le_of_eq (downPrec_self _ _ _ _), by omega⟩
  · intro i hi
    obtain ⟨-, -, Gs1⟩ := hG (i + 1) hi
    obtain ⟨-, -, Gs0⟩ := hG i (by omega)
    refine Or.inl ⟨Gs1.trans Gs0.symm, ?_, ?_, by omega⟩
    · rw [Gs0, hGY (i + 1) hi]; exact pl.sErase i hi
    · rw [Gs0, hGY i (by omega)]; exact le_of_eq (downPrec_step _ _ _ _ hi)
  · exact ⟨le_of_eq (downPrec_self _ _ _ _), by omega⟩
  · intro i hi
    exact Or.inl ⟨trivial, pl.aErase i hi, le_of_eq (downPrec_step _ _ _ _ hi), by omega⟩
  · show downPrec _ _ fr.cA.j _ (fr.cA.j - 0) = _
    unfold planPrec
    rw [Nat.sub_zero, Nat.sub_zero, downPrec_full, downPrec_full]
  · show pl.d0 + pl.d1 + (fr.cB.j - 0) + (fr.cA.j - 0) = _
    omega

/-- **`PlanRowsJ` asks no more than `LeafWalkPlan`'s `PlanRows`.** -/
theorem planRowsJ_of_planRows (h : PlanRows) : PlanRowsJ := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, rows⟩ := h data hk fr e he hY
  obtain ⟨pj, hp, hc⟩ := planJ_of_plan data hk fr pl
  exact ⟨pj, by rw [hp, hc]; exact rows⟩

/-- **`PlanReachJ` asks no more than `LeafWalkPlan`'s `PlanReach`.** -/
theorem planReachJ_of_planReach (h : PlanReach) : PlanReachJ := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl⟩ := h data hk fr e he hY
  obtain ⟨pj, -, -⟩ := planJ_of_plan data hk fr pl
  exact ⟨pj⟩

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.runPrec_down
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.downPrec_full
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.downPrec_self
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.downPrec_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.planJ_of_plan
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.planRowsJ_of_planRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.planReachJ_of_planReach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.Reach.weaken
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.Reach.seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.reach_entry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.reach_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jwalk_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jwalk_append
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.awalk_jwalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jalign_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jAlignReach_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jAlignRows_of_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.movedReach_of_jalign
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.movedBounds_of_jalign
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.movedRows_of_jalign
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.headWalk_of_jalign
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.walk_of_jalign
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.lag_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.smaller_frames_free
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.smaller_lag_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.smaller_jstep
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.larger_jstep
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jwalk_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.planJ_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.planReachJ_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jAlignReach_of_planJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.jAlignRows_of_planJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.movedRows_of_planJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.headWalk_of_planJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.walk_of_planJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.smaller_runStep_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.larger_runStep_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.lower_disp
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump.lower_nil

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkjump
