-- `CWStart`: the input `ColumnWalkCore.Start`.
module

public import Fusible.ColumnWalkCore

@[expose] public section

/-! The initial column of the zero-tail walk (setup).

* Proved: the **frame** of a walk state (everything in `ColumnWalkCore.State` except the visit)
  exists at every column `k₀ ≤ k ≤ l`: the grid-k roofs of the arms, both
  ceiling cores, ordered by stage, and the projection (10) of the cores.
* Named: `InitialWalk`, the walk from the head v at precision M, for a
  given frame at the first column, with the bounds of the table as written.
* Proved: `start_top : InitialWalk → StartTop` (the corrected `Start`) and
  `start_of : InitialWalk → EdgeBelowHead → Start`.
* MISMATCH: in edge and bottom the start may sit at the head (`Y = v`, `d₀ = −1`, the
  same case as its row "Carry with Y = v"), and then no real visit exists
  (`no_real_at_head`). `Start` asks a real visit there; `StartTop` allows the head.

Nothing of ColumnWalkCore, WalkAdapter, S3Core or S3Project is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWStart
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
noncomputable section

/-! ## Roofs -/

theorem grid_of_mul {t : ℚ} {k : ℕ} {Q : ℤ} (h : t * 2 ^ k = Q) : EnxLimit.Grid t k :=
  ⟨Q, (eq_div_iff (by positivity)).mpr h⟩

/-- The grid-k roof is on grid k, at least x and less than one tick above x. -/
theorem roof_spec (x : ℚ) (k : ℕ) :
    EnxLimit.Grid (roof x k) k ∧ x ≤ roof x k ∧ roof x k < x + bit k := by
  have p : (0:ℚ) < 2 ^ k := by positivity
  have hi : x * 2 ^ k ≤ (⌈x * 2 ^ k⌉ : ℚ) := Int.le_ceil _
  have lo : (⌈x * 2 ^ k⌉ : ℚ) - 1 < x * 2 ^ k := by
    have := Int.ceil_lt_add_one (x * 2 ^ k); linarith
  have e := roof_eq lo hi
  refine ⟨⟨_, e⟩, ?_, ?_⟩
  · rw [e, le_div_iff₀ p]; exact hi
  · rw [e, bit_eq, div_lt_iff₀ p, add_mul, one_div, inv_mul_cancel₀ p.ne']
    linarith

/-- A grid-k point above x is above its roof. -/
theorem roof_le {x t : ℚ} {k : ℕ} (gt : EnxLimit.Grid t k) (xt : x ≤ t) : roof x k ≤ t := by
  obtain ⟨W, hW⟩ := grid_int gt
  have p : (0:ℚ) < 2 ^ k := by positivity
  have hi : x * 2 ^ k ≤ (⌈x * 2 ^ k⌉ : ℚ) := Int.le_ceil _
  have lo : (⌈x * 2 ^ k⌉ : ℚ) - 1 < x * 2 ^ k := by
    have := Int.ceil_lt_add_one (x * 2 ^ k); linarith
  have h : x * 2 ^ k ≤ (W : ℚ) := by rw [← hW]; exact mul_le_mul_of_nonneg_right xt p.le
  rw [roof_eq lo hi, div_le_iff₀ p, hW]
  exact_mod_cast Int.ceil_le.mpr h

/-- A point y of grid k+1: one of y and `y − b_{k+1}` is on grid k, so every x at most
`y − b_{k+1}` has its grid-k roof at most y (the first rounding in bottom). -/
theorem roof_le_fine {x y : ℚ} {k : ℕ} (gy : EnxLimit.Grid y (k+1))
    (xy : x ≤ y - bit (k+1)) : roof x k ≤ y := by
  obtain ⟨W, hW⟩ := grid_int gy
  have bk : bit (k+1) * 2 ^ (k+1) = 1 := by
    rw [bit_eq, one_div, inv_mul_cancel₀ (by positivity)]
  have bp := bit_pos (k+1)
  obtain ⟨Q, hQ | hQ⟩ := Int.even_or_odd' W
  · have h1 : y * 2 ^ (k+1) = 2 * (y * 2 ^ k) := by ring
    have h2 : (W : ℚ) = 2 * (Q : ℚ) := by exact_mod_cast hQ
    have h : y * 2 ^ k = Q := by
      linear_combination (-(1/2 : ℚ)) * h1 + (1/2 : ℚ) * hW + (1/2 : ℚ) * h2
    exact roof_le (grid_of_mul h) (by linarith)
  · have h1 : (y - bit (k+1)) * 2 ^ (k+1) = 2 * ((y - bit (k+1)) * 2 ^ k) := by ring
    have h2 : (W : ℚ) = 2 * (Q : ℚ) + 1 := by exact_mod_cast hQ
    have hW' : y * 2 ^ (k+1) = W := hW
    have h : (y - bit (k+1)) * 2 ^ k = Q := by
      linear_combination (-(1/2 : ℚ)) * h1 + (1/2 : ℚ) * hW' - (1/2 : ℚ) * bk +
        (1/2 : ℚ) * h2
    exact (roof_le (grid_of_mul h) xy).trans (by linarith)

/-! ## The cap above both arms -/

section Cap
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- Both arms are at most `r − d` ("all four points are at most r−d"). -/
theorem arms_le (data : Integration.Local P v X V r n D l H) :
    V - bit H ≤ r - Integration.width v n ∧ X + bit H ≤ r - Integration.width v n := by
  have s := data.sum
  have hx := data.highX
  have hf := data.highF
  have u0 := bit_pos H
  constructor <;> linarith

/-- **The cap**: a grid-k point above both arms and at most `v+1`, at every column
from the first one. It is `v+1` when `h(v) ≤ k`; otherwise the column is `M−2` in bottom and the
cap is the grid-(M−2) roof of `v+1−2m`, at most `v+1` because `v+1 ∈ G_{M−1}`. -/
theorem cap (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k0 v n D ≤ k) :
    ∃ t : ℚ, EnxLimit.Grid t k ∧ V - bit H ≤ t ∧ X + bit H ≤ t ∧ t ≤ v + 1 := by
  obtain ⟨a1, a2⟩ := arms_le data
  have w := data.widthOK
  unfold Integration.LocalWidth at w
  obtain ⟨_, _, _, cases⟩ := w
  have wpos : 0 < Integration.width v n := by rw [Integration.width_eq]; exact bit_pos _
  by_cases hv : hmax v ≤ k
  · exact ⟨v + 1, gAdd (Splits.gridF data.fv hv) (gone k), by linarith, by linarith, le_rfl⟩
  · have hk' : D ≤ k ∨ hmax v + n ≤ k := min_le_iff.mp hk
    rcases cases with ⟨_, lt, _⟩ | ⟨_, _, hD⟩ | ⟨f0, n0, hD⟩
    · exfalso; rcases hk' with h | h <;> omega
    · exfalso; rcases hk' with h | h <;> omega
    · have k1 : k + 1 = hmax v := by rcases hk' with h | h <;> omega
      have hr : r = v + 1 - Integration.width v n := by linarith
      have hwid : Integration.width v n = bit (k + 1 + 1) := by
        rw [width_bit]; unfold M; congr 1; omega
      have two : bit (k + 1) = 2 * bit (k + 1 + 1) := by rw [Theorem6.bit_succ (k + 1)]; ring
      have gy : EnxLimit.Grid (v + 1) (k + 1) :=
        gAdd (Splits.gridF data.fv (by omega)) (gone (k + 1))
      have xy : v + 1 - bit (k + 1) ≤ v + 1 - bit (k + 1) := le_rfl
      obtain ⟨gt, ge, -⟩ := roof_spec (v + 1 - bit (k + 1)) k
      refine ⟨roof (v + 1 - bit (k + 1)) k, gt, ?_, ?_, roof_le_fine gy xy⟩
      · rw [hr, hwid] at a1; linarith
      · rw [hr, hwid] at a2; linarith

end Cap

/-! ## The frame -/

/-- **The frame of a walk state at column k**: the fields of
`ColumnWalkCore.State` other than the visit. The grid-k roofs A, B of the arms (either order),
their ceiling cores ordered by stage `α ≥ β`, and the projection (10) of the cores `a ≥ b`. -/
structure Frame (P v X V : ℚ) (H k : ℕ) where
  A : ℚ
  B : ℚ
  sides : (A = roof (V - bit H) k ∧ B = roof (X + bit H) k) ∨
    (A = roof (X + bit H) k ∧ B = roof (V - bit H) k)
  cA : S3Core.CeilingCore P v A k
  cB : S3Core.CeilingCore P v B k
  order : cB.stage ≤ cA.stage
  s : ℕ
  N : ℚ
  proj : S3Project.Projection (baseOf cB) cA.core s N

/-- The projection `Y = (a+N)/2` of the frame. -/
def Frame.Y {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) : ℚ := (fr.cA.core + fr.N) / 2

/-- A frame together with a visit to its projection is a walk state. -/
def Frame.toState {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {R : ℚ} {K : ℕ} {d0 : ℤ}
    (w : Visit v R fr.Y K d0) : State P v X V H k R :=
  ⟨fr.A, fr.B, fr.sides, fr.cA, fr.cB, fr.order, fr.s, fr.N, fr.proj, K, d0, w⟩

/-- The projection (10) of two ordered ceiling cores exists: the smaller stage's
roof B is a witness of stage at least b above a. -/
theorem proj_exists {P v A B L : ℚ} {k : ℕ} (ih : IH P) (cA : S3Core.CeilingCore P v A k)
    (cB : S3Core.CeilingCore P v B k) (order : cB.stage ≤ cA.stage) (vL : v < L)
    (AL : L ≤ A) (BL : L ≤ B) (BP : B ≤ P) :
    ∃ s N, S3Project.Projection (baseOf cB) cA.core s N := by
  obtain ⟨ba, -, aB, -, -⟩ := S3Core.ordered cA cB order vL AL BL
  have aα : cA.core ≤ cA.stage := by
    have h := S3Core.sj_ge cA.core cA.j; rwa [cA.run] at h
  have bβ : cB.core ≤ cB.stage := by
    have h := S3Core.sj_ge cB.core cB.j; rwa [cB.run] at h
  have fβ : IsFusible cB.stage := by
    have h := WalkAdapter.iter_S cB.limit.1 cB.j
    have h2 := h.2.1
    rw [h.1, cB.run] at h2
    exact h2
  have β1 : 1 ≤ cB.stage := (WalkAdapter.core_one cB).trans bβ
  let β : OmegaBase := ⟨cB.stage, fβ, β1⟩
  have wβ : OrderedOmegaDerivative β B := ((cB.exact_stage β).mpr rfl).1
  have wb : OrderedOmegaDerivative (baseOf cB) B := OrderedOmegaDerivative.mono wβ bβ
  obtain ⟨s, N, pr, -⟩ :=
    S3Project.projection ih (baseOf cB) cA.limit.1 ba (aα.trans_lt aB) BP wb
  exact ⟨s, N, pr⟩

/-- **The frame exists at every column `k₀ ≤ k ≤ l`**. The roofs are those of V and
U, infinite and in `[L, v+1]` (`S3Core.ceilings`, with `cap`), so they have ceiling cores
(`S3Core.ceiling_core`, using `v+1 ≤ P`); order them by stage and project (`proj_exists`). -/
theorem frame_exists {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k0 v n D ≤ k) (kl : k ≤ l) : Nonempty (Frame P v X V H k) := by
  have lH : l < H := by have := data.deep; omega
  have u0 : (0:ℚ) < bit H := bit_pos H
  have uw : bit H < bit l := Theorem6.bit_lt lH
  have infU : InfiniteLeftRank (X + bit l) := data.exactU.1
  have VL : Z v ≤ V := by linarith [data.highF]
  obtain ⟨t, gt, Ft, gt', tv⟩ := cap data hk
  obtain ⟨gA, FA, AF⟩ := roof_spec (V - bit H) k
  obtain ⟨gB, gB1, gB2⟩ := roof_spec (X + bit H) k
  obtain ⟨-, -, infA, infB, AL, BL, At, Bt⟩ := S3Core.ceilings kl data.gridV data.gridX u0 uw
    data.infiniteV infU VL data.highX gt Ft gt' gA FA AF gB gB1 gB2
  have Av : roof (V - bit H) k ≤ v + 1 := At.trans tv
  have Bv : roof (X + bit H) k ≤ v + 1 := Bt.trans tv
  obtain ⟨cV⟩ := S3Core.ceiling_core data.ih (Av.trans data.cut) Av infA gA
  obtain ⟨cU⟩ := S3Core.ceiling_core data.ih (Bv.trans data.cut) Bv infB gB
  have vL : v < Z v := by rw [Z_eq]; linarith [bit_pos (hmax v)]
  rcases le_total cU.stage cV.stage with o | o
  · obtain ⟨s, N, pr⟩ := proj_exists data.ih cV cU o vL AL BL (Bv.trans data.cut)
    exact ⟨⟨roof (V - bit H) k, roof (X + bit H) k, Or.inl ⟨rfl, rfl⟩, cV, cU, o, s, N, pr⟩⟩
  · obtain ⟨s, N, pr⟩ := proj_exists data.ih cU cV o vL BL AL (Av.trans data.cut)
    exact ⟨⟨roof (X + bit H) k, roof (V - bit H) k, Or.inr ⟨rfl, rfl⟩, cU, cV, o, s, N, pr⟩⟩

/-! ## The head is never real (the MISMATCH) -/

/-- The walk descends (`T x < x` above 1). -/
theorem trace_le2 {x z : ℚ} {d : ℕ} (w : CellTrace 2 x d z) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step h _ ih => exact ih.trans (T_lt (le_trans (by norm_num) h)).le

theorem cell_ge (y : ℚ) (q : ℕ) : y + 1 ≤ cellR y q := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ) ^ q)
  unfold cellR
  linarith

/-- **A state at the head is not real.** If the projection is v and the walk start is below
`v+1` (as `R₀ = v+1−d` is), no real visit reaches the cell over Y: the walk from R descends and
the cell over v lies above `v+1`. So with `Y = v` only the head visit at `d₀ = −1` exists. -/
theorem no_real_at_head {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (Rv : R < v + 1) (hY : st.Y = v) : ¬ st.Real := by
  intro re
  obtain ⟨d, kk, tr, -, -⟩ := st.visit.real re
  have h1 := trace_le2 tr
  have h2 := cell_ge ((st.cA.core + st.N) / 2) kk
  have h3 : (st.cA.core + st.N) / 2 = v := hY
  linarith

/-- The first walk start `R_{k₀} = R₀` lies below `v+1`. -/
theorem start_below {v r : ℚ} {n D : ℕ} (hk : k0 v n D < M v n) : refAt v r n (k0 v n D) < v + 1 := by
  unfold refAt
  rw [if_neg (by omega), R0, width_bit]
  linarith [bit_pos (M v n)]

/-! ## The initial walk -/

/-- **Walk start, the initial walk.** For the frame at the first column
`k₀` (M−2 in bottom, M−1 otherwise) with carry `e = e_{k₀}`, the walk from the head v at
precision M (`d₀ = d_v − 1`, heads) visits the projection Y with the
bounds of the table: level e, the visit is real (`Y < v`) or at the
head (`Y = v`, `d₀ = −1`), and

| Case | e | τ ≥ |
|---|---|---|
| Bottom, Edge (`D ≤ h(v)+n`) | 1 | 0 |
| Carry | 0 | −1 |
| Carry with Y < v (real) | 1 | 1 |
| Carry with Y = v (head) | 1 | 0 | -/
def InitialWalk : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k →
  ∃ (K : ℕ) (d0 : ℤ) (w : Visit v (refAt v r n k) fr.Y K d0),
    (fr.toState w).Level e ∧ ((fr.toState w).Real ∨ (fr.toState w).Top) ∧
    (D ≤ hmax v + n → 0 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D →
      (e = 0 → -1 ≤ (fr.toState w).τ) ∧
      (e = 1 → (fr.toState w).Real → 1 ≤ (fr.toState w).τ) ∧
      (e = 1 → (fr.toState w).Top → 0 ≤ (fr.toState w).τ))

/-! ## Start, corrected and as stated -/

/-- **The corrected Start** (MISMATCH with `ColumnWalkCore.Start`). In edge and bottom the start
at D is a real visit **or the head** (`Y = v`, `d₀ = −1`), at level one with `τ ≥ 0`. The carry branch is `Start`'s. -/
def StartTop : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  (D ≤ hmax v + n → ∃ st : State P v X V H D r, st.Level 1 ∧ 0 ≤ st.τ ∧ (st.Real ∨ st.Top)) ∧
  (hmax v + n < D → ∃ (st : State P v X V H (hmax v + n) (refAt v r n (hmax v + n))) (e : ℤ),
    (e : ℚ) = carry v X V r n H (hmax v + n) ∧ CarryInv st n e)

/-- **The extra input `Start` needs**: in edge and bottom the frame
at D does not project to v. -/
def EdgeBelowHead : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  D ≤ hmax v + n → ∀ fr : Frame P v X V H D, fr.Y ≠ v

/-- **The corrected Start from the initial walk** (proved, named). -/
theorem start_top (iw : InitialWalk) : StartTop := by
  intro P v X V r n D l H data
  constructor
  · intro hD
    have hk : k0 v n D = D := min_eq_left hD
    obtain ⟨fr⟩ := frame_exists data hk.le data.start
    obtain ⟨K, d0, w, lv, rt, t0, -⟩ :=
      iw data hk.symm fr 1 (by rw [carry_at_D data]; norm_num)
    rw [← refAt_eq data (le_refl D)]
    exact ⟨fr.toState w, lv, t0 hD, rt⟩
  · intro hD
    have hk : k0 v n D = hmax v + n := min_eq_right hD.le
    have kl : hmax v + n ≤ l := by have := data.start; omega
    obtain ⟨fr⟩ := frame_exists data hk.le kl
    obtain ⟨e, e1, he⟩ := carry_val data hk.le kl
    obtain ⟨K, d0, w, lv, rt, -, tb⟩ :=
      iw data hk.symm fr (e : ℤ) (by rw [he]; norm_cast)
    obtain ⟨t0, t1, t1'⟩ := tb hD
    refine ⟨fr.toState w, (e : ℤ), by rw [he]; norm_cast, ?_⟩
    unfold CarryInv
    refine ⟨lv, ?_⟩
    have hM : hmax v + n + 1 = M v n := by unfold M; omega
    have hM' : hmax v + n ≤ M v n := by unfold M; omega
    rcases (show (e : ℤ) = 0 ∨ (e : ℤ) = 1 by omega) with h0 | h1
    · rcases rt with re | tp
      · exact Or.inr (Or.inl ⟨re, hM, h0, t0 h0⟩)
      · exact Or.inr (Or.inr ⟨tp, hM', by have := t0 h0; omega⟩)
    · rcases rt with re | tp
      · exact Or.inl ⟨re, by have := t1 h1 re; omega⟩
      · exact Or.inr (Or.inr ⟨tp, hM', by have := t1' h1 tp; omega⟩)

/-- **`ColumnWalkCore.Start` from the initial walk and `EdgeBelowHead`.** -/
theorem start_of (iw : InitialWalk) (eb : EdgeBelowHead) : Start := by
  intro P v X V r n D l H data
  refine ⟨fun hD => ?_, (start_top iw data).2⟩
  have hk : k0 v n D = D := min_eq_left hD
  obtain ⟨fr⟩ := frame_exists data hk.le data.start
  obtain ⟨K, d0, w, lv, rt, t0, -⟩ :=
    iw data hk.symm fr 1 (by rw [carry_at_D data]; norm_num)
  have re : (fr.toState w).Real := by
    rcases rt with re | tp
    · exact re
    · exact absurd tp.1 (eb data hD fr)
  rw [← refAt_eq data (le_refl D)]
  exact ⟨fr.toState w, re, lv, t0 hD⟩

/-- **The head start cannot be made real**: at the
first column, a state whose projection is v is not real. -/
theorem head_not_real {P v X V r : ℚ} {n D H : ℕ} {k : ℕ} (hk : k = k0 v n D)
    (st : State P v X V H k (refAt v r n k)) (hY : st.Y = v) : ¬ st.Real := by
  have lt : k0 v n D < M v n :=
    lt_of_le_of_lt (min_le_right _ _) (by unfold M; omega)
  subst hk
  exact no_real_at_head st (start_below lt) hY

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.roof_spec
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.roof_le_fine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.cap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.proj_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.frame_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.no_real_at_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.head_not_real
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.start_top
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWStart.start_of

end FusibleNumber.TheoremC.HeightBridge.EB.CWStart
