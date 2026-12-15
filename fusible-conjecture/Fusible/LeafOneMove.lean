-- `LeafOneMove`: the leaf `CWDouble.OneMove` of `ColumnWalk2`
module

public import Fusible.ColumnWalk2

@[expose] public section

/-! `CWDouble.OneMove` is the change of one side's ceiling core on a `Mid` state, when that
side's roof drops one tick. It has two cases by the moving stage:

* a **successor** stage (`0 < jx`) "goes to the positive edge on its predecessor, lowering its
  clock and run length each by one before increment. This gains one on every margin without
  changing Y". Proved here in full from the existing leaf `CWSingle.SuccStage`
  (a statement about ceiling cores only), on any `Mid` state: the other arm may be on grid k or
  k+1 and the margins may be negative. The column-k core that `SuccStage` reads comes from
  `CWStart.frame_exists`; a reorder of the two sides forces equal cores and lag zero.
* a **limit** stage (`jx = 0`): "One limit change" and its use with a margin −1. This is the named hypothesis `OneLimit`: `OneMove` restricted to `jx = 0`.

Nothing of ColumnWalkCore, CWSingle, CWDouble, CWStart or ColumnWalk2 is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State roof refAt k0 baseOf clock_lift)
open CWDouble (Mid Cond OneMove)
noncomputable section

/-! ## Changing arm x's core in a `Mid` state -/

section Rebuild
variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ}

/-- The clock of arm x's side, read at the state's column. -/
def clx (m : Mid P v x y gx gy c R) : ℕ :=
  bif m.flip then S3Core.clock c m.cB.p m.cB.i else S3Core.clock c m.cA.p m.cA.i

/-- Arm x's ceiling core in a `Mid` state, with its run length, core and clock. -/
theorem xcore (m : Mid P v x y gx gy c R) :
    ∃ (A : ℚ) (cx : S3Core.CeilingCore P v A c), A = roof x gx ∧ cx.j = m.jx ∧
      cx.core = m.ex ∧ S3Core.clock c cx.p cx.i = clx m := by
  cases hf : m.flip
  · obtain ⟨-, -, h3, -, h5, -⟩ := CWDouble.Mid.arms_false m hf
    have hA : m.A = roof x gx := by
      rcases m.sides with ⟨-, h, -⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd (hf.symm.trans h) (by decide)
    refine ⟨m.A, m.cA, hA, h3.symm, h5.symm, ?_⟩
    unfold clx; rw [hf]; rfl
  · obtain ⟨-, -, h3, -, h5, -⟩ := CWDouble.Mid.arms_true m hf
    have hB : m.B = roof x gx := by
      rcases m.sides with ⟨h, -, -⟩ | ⟨-, -, h⟩
      · exact absurd (hf.symm.trans h) (by decide)
      · exact h
    refine ⟨m.B, m.cB, hB, h3.symm, h5.symm, ?_⟩
    unfold clx; rw [hf]; rfl

/-- Equal cores force lag zero in (10) (as `CWSingle.lag_zero`, for `Mid`). -/
theorem lag_zero (m : Mid P v x y gx gy c R) (hab : m.cA.core = m.cB.core) : m.s = 0 := by
  by_contra hs
  have h0 := m.proj.1.2 0 (Nat.pos_of_ne_zero hs)
  simp only [Function.iterate_zero, id_eq] at h0
  change m.cB.core + 1 ≤ m.cA.core at h0
  rw [hab] at h0
  linarith

/-- **Only the moving side changes, the sides ordered anew.** Arm x's roof moves
to grid `gx'` with a ceiling core `c'` of the same limit core. The projection and the visit are
kept. If the new stage falls below the other side's, the cores are equal, the lag is zero and the
two sides swap. Arm by arm: x's margin changes by the clock difference, y's margin and τ by the
run-length difference. -/
theorem rebuild {gx' : ℕ} (m : Mid P v x y gx gy c R) {A' : ℚ} (hA' : A' = roof x gx')
    (c' : S3Core.CeilingCore P v A' c) (hc : c'.core = m.ex) :
    ∃ m' : Mid P v x y gx' gy c R, m'.d0 = m.d0 ∧
      m'.mx = m.mx + (clx m : ℤ) - (S3Core.clock c c'.p c'.i : ℕ) ∧
      m'.my = m.my + (m.jx : ℤ) - c'.j ∧ m'.τ = m.τ + (m.jx : ℤ) - c'.j := by
  cases hf : m.flip
  · -- arm x is side A
    obtain ⟨hmx, hmy, hjx, -, hex, -⟩ := CWDouble.Mid.arms_false m hf
    obtain ⟨hA, hB⟩ : m.A = roof x gx ∧ m.B = roof y gy := by
      rcases m.sides with ⟨-, h1, h2⟩ | ⟨h, -, -⟩
      · exact ⟨h1, h2⟩
      · exact absurd (hf.symm.trans h) (by decide)
    have hcl : clx m = S3Core.clock c m.cA.p m.cA.i := by unfold clx; rw [hf]; rfl
    rw [hex] at hc
    rw [hmx, hmy, hjx, hcl]
    by_cases ho : m.cB.stage ≤ c'.stage
    · refine ⟨⟨A', m.B, false, Or.inl ⟨rfl, hA', hB⟩, c', m.cB, ho, m.s, m.N,
        by rw [hc]; exact m.proj, m.K, m.d0, by rw [hc]; exact m.visit⟩, rfl, ?_, ?_, ?_⟩
      · show (m.K : ℤ) - (S3Core.clock c c'.p c'.i : ℕ) - m.cB.j = m.A0 + _ - _
        unfold CWDouble.Mid.A0; ring
      · show (m.K : ℤ) - m.s - (S3Core.clock c m.cB.p m.cB.i : ℕ) - c'.j = m.B0 + _ - _
        unfold CWDouble.Mid.B0; ring
      · show m.d0 + m.K - (c : ℤ) - c'.j - m.cB.j = m.τ + _ - _
        unfold CWDouble.Mid.τ; ring
    · have lt : c'.stage < m.cB.stage := not_le.mp ho
      have h1 : c'.core ≤ m.cB.core :=
        S3Core.core_le m.cB.limit c'.limit (by rw [c'.run, m.cB.run]; exact lt.le)
      have h2 : m.cB.core ≤ m.cA.core :=
        S3Core.core_le m.cA.limit m.cB.limit (by rw [m.cA.run, m.cB.run]; exact m.order)
      have hab : m.cA.core = m.cB.core := le_antisymm (by rw [← hc]; exact h1) h2
      have hs : m.s = 0 := lag_zero m hab
      have hb : baseOf c' = baseOf m.cB := Subtype.ext (hc.trans hab)
      refine ⟨⟨m.B, A', true, Or.inr ⟨rfl, hB, hA'⟩, m.cB, c', lt.le, m.s, m.N,
        by rw [hb, ← hab]; exact m.proj, m.K, m.d0, by rw [← hab]; exact m.visit⟩,
        rfl, ?_, ?_, ?_⟩
      · show (m.K : ℤ) - m.s - (S3Core.clock c c'.p c'.i : ℕ) - m.cB.j = m.A0 + _ - _
        unfold CWDouble.Mid.A0; rw [hs]; push_cast; ring
      · show (m.K : ℤ) - (S3Core.clock c m.cB.p m.cB.i : ℕ) - c'.j = m.B0 + _ - _
        unfold CWDouble.Mid.B0; rw [hs]; push_cast; ring
      · show m.d0 + m.K - (c : ℤ) - m.cB.j - c'.j = m.τ + _ - _
        unfold CWDouble.Mid.τ; ring
  · -- arm x is side B
    obtain ⟨hmx, hmy, hjx, -, hex, -⟩ := CWDouble.Mid.arms_true m hf
    obtain ⟨hA, hB⟩ : m.A = roof y gy ∧ m.B = roof x gx := by
      rcases m.sides with ⟨h, -, -⟩ | ⟨-, h1, h2⟩
      · exact absurd (hf.symm.trans h) (by decide)
      · exact ⟨h1, h2⟩
    have hcl : clx m = S3Core.clock c m.cB.p m.cB.i := by unfold clx; rw [hf]; rfl
    rw [hex] at hc
    rw [hmx, hmy, hjx, hcl]
    by_cases ho : c'.stage ≤ m.cA.stage
    · have hb : baseOf c' = baseOf m.cB := Subtype.ext hc
      refine ⟨⟨m.A, A', true, Or.inr ⟨rfl, hA, hA'⟩, m.cA, c', ho, m.s, m.N,
        by rw [hb]; exact m.proj, m.K, m.d0, m.visit⟩, rfl, ?_, ?_, ?_⟩
      · show (m.K : ℤ) - m.s - (S3Core.clock c c'.p c'.i : ℕ) - m.cA.j = m.B0 + _ - _
        unfold CWDouble.Mid.B0; ring
      · show (m.K : ℤ) - (S3Core.clock c m.cA.p m.cA.i : ℕ) - c'.j = m.A0 + _ - _
        unfold CWDouble.Mid.A0; ring
      · show m.d0 + m.K - (c : ℤ) - m.cA.j - c'.j = m.τ + _ - _
        unfold CWDouble.Mid.τ; ring
    · have lt : m.cA.stage < c'.stage := not_le.mp ho
      have h1 : m.cA.core ≤ c'.core :=
        S3Core.core_le c'.limit m.cA.limit (by rw [m.cA.run, c'.run]; exact lt.le)
      have h2 : m.cB.core ≤ m.cA.core :=
        S3Core.core_le m.cA.limit m.cB.limit (by rw [m.cA.run, m.cB.run]; exact m.order)
      have hab : m.cA.core = m.cB.core := le_antisymm (h1.trans hc.le) h2
      have hs : m.s = 0 := lag_zero m hab
      have hb : baseOf m.cA = baseOf m.cB := Subtype.ext hab
      refine ⟨⟨A', m.A, false, Or.inl ⟨rfl, hA', hA⟩, c', m.cA, lt.le, m.s, m.N,
        by rw [hb, hc, ← hab]; exact m.proj, m.K, m.d0, by rw [hc, ← hab]; exact m.visit⟩,
        rfl, ?_, ?_, ?_⟩
      · show (m.K : ℤ) - (S3Core.clock c c'.p c'.i : ℕ) - m.cA.j = m.B0 + _ - _
        unfold CWDouble.Mid.B0; rw [hs]; push_cast; ring
      · show (m.K : ℤ) - m.s - (S3Core.clock c m.cA.p m.cA.i : ℕ) - c'.j = m.A0 + _ - _
        unfold CWDouble.Mid.A0; rw [hs]; push_cast; ring
      · show m.d0 + m.K - (c : ℤ) - c'.j - m.cA.j = m.τ + _ - _
        unfold CWDouble.Mid.τ; ring

end Rebuild

/-! ## The successor case -/

/-- Arm x's roof on grid k has a ceiling core on grid k (the frame, `CWStart.frame_exists`). -/
theorem core_at {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k ≤ l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) :
    ∃ (A : ℚ) (_ : S3Core.CeilingCore P v A k), A = roof x k := by
  obtain ⟨fr⟩ := CWStart.frame_exists data hk kl
  rcases arms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fr.sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, fr.cA, h1⟩
  · exact ⟨_, fr.cB, h2⟩
  · exact ⟨_, fr.cB, h2⟩
  · exact ⟨_, fr.cA, h1⟩

/-- **The successor move on a `Mid` state, from `SuccStage`.** If arm x's stage is
a successor, its run length and clock each drop by at least one with the same core, projection and
visit: both margins and τ gain at least one. No margin or τ precondition is needed, and the other
arm may already be on grid k+1. -/
theorem succ_mid (succ : CWSingle.SuccStage) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} {R : ℚ}
    (m : Mid P v x y k gy (k+1) R) (re : m.Real) (hj : 0 < m.jx) :
    ∃ m' : Mid P v x y (k+1) gy (k+1) R,
      m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ := by
  obtain ⟨A0, c0, hA0⟩ := core_at data hk kl.le arms
  obtain ⟨A1, cx, hA1, hjx, hex, hcl⟩ := xcore m
  obtain ⟨hp, -, hi, hcore, hjj⟩ := CWSingle.cc_eq c0 cx (hA0.trans hA1.symm)
  have xarm : x = V - bit H ∨ x = X + bit H := arms.imp And.left And.left
  obtain ⟨c', hc', hj', hm'⟩ := succ data hk kl xarm dx c0 hA0 (by omega)
  have hA' : A0 - bit (k+1) = roof x (k+1) := by rw [hA0]; linarith
  have lift : S3Core.clock (k+1) cx.p cx.i = S3Core.clock k c0.p c0.i + 1 := by
    rw [← hp, ← hi]; exact clock_lift c0
  obtain ⟨m', hd, hmx, hmy, hτ⟩ := rebuild m hA' c' (hc'.trans (hcore.trans hex))
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · unfold CWDouble.Mid.Real; rw [hd]; exact re
  · rw [hmx]; omega
  · rw [hmy]; omega
  · rw [hτ]; omega

/-! ## The limit case: the named hypothesis -/

/-- **Double step, one side, limit stage ("One limit change";
rules 1–2).** `CWDouble.OneMove` with arm x's stage a limit (`jx = 0`): fixed
lag with the fixed limit mate (1+I gains), the larger and smaller resets, and the eligible zero-margin run end. Under `jx = 0`,
`Cond` is exactly rule 1 (margins ≥ 1, ≥ 0 pre-increment), the margin −1 on the other side's
eligible limit core, and rule 2 (margin 0 on an eligible core). -/
def OneLimit : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ m : Mid P v x y k gy (k+1) R, m.Real → m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R,
    m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

/-! ## Main theorem -/

/-- **`CWDouble.OneMove`, PROVED UNDER `SuccStage` and
`OneLimit`.** The successor case is proved here (`succ_mid`); the limit case is `OneLimit`. -/
theorem oneMove_proved (succ : CWSingle.SuccStage) (lim : OneLimit) : OneMove := by
  unfold CWDouble.OneMove
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R hR m re cond
  rcases Nat.eq_zero_or_pos m.jx with h0 | hpos
  · exact lim data hk kD arms dx hgy hR m re h0 cond
  · exact succ_mid succ data hk (lt_of_lt_of_le kD data.start) arms dx m re hpos

/-- **Walk** with `OneMove` replaced by `OneLimit`, through
`ColumnWalk2.walk_leaves`. `SuccStage` was already a leaf, so no new leaf is added. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : OneLimit) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  ColumnWalk2.walk_leaves iw succ lim (oneMove_proved succ one) joint hl hd atL

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.xcore
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.lag_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.rebuild
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.core_at
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.succ_mid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.oneMove_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove.walk_leaves

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemove
