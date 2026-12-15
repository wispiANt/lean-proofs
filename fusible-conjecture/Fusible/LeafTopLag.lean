-- `LeafTopLag`: Col33T field 3 (`topLag`) as the γ → β lowering's postcondition.
module

public import Fusible.LeafCol33E

@[expose] public section

/-! **The top lag.**

`Col33T.topLag` asks `s(α, β) + m_B ≤ q1` at the lowering's end `R0 = (α, β)`. `LeafCol33E` proved it
when `v < N`. In general the lag can rise during γ → β, and the argument pays each rise with its
reset ("K − s_current never falls"). This module carries exactly that invariant along
the lowering walk:

* `LagFloor mB T f p` — `s + m_B ≤ p` or `s + m_B ≤ T` (with `T = k+1`, the fixed-lag bound of
  The entry lemma).
* `LWalk` — `LeafWalkJump`'s `JWalk` where a larger step keeps the lag and every reset,
  jump or drop lands on the floor. Smaller steps need no annotation: they keep the lag (`hs`) and
  `ShiftRest` keeps the precision (`prec_ge`).
* `LWalk.floor`: the floor reaches the end. `LWalk.toJWalk`: forget the annotations (`lower`).
* `rise_floor`, `rise_floor_M`: the reset bounds give the floor.
* `entry_floor`: the floor holds at the entry lemma's witness (α, γ) at every precision.
* `top_lag_of_lwalk`, `col33T_topLag`: the field, with `R0 = (G j_B)` by the run equation. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

/-! ## 1. The floor and the annotated lowering walk -/

/-- **The lag floor**: the current lag plus `m_B` is within the precision, or within
the fixed-lag bound `T` (`T = k+1`). -/
def LagFloor (mB T : ℕ) (f : VFrame) (p : ℕ) : Prop := f.s + mB ≤ p ∨ f.s + mB ≤ T

/-- **The lowering walk with its lag**. `JWalk` plus:
* a larger step keeps the lag, or lands on the floor;
* a jump, reset or drop lands on the floor (a lag rise is paid by its reset). -/
inductive LWalk (v : ℚ) (n mB T : ℕ) : VFrame → ℕ → ℕ → VFrame → ℕ → ℕ → Prop
  | nil (f : VFrame) (p c : ℕ) : LWalk v n mB T f p c f p c
  | larger {f g h : VFrame} {p c r c' e : ℕ} (hb : f.b = g.b) (hN : f.N = g.N)
      (ha : f.a - g.a = bit e) (al : e ≤ hmax f.a + 1 ∨ e + 1 ≤ p)
      (rest : ShiftRest f g (e + 1))
      (keep : g.s ≤ f.s ∨ LagFloor mB T g (hmax g.Y + 1 + (p - (e + 1))))
      (tail : LWalk v n mB T g (hmax g.Y + 1 + (p - (e + 1))) (c + 1) h r c') :
      LWalk v n mB T f p c h r c'
  | smaller {f g h : VFrame} {p c r c' e : ℕ} (ha : f.a = g.a) (hs : f.s = g.s)
      (hb : f.b.val - g.b.val = bit e) (al : e ≤ hmax f.b.val + 1 ∨ e + g.s + 1 ≤ p)
      (rest : ShiftRest f g (e + g.s + 1))
      (tail : LWalk v n mB T g (hmax g.Y + 1 + (p - (e + g.s + 1))) (c + 1) h r c') :
      LWalk v n mB T f p c h r c'
  | jump {f g h : VFrame} {p c q t r c' : ℕ} (sg : Seg f.Y p g.Y q t) (fl : LagFloor mB T g q)
      (tail : LWalk v n mB T g q (c + t) h r c') : LWalk v n mB T f p c h r c'
  | reset {f g h : VFrame} {p c q c0 r c' : ℕ} (re : Reach v n g.Y q c0)
      (fl : LagFloor mB T g q)
      (tail : LWalk v n mB T g q c0 h r c') : LWalk v n mB T f p c h r c'
  | drop {f h : VFrame} {p c p' c0 r c' : ℕ} (pp : p' ≤ p) (cc : c0 ≤ c)
      (fl : LagFloor mB T f p')
      (tail : LWalk v n mB T f p' c0 h r c') : LWalk v n mB T f p c h r c'

/-- **Forget the**: an `LWalk` is a `JWalk` (the `lower` field of `Col33T`). -/
theorem LWalk.toJWalk {v : ℚ} {n mB T : ℕ} {f g : VFrame} {p c q c' : ℕ}
    (w : LWalk v n mB T f p c g q c') : JWalk v n f p c g q c' := by
  induction w with
  | nil f p c => exact .nil f p c
  | larger hb hN ha al rest _ _ ih => exact .larger hb hN ha al rest ih
  | smaller ha hs hb al rest _ ih => exact .smaller ha hs hb al rest ih
  | jump sg _ _ ih => exact .jump sg ih
  | reset re _ _ ih => exact .reset re ih
  | drop pp cc _ _ ih => exact .drop pp cc ih

/-- A shift step never lowers the precision index (`ShiftRest`: `c ≤ h(Y')+1`). -/
theorem prec_ge {f g : VFrame} {c p : ℕ} (rest : ShiftRest f g c) :
    p ≤ hmax g.Y + 1 + (p - c) := by
  have := rest.2.2
  omega

/-- **The floor reaches the end of the lowering** ("K − s_current never falls"). -/
theorem LWalk.floor {v : ℚ} {n mB T : ℕ} {f g : VFrame} {p c q c' : ℕ}
    (w : LWalk v n mB T f p c g q c') : LagFloor mB T f p → LagFloor mB T g q := by
  induction w with
  | nil => exact id
  | @larger f g h p c r c' e hb hN ha al rest keep tail ih =>
    intro h0
    apply ih
    rcases keep with k | k
    · have := prec_ge (p := p) rest
      unfold LagFloor at h0 ⊢
      omega
    · exact k
  | @smaller f g h p c r c' e ha hs hb al rest tail ih =>
    intro h0
    apply ih
    have := prec_ge (p := p) rest
    unfold LagFloor at h0 ⊢
    omega
  | jump _ fl _ ih => exact fun _ => ih fl
  | reset _ fl _ ih => exact fun _ => ih fl
  | drop _ _ fl _ ih => exact fun _ => ih fl

/-! ## 2. The reset bounds give the floor -/

/-- **A lag rise at precision K**: `K' ≥ 2K − s + 2` and `s' ≤ h(a) ≤ K − 2`
give `K' − s' ≥ K − s + 4`, so the floor carries over. -/
theorem rise_floor {mB T p q : ℕ} {f g : VFrame} (hf : f.s + mB ≤ p) (hg : g.s + 2 ≤ p)
    (hq : 2 * p + 2 ≤ q + f.s) : LagFloor mB T g q := by
  unfold LagFloor; omega

/-- **A lag rise from above v**: precision `≥ 2M − s + 2`,
`s' ≤ h(α_current) ≤ M − 1` and `m_B ≤ M − s_current` give the floor. -/
theorem rise_floor_M {mB T M q : ℕ} {f g : VFrame} (hf : f.s + mB ≤ M) (hg : g.s + 1 ≤ M)
    (hq : 2 * M + 2 ≤ q + f.s) : LagFloor mB T g q := by
  unfold LagFloor; omega

/-- At fixed lag below the threshold (grid visits from v at precision M), the floor
holds at any precision. -/
theorem fixed_floor {mB T q : ℕ} {g : VFrame} (hg : g.s + mB ≤ T) : LagFloor mB T g q :=
  Or.inr hg

/-! ## 3. The start and the end -/

section Ends
variable {P v X V : ℚ} {H k : ℕ}

/-- **The floor at the entry lemma's witness**: the witness (γ, Z, s₀) of
`entry_core` has `s₀ + m_B ≤ k + 1`, so every frame at `(α, γ)` is on the floor at any
precision. -/
theorem entry_floor {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) :
    ∃ (γ : OmegaBase) (Z : ℚ) (s0 : ℕ), fr.cB.stage ≤ γ.val ∧ γ.val ≤ fr.cA.stage ∧
      S3Project.Projection γ fr.cA.stage s0 Z ∧ Z ≤ fr.B ∧
      s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 ∧
      ∀ (f : VFrame) (p : ℕ), f.a = fr.cA.stage → f.b = γ →
        LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) f p := by
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  obtain ⟨-, αB⟩ := Leaf_headrow.core_order data hk fr
  have gB : EnxLimit.Grid fr.B k := by
    rcases fr.sides with ⟨-, hB⟩ | ⟨-, hB⟩ <;> rw [hB] <;> exact (roof_spec _ k).1
  obtain ⟨γ, Zw, s0, βγ, γα, pr0, ZB, -, -, sm⟩ :=
    Leaf_entrywitness.entry_core data.ih fr.cA fr.cB fr.order αB BP gB
  refine ⟨γ, Zw, s0, βγ, γα, pr0, ZB, sm, fun f p fa fb => Or.inr ?_⟩
  have l : S3Project.Lag γ fr.cA.stage f.s := by
    have := f.proj.1; rwa [fa, fb] at this
  rw [S3Project.Lag.unique l pr0.1]
  exact sm

/-- **The lowering's end is the top `(α, β)` of order 2's smaller run**: `R0` and `G j_B` share
both arguments (`run : sj core j = stage`), hence the lag. -/
theorem top_s_eq (fr : Frame P v X V H k) {R0 : VFrame} {G : ℕ → VFrame}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) : (G fr.cB.j).s = R0.s := by
  have ea : (G fr.cB.j).a = R0.a := by rw [hGa _ le_rfl, R0a, fr.cA.run]
  have eb : (G fr.cB.j).b = R0.b := Subtype.ext (by rw [hGb _ le_rfl, R0b])
  have l1 := (G fr.cB.j).proj.1
  rw [ea, eb] at l1
  exact S3Project.Lag.unique l1 R0.proj.1

/-- **The top lag from the lowering's**, for every frame. -/
theorem top_lag_of_lwalk (fr : Frame P v X V H k) {n : ℕ} {E R0 : VFrame} {p0 d0 q1 c1 : ℕ}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hq1 : k + 1 ≤ q1)
    (lw : LWalk v n (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E p0 d0 R0 q1 c1)
    (h0 : LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E p0)
    {G : ℕ → VFrame} (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) :
    (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q1 := by
  rw [top_s_eq fr R0a R0b hGa hGb]
  rcases lw.floor h0 with h | h <;> omega

/-- **`Col33T.topLag`, exactly**: with `lower` built
as `lw.toJWalk` and `M ≤ q1` (`hq1`), the field holds; the `N ≤ v` premise is not used. -/
theorem col33T_topLag {n D : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k)
    {E R0 : VFrame} {p0 d0 q1 c1 : ℕ}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hq1 : M v n ≤ q1)
    (lw : LWalk v n (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E p0 d0 R0 q1 c1)
    (h0 : LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E p0)
    {G : ℕ → VFrame} (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) :
    fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q1 := fun _ => by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  exact top_lag_of_lwalk fr R0a R0b (kM.trans hq1) lw h0 hGa hGb

end Ends

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.LWalk.toJWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.prec_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.LWalk.floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.rise_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.rise_floor_M
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.fixed_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.entry_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.top_s_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.top_lag_of_lwalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_toplag.col33T_topLag
