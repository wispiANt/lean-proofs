-- `LeafSmallEdge`: the smaller reset's edge data (`SmallEdge` of
-- `LeafJointSmaller`).
module

public import Fusible.LeafJointSmaller
public import Fusible.S3Link
public import Fusible.Translate

@[expose] public section

/-! **The smaller reset at the old a.** `LeafJointSmaller` left the
inputs of `S3Amplify.reset_smaller` open as `SmallEdge`. Every field but one is proved here from
the state's own projection and the new core's projection:

* the mark lift (`S3Link.markLift` at `st.proj`; N ≤ v+1 ≤ P);
* the next edge `E = edge z (i+1)` at `x = T^s a`: `b' + 1 ≤ x < b + 1`, so its base
  z satisfies `b' ≤ z < b`; E is a priced bottom (`S3Link.positive_edge_price` with
  `Translate.translate_price`), `x < E ≤ Y'`, aligned at `h(Y')+1+kk`;
* E has stage ≥ b' (`orderedOmegaDerivative_bottom`): "it witnesses b' locally";
* the new midpoint lies below the lifted E by at least `(E−x)/2^(s+1) ≥ b_K`:
  the local first witness of b' at x is at most E, and the lag of b' at x is `s₁ − s`;
* `s₁ + 2 ≤ K`: `s₁ ≤ h(a)` because each strict step lowers the height by one,
  and `h(a)+1 ≤ h(Y)` by (10).

**The one field not proved: "the new midpoint aligned at K".** `SmallEdge` asks
`Grid ((a+N₁)/2) K`. The argument does not claim it: it bounds the new midpoint's depth by
`1+max(h(a), s'+ν(b'))`, which may reach about `2K−s`, and it uses that the
departure "cannot pass" the new midpoint. `SmallEdgeGap` states the form
(depth ≤ `2K−s+2` net of the lag, and a gap of `b_K` below the lifted edge). It is proved
outright (`smallEdgeGap`). `reset_smaller_gap` is `S3Amplify.reset_smaller` under that form, and
`smallerFirst` re-runs `LeafJointSmaller`'s composition on it, so `Leaf_jointtrace.SmallerFirst` no
longer rests on `SmallEdge`. `smallEdge_of_grid` shows the grid-K field is all that `SmallEdge`
adds. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le)
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift)
open CWDouble (Mid Cond)
open Leaf_jointlanding (Lowered)
open Leaf_jointtrace (Setup Smaller Goal SmallerFirst)
open S3Project (Projection Lag First)
open S3Amplify (up MarkLift BottomPrice)
noncomputable section

/-! ## Heights along strict steps -/

/-- **One chart step (IH below P).** For an occupied `1 ≤ u < P`, `T u` is occupied, lies
below u, and `h(u) = h(T u) + 1` (as in `S3Link.next_edge`). -/
theorem T_step {P u : ℚ} (ih : IH P) (fu : IsFusible u) (u1 : 1 ≤ u) (uP : u < P) :
    IsFusible (T u) ∧ T u < u ∧ hmax u = hmax (T u) + 1 := by
  have iv := strip_spec u1
  set z := base u with hz
  set i := idx u with hi'
  have fz : IsFusible z := iv.1
  have lo : Theorem6.edge z i ≤ u := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : u < Theorem6.edge z (i+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  have z1u : z + 1 ≤ u := by
    have := (Theorem6.edge_strict z).monotone (Nat.zero_le i)
    rw [Theorem6.edge_zero] at this
    linarith
  have good := ih u fu uP z _ i iv
  have Tu : T u = ref u z i := StrictCharts.half_open fz lo hi
  have Tup : T u < z + 1 := by
    have h2 := StrictCharts.affine z u (Theorem6.edge z (i+1) - u) i
    rw [show u + (Theorem6.edge z (i+1) - u) = Theorem6.edge z (i+1) by ring,
      StrictCharts.affine_top] at h2
    rw [Tu]
    linarith
  exact ⟨good.1, by linarith, good.2⟩

/-- **Heights along a run of steps above 1:** `h(T^s a) + s = h(a)`. -/
theorem iterate_height {P a : ℚ} (ih : IH P) (fa : IsFusible a) (aP : a < P) :
    ∀ s : ℕ, (∀ i < s, 1 ≤ T^[i] a) →
      IsFusible (T^[s] a) ∧ T^[s] a ≤ a ∧ hmax (T^[s] a) + s = hmax a := by
  intro s
  induction s with
  | zero => intro _; exact ⟨fa, le_rfl, by simp⟩
  | succ s ihs =>
    intro ge
    obtain ⟨f, le, h⟩ := ihs (fun i hi => ge i (by omega))
    obtain ⟨f', lt', h'⟩ := T_step ih f (ge s (by omega)) (by linarith)
    rw [Function.iterate_succ_apply']
    exact ⟨f', by linarith, by omega⟩

/-- **The lag is at most the height ("s' ≤ h(a)").** -/
theorem lag_le_height {P a : ℚ} (ih : IH P) (fa : IsFusible a) (aP : a < P)
    {b : OmegaBase} {s : ℕ} (lag : Lag b a s) : s ≤ hmax a := by
  have b1 : (1:ℚ) ≤ b.val := b.2.2
  have := (iterate_height ih fa aP s (fun i hi => by linarith [lag.2 i hi])).2.2
  omega

/-- **A lag read from a later start:** the lag of b at `T^s a` is `s₁ − s`. -/
theorem lag_shift {b : OmegaBase} {a : ℚ} {s s₁ : ℕ} (lag : Lag b a s₁) (le : s ≤ s₁) :
    Lag b (T^[s] a) (s₁ - s) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel le]
    exact lag.1
  · rw [← Function.iterate_add_apply]
    exact lag.2 _ (by omega)

/-! ## Grid arithmetic -/

theorem grid_div {u : ℚ} {n : ℕ} (g : EnxLimit.Grid u n) (t : ℕ) :
    EnxLimit.Grid (u / 2^t) (n + t) := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by rw [pow_add, div_div]⟩

/-- A ceiling core lies on the grid one below its clock (`depth`, `run_clock`;
"ν(b') ≤ m_B"). -/
theorem core_grid {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    EnxLimit.Grid c.core (S3Core.clock k c.p c.i - 1) := by
  rcases Nat.eq_zero_or_pos c.j with j0 | jp
  · have e := Splits.sj_eq c.core c.j
    rw [c.run, j0, pow_zero, div_one, add_sub_cancel_right] at e
    obtain ⟨g, lg⟩ := StrictCharts.least_exists c.lag.1
    have d := c.depth g lg
    rw [← e]
    exact gUp lg.1 (by omega)
  · have := c.run_clock jp
    exact Splits.gridF c.limit.1 (by omega)

/-! ## The next edge at x and the gap below its lift -/

/-- **The next edge at x.** With the old projection `(b, a, s, N)` and the new
one `(b', a, s₁, N₁)`, `s < s₁`: the next edge E at `x = T^s a` is a priced bottom with
`x < E ≤ Y'`, aligned at `h(Y')+1+n`, and the new midpoint lies at least `b_K` below the lift of
E, `K = h(Y)+1+n`. -/
theorem next_edge_gap {P : ℚ} (ih : IH P) {b b' : OmegaBase} {a N N₁ : ℚ} {s s₁ : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (aP : a + 1 ≤ P)
    (pr₁ : Projection b' a s₁ N₁) (lt : s < s₁) (n : ℕ) :
    ∃ E, BottomPrice E ∧ T^[s] a < E ∧ E ≤ (T^[s] a + b.val + 1)/2 ∧
      EnxLimit.Grid E (hmax ((T^[s] a + b.val + 1)/2) + 1 + n) ∧
      (a + N₁)/2 + bit (hmax ((a+N)/2) + 1 + n) ≤
        up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s E := by
  set x := T^[s] a with hx
  have fx : IsFusible x := pr.2.2.1
  have b'1 : (1:ℚ) ≤ b'.val := b'.2.2
  have bx : b'.val + 1 ≤ x := pr₁.1.2 s lt
  have x1 : 1 ≤ x := by linarith
  have iv := strip_spec x1
  set z := base x with hz
  set i := idx x with hi'
  have fz : IsFusible z := iv.1
  have lo : Theorem6.edge z i ≤ x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x < Theorem6.edge z (i+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  have z1 : 1 ≤ z := (base_spec x1).2.2 1 R2.one_fus (by linarith)
  have b'z : b'.val ≤ z := (base_spec x1).2.2 b'.val b'.2.1 (by linarith)
  have z1x : z + 1 ≤ x := by
    have := (Theorem6.edge_strict z).monotone (Nat.zero_le i)
    rw [Theorem6.edge_zero] at this
    linarith
  have zb : z < b.val := by linarith [pr.1.1]
  have Sb : z + gapOf z ≤ b.val := by
    by_contra! h
    exact (succ_eq fz).2 b.val b.2.1 ⟨zb, h⟩
  have key : (Theorem6.edge z i + (z + gapOf z) + 1)/2 = Theorem6.edge z (i+1) := by
    show (z + gapOf z + 1 - gapOf z / 2^i + (z + gapOf z) + 1)/2 =
      z + gapOf z + 1 - gapOf z / 2^(i+1)
    ring
  -- heights: h(Y') ≥ h(x)+1 and h(x) ≥ h(z)+i+2 (as in S3Link.next_edge)
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax b.2.1) (S3Link.leg pr)
  have hY' := le_hmax tree
  have xa : x ≤ a :=
    (iterate_height ih fa (by linarith) s (fun i hi => by linarith [pr.1.2 i hi, b.2.2])).2.1
  have xP : x < P := by linarith
  have good := ih x fx xP z _ i iv
  have Tx : T x = ref x z i := StrictCharts.half_open fz lo hi
  have Tlow : z + 1 - bit (hmax z + 1 + i) ≤ T x := by
    have h1 := S3Link.T_bottom fz i
    rw [(StrictCharts.lower_endpoint fz i).1] at h1
    have h2 := StrictCharts.affine z (Theorem6.edge z i) (x - Theorem6.edge z i) i
    rw [show Theorem6.edge z i + (x - Theorem6.edge z i) = x by ring, h1] at h2
    rw [Tx, h2]
    linarith
  have Tup : T x < z + 1 := by
    have h2 := StrictCharts.affine z x (Theorem6.edge z (i+1) - x) i
    rw [show x + (Theorem6.edge z (i+1) - x) = Theorem6.edge z (i+1) by ring,
      StrictCharts.affine_top] at h2
    rw [Tx]
    linarith
  have hT : hmax z + 1 + i ≤ hmax (T x) := by
    by_contra! small
    have fT : IsFusible (T x) := by rw [Tx]; exact good.1
    have gT : EnxLimit.Grid (T x) (hmax z + i) := Splits.gridF fT (by omega)
    have g1 : EnxLimit.Grid (z + 1) (hmax z + i) := gAdd (Splits.gridF fz (by omega)) (gOne _)
    have st := gStep gT g1 Tup
    have bl : bit (hmax z + 1 + i) < bit (hmax z + i) := Theorem6.bit_lt (by omega)
    linarith
  have hxz : hmax x = hmax (ref x z i) + 1 := good.2
  rw [← Tx] at hxz
  obtain ⟨_, _, _, gE⟩ := S3Link.edge_fusion fz z1 i
  set E := Theorem6.edge z (i+1) with hE
  have gE' : EnxLimit.Grid E (hmax ((x + b.val + 1)/2) + 1 + n) :=
    gUp gE (by have := le_max_left (hmax x) (hmax b.val); omega)
  have EY : E ≤ (x + b.val + 1)/2 := by linarith
  have EP : E ≤ P := by
    have := pr.1.1
    have := pr.2.2.2.1
    linarith
  -- E − x ≥ b_{h(x)}: both on grid h(x)
  have gEx : EnxLimit.Grid E (hmax x) := gUp gE (by omega)
  have gap0 : x + bit (hmax x) ≤ E := gStep (Splits.gridF fx le_rfl) gEx hi
  -- the local first witness of b' at x is at most E
  have wE : OrderedOmegaDerivative b' E := orderedOmegaDerivative_bottom b' (i+1) fz b'z
  obtain ⟨s₂, N₂, pr₂, N₂E⟩ := S3Project.projection ih b' fx (by linarith) hi EP wE
  have hs₂ : s₂ = s₁ - s := S3Project.Lag.unique pr₂.1 (lag_shift pr₁.1 lt.le)
  have e₂ : N₂ - x = (b'.val + 1 - T^[s₁] a) / 2^(s₁ - s) := by
    have := pr₂.2.2.2.2.1
    rw [hs₂, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le] at this
    exact this
  have e₁ : N₁ - a = (b'.val + 1 - T^[s₁] a) / 2^s₁ := pr₁.2.2.2.2.1
  have pos : (0:ℚ) < 2^s := by positivity
  have hN₁ : N₁ - a = (N₂ - x) / 2^s := by
    rw [e₁, e₂, div_div, ← pow_add, Nat.sub_add_cancel lt.le]
  have hN : N - a = (b.val + 1 - x) / 2^s := pr.2.2.2.2.1
  have hup : up ((a+N)/2) ((x + b.val + 1)/2) s E = a + (E - x) / 2^s := by
    show (a+N)/2 - ((x + b.val + 1)/2 - E) / 2^s = _
    rw [show N = a + (b.val + 1 - x) / 2^s by linarith]
    field_simp
    ring
  -- K ≥ h(x) + s + 1, so b_K ≤ b_{h(x)}/2^(s+1)
  have hY := pr.2.2.2.2.2.2.2
  have mx := le_max_left (hmax x) (hmax b.val)
  have hxx : hmax x = hmax (T^[s] a) := rfl
  have bK : bit (hmax ((a+N)/2) + 1 + n) ≤ bit (hmax x) / 2^(s+1) := by
    rw [← S3Amplify.bit_add]
    exact bit_le (by omega)
  have d1 : (N₂ - x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have d2 : bit (hmax x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have split : (E - x) / 2^s = (E - x) / 2^(s+1) + (E - x) / 2^(s+1) := by
    rw [pow_succ]; field_simp; ring
  have mid : (a + N₁)/2 = a + (N₂ - x) / 2^(s+1) := by
    rw [show N₁ = a + (N₂ - x) / 2^s by linarith, pow_succ]
    field_simp
    ring
  refine ⟨E, S3Link.positive_edge_price ih fz z1 i EP (Translate.translate_price fz z1),
    hi, EY, gE', ?_⟩
  rw [hup, mid]
  linarith

/-- **The new midpoint's depth ((10)): at most `1 + max(h(a), s₁ + ν(b'))`.** -/
theorem new_mid_grid {P : ℚ} (ih : IH P) {b' : OmegaBase} {a N₁ : ℚ} {s₁ ν : ℕ}
    (fa : IsFusible a) (aP : a < P) (pr₁ : Projection b' a s₁ N₁)
    (gb : EnxLimit.Grid b'.val ν) :
    EnxLimit.Grid ((a + N₁)/2) (max (hmax a + 1) (s₁ + 1 + ν)) := by
  have b'1 : (1:ℚ) ≤ b'.val := b'.2.2
  obtain ⟨-, -, hh⟩ := iterate_height ih fa aP s₁ (fun i hi => by linarith [pr₁.1.2 i hi])
  set G := max (hmax a + 1) (s₁ + 1 + ν) with hG
  have G1 : hmax a + 1 ≤ G := le_max_left _ _
  have G2 : s₁ + 1 + ν ≤ G := le_max_right _ _
  have gx : EnxLimit.Grid (T^[s₁] a) (G - (s₁ + 1)) := Splits.gridF pr₁.2.2.1 (by omega)
  have gd : EnxLimit.Grid (b'.val + 1 - T^[s₁] a) (G - (s₁ + 1)) :=
    gSub (gAdd (gUp gb (by omega)) (gOne _)) gx
  have gq := grid_div gd (s₁ + 1)
  rw [Nat.sub_add_cancel (by omega)] at gq
  have e : (a + N₁)/2 = a + (b'.val + 1 - T^[s₁] a) / 2^(s₁+1) := by
    rw [show N₁ = a + (b'.val + 1 - T^[s₁] a) / 2^s₁ by linarith [pr₁.2.2.2.2.1], pow_succ]
    field_simp
    ring
  rw [e]
  exact gAdd (Splits.gridF fa (by omega)) gq

/-! ## The form of the smaller reset's inputs -/

/-- **`SmallEdge`.** As
`LeafJointSmaller`'s `SmallEdge`, but the new midpoint is not asked to be aligned at K. Instead its
depth G fits the landing (`G + s ≤ 2K + 2`, "this fits") and it lies at least `b_K`
below the lift of E ("the departure cannot pass it"). -/
def SmallEdgeGap : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr →
    ∀ {B' : ℚ} (c : S3Core.CeilingCore P v B' (k+1)), Lowered st.cB c →
    ∀ {s₁ : ℕ} {N₁ : ℚ}, S3Project.Projection (baseOf c) st.cA.core s₁ N₁ → st.s < s₁ →
    s₁ + 2 ≤ st.K ∧
    ∃ (x Y' E : ℚ) (G : ℕ), MarkLift st.cA.core x Y Y' st.s ∧ BottomPrice E ∧
      x < E ∧ E ≤ Y' ∧ EnxLimit.Grid E (hmax Y' + 1 + kk) ∧
      EnxLimit.Grid ((st.cA.core + N₁) / 2) G ∧ G + st.s ≤ 2 * (hmax Y + 1 + kk) + 2 ∧
      (st.cA.core + N₁) / 2 + bit (hmax Y + 1 + kk) ≤ up Y Y' st.s E

/-- A core is at most its stage, and the old larger core is below `v < P`. -/
theorem core_le_stage {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) : c.core ≤ c.stage := by
  have h := S3Core.sj_ge c.core c.j; rwa [c.run] at h

/-- **`SmallEdgeGap` holds.** -/
theorem smallEdgeGap : SmallEdgeGap := by
  intro P v X V r n D l H k data Y kk st fr S B' c lowc s₁ N₁ pr₁ hs
  have ih := data.ih
  have fa : IsFusible st.cA.core := st.cA.limit.1
  have aP : st.cA.core + 1 ≤ P := by
    have := core_le_stage st.cA; have := st.cA.stage_le; have := data.cut; linarith
  have pr := st.proj
  -- N ≤ a + 1 ≤ P (as in `LeafJointThreeShifts` `N_le`)
  have NP : st.N ≤ P := by
    have e := pr.2.2.2.2.1
    have bx := pr.2.2.2.1
    have d : ((baseOf st.cB).val + 1 - T^[st.s] st.cA.core) / 2 ^ st.s ≤
        (baseOf st.cB).val + 1 - T^[st.s] st.cA.core :=
      div_le_self (by linarith [pr.1.1]) (one_le_pow₀ (by norm_num))
    linarith
  have hY : (st.cA.core + st.N)/2 = Y := S.hY
  have hK := S.hK
  have hYa := pr.2.2.2.2.2.2.1
  have hYx := pr.2.2.2.2.2.2.2
  -- s₁ ≤ h(a) ≤ h(Y) − 1
  have sa := lag_le_height ih fa (by linarith) pr₁.1
  have hK' : st.K = hmax ((st.cA.core + st.N)/2) + 1 + kk := by rw [hY]; exact hK
  have sK : s₁ + 2 ≤ st.K := by omega
  refine ⟨sK, ?_⟩
  -- the next edge and the gap
  obtain ⟨E, bp, xE, EY, gE, gap⟩ := next_edge_gap ih fa pr NP aP pr₁ hs kk
  -- the depth of the new midpoint: ν(b') ≤ m_B, s₁ ≤ K − 2, m_B + s ≤ K + 1
  have gb : EnxLimit.Grid (baseOf c).val (S3Core.clock (k+1) c.p c.i - 1) := core_grid c
  have gm := new_mid_grid ih fa (by linarith) pr₁ gb
  have cyc := lowc.2.2.2
  have cl := Leaf_jointtrace.clocks S
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  have L := S3Link.markLift ih fa pr NP
  rw [hY] at L gap hYa hYx
  refine ⟨_, _, E, _, L, bp, xE, EY, gE, gm, ?_, gap⟩
  rw [← hK]
  rcases le_total (hmax st.cA.core + 1) (s₁ + 1 + (S3Core.clock (k + 1) c.p c.i - 1)) with h | h
  · rw [max_eq_right h]
    rcases cl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rw [max_eq_left h]
    rcases cl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **`SmallEdge` is `SmallEdgeGap` plus the new midpoint aligned at K.** The grid-K field is
the only one of `LeafJointSmaller`'s `SmallEdge` not proved here -/
def GridK : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr →
    ∀ {B' : ℚ} (c : S3Core.CeilingCore P v B' (k+1)), Lowered st.cB c →
    ∀ {s₁ : ℕ} {N₁ : ℚ}, S3Project.Projection (baseOf c) st.cA.core s₁ N₁ → st.s < s₁ →
    EnxLimit.Grid ((st.cA.core + N₁) / 2) (hmax Y + 1 + kk)

theorem smallEdge_of_grid (g : GridK) : Leaf_jointsmaller.SmallEdge := by
  intro P v X V r n D l H k data Y kk st fr S B' c lowc s₁ N₁ pr₁ hs
  obtain ⟨sK, x, Y', E, G, L, bp, xE, EY, gE, -, -, gap⟩ := smallEdgeGap data st fr S c lowc pr₁ hs
  have := bit_pos (hmax Y + 1 + kk)
  exact ⟨sK, x, Y', E, L, bp, xE, EY, gE, g data st fr S c lowc pr₁ hs, by linarith⟩

/-! ## The departure below the lifted edge -/

/-- **`S3Amplify.bottom_walk` with the landing condition.** A grid visit to an aligned
limit E ≤ Y at precision ≥ Q (Q = h(Y)+1+n), the departure at that precision (landing height
≥ 2p+1−σ), then a grid visit to y. Instead of y on grid G it asks y at least `b_G` below E and
y on any grid fitting the landing: `G' + σ ≤ 2Q + 2`. -/
theorem gap_bottom_walk {Y E y : ℚ} {G G' σ : ℕ} (fY : IsFusible Y) (n : ℕ) (lE : Limit E)
    (price : ∀ p, G ≤ p → hmax E < p → 2*p + 1 ≤ hmax (E - bit p) + σ)
    (gE : EnxLimit.Grid E G) (EY : E ≤ Y) (cap : G ≤ hmax Y + 1 + n)
    (fy : IsFusible y) (gy : EnxLimit.Grid y G') (fit : G' + σ ≤ 2*(hmax Y + 1 + n) + 2)
    (gap : y + bit G ≤ E) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax y + 1 + m + σ := by
  obtain ⟨d, m, visit, prec, _⟩ := grid_visit_trace lE.1 fY lE.2.1.le EY n G gE (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = hmax E + m + 1 := ⟨_, rfl⟩
  have gx : EnxLimit.Grid E p := Splits.gridF lE.1 (by omega)
  have f := limit_sub_grid lE.1 lE.2.1 lE.2.2 gx
  have gain := price p (by omega) (by omega)
  change IsFusible (E - bit p) at f
  have bp : bit p ≤ bit G := bit_le (by omega)
  have yl : y ≤ E - bit p := by linarith
  have ypos : 0 ≤ y := fy.nonneg
  obtain ⟨e, k, trace, prec2, _⟩ :=
    grid_visit_trace fy f ypos yl 0 G' gy (by omega)
  have step : T (cellR E m) = cellR (E - bit p) 0 := by
    rw [T_cellR lE.1, hp]
    unfold cellR bit gapOf
    ring
  have bpos := bit_pos G
  have start : y + 1 ≤ cellR E m := by
    have h := div_le_self (gapOf_pos E).le
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^m)
    unfold cellR
    linarith
  refine ⟨d + (e + 1), k,
    (visit.lower (by linarith)).append (.step start (by rw [step]; exact trace)), ?_⟩
  omega

/-- **`S3Amplify.lifted_bottom_walk`.** -/
theorem lifted_gap_walk {a x Y Y' E y : ℚ} {s n G' : ℕ} (L : MarkLift a x Y Y' s)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (fy : IsFusible y) (gy : EnxLimit.Grid y G') (fit : G' + s ≤ 2*(hmax Y + 1 + n) + 2)
    (gap : y + bit (hmax Y + 1 + n) ≤ up Y Y' s E) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax y + 1 + m + s := by
  obtain ⟨lE, gEl, price⟩ := L.bottom bp xE EY (by omega) gE
  have eq : hmax Y' + 1 + n + s = hmax Y + 1 + n := by rw [L.top]; omega
  rw [eq] at gEl
  exact gap_bottom_walk L.fY n lE (fun p hp => price p (by omega)) gEl
    (S3Amplify.up_le EY) le_rfl fy gy fit gap

/-- **`S3Amplify.reset_smaller`.** The same conclusion:
K' ≥ 2K − s + 2 at the new midpoint and, with s' + 2 ≤ K, K' − s' ≥ K − s + 4. -/
theorem reset_smaller_gap {a x Y Y' E Ynew : ℚ} {s n s' G' : ℕ} (L : MarkLift a x Y Y' s)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (fnew : IsFusible Ynew) (gnew : EnxLimit.Grid Ynew G')
    (fit : G' + s ≤ 2*(hmax Y + 1 + n) + 2)
    (gap : Ynew + bit (hmax Y + 1 + n) ≤ up Y Y' s E)
    (sK : s ≤ hmax Y + 1 + n) (lag : s' + 2 ≤ hmax Y + 1 + n) :
    ∃ d m, CellTrace (Ynew + 1) (cellR Y n) d (cellR Ynew m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax Ynew + 1 + m + s ∧
      (hmax Y + 1 + n - s) + 4 + s' ≤ hmax Ynew + 1 + m := by
  obtain ⟨d, m, tr, pr⟩ := lifted_gap_walk L bp xE EY gE fnew gnew fit gap
  exact ⟨d, m, tr, pr, by omega⟩

/-! ## Case 1 of the joint trace on the form

`LeafJointSmaller`'s `smaller_arms`, with `SmallEdge` replaced by the proved
`smallEdgeGap` and `S3Amplify.reset_smaller` by `reset_smaller_gap` (same conclusion). Every
other line is `LeafJointSmaller`'s; its definitions (`interMid`, `frMid`, `same_core`, `margins`,
`clock_pos`) are imported, not restated. -/

/-- **Case 1 for a fixed naming of the arms** (`LeafJointSmaller`'s `smaller_arms` without `SmallEdge`). -/
theorem smaller_arms (lt : Leaf_limitcell2.LimitTrace)
    {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1))
    (S : Setup data st fr) (sm : Smaller st fr) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hA : st.A = roof x k) (hB : st.B = roof y k)
    (dx : roof x (k+1) + bit (k+1) = roof x k) (dy : roof y (k+1) + bit (k+1) = roof y k) :
    Goal st fr := by
  have kl : k < l := by have := S.kD; have := data.start; omega
  -- the new smaller-side core b' named by the case condition, and its projection at old a
  obtain ⟨B', c, lowc, s₁, N₁, pr, hs⟩ : ∃ (B' : ℚ) (c : S3Core.CeilingCore P v B' (k+1)),
      Lowered st.cB c ∧ ∃ (s₁ : ℕ) (N₁ : ℚ),
        S3Project.Projection (baseOf c) st.cA.core s₁ N₁ ∧ st.s < s₁ := by
    rcases sm with ⟨⟨-, LB⟩, s₁, N₁, pr, hs⟩ | ⟨⟨-, LB⟩, s₁, N₁, pr, hs⟩
    · exact ⟨_, fr.cB, LB, s₁, N₁, pr, hs⟩
    · exact ⟨_, fr.cA, LB, s₁, N₁, pr, hs⟩
  -- arm y's ceiling core at column k+1; it is b'
  have armsy : (y = V - bit H ∧ x = X + bit H) ∨ (y = X + bit H ∧ x = V - bit H) := by
    rcases arms with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨By, cy, hBy⟩ : ∃ (By : ℚ) (_ : S3Core.CeilingCore P v By (k+1)), By = roof y (k+1) :=
    Leaf_onemove.core_at data (k := k+1) (by have := S.k0k; omega) kl armsy
  have lowy : Lowered st.cB cy := Leaf_jointlanding.lowered_of dy hB hBy st.cB S.jb cy
  obtain ⟨hcore, hj⟩ := Leaf_jointsmaller.same_core lowc lowy
  have hb : baseOf c = baseOf cy := Subtype.ext hcore
  rw [hb] at pr
  -- step 1: the smaller reset (S3Amplify.reset_smaller)
  obtain ⟨lag, x', Y', E, G, L, bp, xE, EY, gE, gnew, fit, gap⟩ := smallEdgeGap data st fr S cy lowy pr hs
  have cl := Leaf_jointtrace.clocks S
  have mA : st.mA = S3Core.clock k st.cA.p st.cA.i := rfl
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  have pB := Leaf_jointsmaller.clock_pos st.cB
  have hK := S.hK
  have sK : st.s ≤ hmax Y + 1 + kk := by omega
  have fnew : IsFusible ((st.cA.core + N₁) / 2) := pr.2.2.2.2.2.1
  obtain ⟨d₁, m₁, t₁, g1, g2⟩ := reset_smaller_gap (s' := s₁) L bp xE EY gE fnew gnew fit gap sK
    (by omega)
  -- the intermediate walk state (a on grid k, b' on grid k+1)
  have ord : cy.stage ≤ st.cA.stage := by
    have := bit_pos (S3Core.clock k st.cB.p st.cB.i)
    have := st.order
    rw [lowy.2.1]; linarith
  let m := Leaf_jointsmaller.interMid hA hBy st.cA cy ord pr m₁
  have j0 : m.jx = 0 := S.ja
  have mx_e : m.mx = ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((S3Core.clock k st.cA.p st.cA.i + 1 : ℕ) : ℤ) - cy.j := by
    show ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((S3Core.clock (k+1) st.cA.p st.cA.i : ℕ) : ℤ) - cy.j = _
    rw [clock_lift st.cA]
  have my_e : m.my = ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) - s₁ -
      ((S3Core.clock (k+1) cy.p cy.i : ℕ) : ℤ) - st.cA.j := rfl
  have τ_e : m.τ = ((0 : ℕ) : ℤ) + ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((k+1 : ℕ) : ℤ) - st.cA.j - cy.j := rfl
  have cyc : S3Core.clock (k+1) cy.p cy.i = S3Core.clock k st.cB.p st.cB.i + 1 := lowy.2.2.2
  have rJ : cy.j + 1 ≤ S3Core.clock (k+1) cy.p cy.i ∨ cy.j = 0 := Leaf_jointtrace.run_le cy
  have ja := S.ja
  -- "leaving the larger move funded": rule 1's condition
  have cond : Cond m.jx m.jy m.mx m.my m.ex m.ey := by
    refine Or.inr (Or.inl ⟨j0, ?_, ?_⟩)
    · rw [mx_e]; push_cast; omega
    · rw [my_e]; push_cast; omega
  -- step 2: rule 1, the one limit change of arm x (Leaf_limitcell2.LimitTrace)
  let m1 := Leaf_jointsmaller.frMid (P := P) (v := v) arms fr
  have xl := Leaf_limitcell2.lowered data S.k0k kl arms dx m j0 m1
  obtain ⟨d₂, kk', t, hx, -, hy, hτ⟩ := lt data S.k0k kl arms dx (Or.inr rfl) m
    (by show ((0 : ℕ) : ℤ) = 0; simp) rfl rfl rfl j0 cond m1 xl
  have eA : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).A0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - (S3Core.clock (k+1) fr.cA.p fr.cA.i : ℕ) - fr.cB.j := rfl
  have eB : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).B0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - fr.s - (S3Core.clock (k+1) fr.cB.p fr.cB.i : ℕ) -
        fr.cA.j := rfl
  have eτ : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).τ =
      (d₂ : ℤ) + ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) - fr.cA.j - fr.cB.j := rfl
  have hm := Leaf_jointsmaller.margins (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t))
  rw [eA, eB] at hm
  rw [eτ, τ_e] at hτ
  rw [mx_e] at hx
  rw [my_e] at hy
  have ht := Leaf_jointtrace.tau_eq S
  -- the trace: the reset, then rule 1, above 2
  have Y1 : (2 : ℚ) ≤ (st.cA.core + N₁) / 2 + 1 := by
    have := WalkAdapter.core_one st.cA
    have := pr.2.1.1
    linarith
  have tr : CellTrace 2 (cellR Y kk) (d₁ + d₂) (cellR fr.Y kk') := (t₁.lower Y1).append t
  refine ⟨d₁ + d₂, kk', tr, ?_, ?_, ?_⟩
  · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> rw [h2] at hy <;>
      push_cast at hx hy ⊢ <;> omega
  · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> rw [h2] at hy <;>
      push_cast at hx hy ⊢ <;> omega
  · push_cast at hτ ⊢; omega

/-- **`Leaf_jointtrace.SmallerFirst`, PROVED UNDER
`Leaf_limitcell2.LimitTrace` only.** `LeafJointSmaller`'s `SmallEdge` is no longer needed. -/
theorem smallerFirst (lt : Leaf_limitcell2.LimitTrace) : SmallerFirst := by
  intro P v X V r n D l H k data Y kk st fr S sm
  rcases st.sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact smaller_arms lt data st fr S sm (Or.inl ⟨rfl, rfl⟩) hA hB S.dV S.dX
  · exact smaller_arms lt data st fr S sm (Or.inr ⟨rfl, rfl⟩) hA hB S.dX S.dV

/-- `SmallerFirst` from `LeafLimitCell2`'s split (`FixedTrace`, `ResetTrace`). -/
theorem smallerFirst_split (fixed : Leaf_limitcell2.FixedTrace)
    (reset : Leaf_limitcell2.ResetTrace) : SmallerFirst :=
  smallerFirst (Leaf_limitcell2.limitTrace fixed reset)

/-- **`Leaf_jointlanding.JointTrace`** with case 1 discharged, no `SmallEdge`. -/
theorem jointTrace (lt : Leaf_limitcell2.LimitTrace)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) :
    Leaf_jointlanding.JointTrace :=
  Leaf_jointtrace.jointTrace (smallerFirst lt) amp wit nr sr h3

/-- **`CWDouble.JointMove`** with case 1 discharged, no `SmallEdge`. -/
theorem jointMove (lt : Leaf_limitcell2.LimitTrace)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) : CWDouble.JointMove :=
  Leaf_jointtrace.jointMove (smallerFirst lt) amp wit nr sr h3

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.T_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.iterate_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.lag_le_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.lag_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.grid_div
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.core_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.next_edge_gap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.new_mid_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.core_le_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.smallEdgeGap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.smallEdge_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.gap_bottom_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.lifted_gap_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.reset_smaller_gap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.smaller_arms
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.smallerFirst
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.smallerFirst_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.jointTrace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_smalledge.jointMove
