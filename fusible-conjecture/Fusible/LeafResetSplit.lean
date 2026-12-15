-- ResetTraceSplit always gains one on both margins and on τ. With the other margin at least −1 it restores the moving exception and gains two on τ.
module

public import Fusible.LeafJointSmaller
public import Fusible.LeafLimitSplit

@[expose] public section

/-! The reset branch of one limit change is the resets read at the new state:

* larger change: x is the larger side and stays larger, `I = 0`, and
  amplification plus transport give `K' ≥ 2K − s + 2` and `K' − s' ≥ (K − s) + (K − m_A) + 2`;
* smaller change: x is the smaller side and stays smaller, and the lifted
  edge gives `K' ≥ 2K − s + 2` and `K' − s' ≥ K − s + 4`.

`Gain` records these two outcomes; `ResetGain` asks for them (with the trace) at the state.
`reset_pays` is the count: with arm y's clock and run kept, arm x's clock kept (`XLowered`), and
the run below the clock, both margins gain one and τ gains one under `Cond`, and τ gains
two with the moving exception restored when the other margin is at least −1. The single case
where τ+2 is not paid is the larger reset at `s = K + 1`, which `Cond`'s third case (other margin
−2) allows. `ofLarger` and `ofSmaller` read `S3Amplify.reset_larger` and
`reset_smaller` as `Gain`. The split form is then built into `Leaf_limitsplit.LimitCellSplit`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetsplit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered revisit visitOf mx_eq my_eq τ_eq)
noncomputable section

/-! ## The two reset outcomes -/

/-- **The reset gains** in a `Mid` reading: `fl`, `fl'` the old and new order flags (false:
arm x is the larger side A), `K`, `s` the old precision and lag, `K'`, `s'` the new ones, `I` the
new run of arm x. Larger change: order kept with x larger, `I = 0`,
`K' ≥ 2K − s + 2` and `K' − s' ≥ K − s + 2` (the `+ (K − m_A)` dropped, it is ≥ 0).
Smaller change: order kept with x smaller, `K' ≥ 2K − s + 2`,
`K' − s' ≥ K − s + 4`. Written additively (no truncated subtraction). -/
def Gain (fl fl' : Bool) (K s K' s' I : ℕ) : Prop :=
  (fl = false ∧ fl' = false ∧ I = 0 ∧ 2*K + 2 ≤ K' + s ∧ K + 2 + s' ≤ K' + s) ∨
  (fl = true ∧ fl' = true ∧ 2*K + 2 ≤ K' + s ∧ K + 4 + s' ≤ K' + s)

/-- `S3Amplify.reset_larger`'s two precision bounds give `Gain` (larger change). -/
theorem gain_larger {K s K' s' mA : ℕ} (sK : s ≤ K) (mK : mA ≤ K)
    (h1 : 2*K + 2 ≤ K' + s) (h2 : (K - s) + (K - mA) + 2 + s' ≤ K') :
    Gain false false K s K' s' 0 :=
  Or.inl ⟨rfl, rfl, rfl, h1, by omega⟩

/-- `S3Amplify.reset_smaller`'s two precision bounds give `Gain` (smaller change). -/
theorem gain_smaller {K s K' s' I : ℕ} (sK : s ≤ K)
    (h1 : 2*K + 2 ≤ K' + s) (h2 : (K - s) + 4 + s' ≤ K') :
    Gain true true K s K' s' I :=
  Or.inr ⟨rfl, rfl, h1, by omega⟩

/-! ## The count -/

/-- **The reset count.** Arm x moves (`jx = 0`, `d₀ = 0`); arm
y's clock and run are kept; arm x's clock is kept (the delayed increment, `XLowered`); the new
run is below the clock; both clocks are at least one; `Cond` gives `mx ≥ −1`,
`my ≥ −2`. Then the reset gains pay both margins +1 and τ+1; the moving margin ends ≥ 1 when it
was ≥ 0; and when `my ≥ −1` the moving margin ends ≥ 1 and τ gains two. -/
theorem reset_pays {P v x y : ℚ} {gx gx' gy c : ℕ} {R R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c R') (g : Gain m.flip m'.flip m.K m.s m'.K m'.s m'.jx)
    (hcx : clx m' = clx m) (hcy : clx m'.swap = clx m.swap) (hjy : m'.jy = m.jy)
    (j0 : m.jx = 0) (d0 : m.d0 = 0) (hd : 0 ≤ m'.d0)
    (run : m'.jx + 1 ≤ clx m' ∨ m'.jx = 0) (cx1 : 1 ≤ clx m) (cy1 : 1 ≤ clx m.swap)
    (mx1 : -1 ≤ m.mx) (my2 : -2 ≤ m.my) :
    m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ ∧ (0 ≤ m.mx → 1 ≤ m'.mx) ∧
      (-1 ≤ m.my → 1 ≤ m'.mx ∧ m.τ + 2 ≤ m'.τ) := by
  have ex := mx_eq m
  have ey := my_eq m
  have et := τ_eq m
  have ex' := mx_eq m'
  have ey' := my_eq m'
  have et' := τ_eq m'
  rw [hcx] at ex' run
  rw [hcy] at ey'
  rw [hjy] at ex' et'
  rw [j0] at ey et
  rw [d0] at et
  rcases g with ⟨f, f', I0, g1, g2⟩ | ⟨f, f', g1, g2⟩
  · rw [f] at ex ey
    rw [f'] at ex' ey'
    simp only [cond_false] at ex ey ex' ey'
    rw [I0] at ey' et'
    have h1 : 2*(m.K : ℤ) + 2 ≤ m'.K + m.s := by exact_mod_cast g1
    have h2 : (m.K : ℤ) + 2 + m'.s ≤ m'.K + m.s := by exact_mod_cast g2
    refine ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩ <;> omega
  · rw [f] at ex ey
    rw [f'] at ex' ey'
    simp only [cond_true] at ex ey ex' ey'
    have h1 : 2*(m.K : ℤ) + 2 ≤ m'.K + m.s := by exact_mod_cast g1
    have h2 : (m.K : ℤ) + 4 + m'.s ≤ m'.K + m.s := by exact_mod_cast g2
    have r : (m'.jx : ℤ) + 1 ≤ clx m ∨ m'.jx = 0 := by
      rcases run with h | h
      · left; exact_mod_cast h
      · right; exact h
    rcases r with r | r
    · refine ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩ <;> omega
    · rw [r] at ey' et'
      refine ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩ <;> omega

/-- `Cond` at a limit (`jx = 0`): the moving margin is at least −1, the other at least −2. -/
theorem cond_low {jx jy : ℕ} {mx my : ℤ} {ex ey : ℚ} (j0 : jx = 0)
    (c : Cond jx jy mx my ex ey) : -1 ≤ mx ∧ -2 ≤ my := by
  rcases c with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, -, h2⟩ <;> omega

/-! ## The split statement and the named input -/

/-- **`ResetTrace` in split form.** The setting of `LeafLimitCell2`'s
`ResetTrace` (lag changed, or order flipped at positive lag). Always: a trace from the visited
cell to a cell over the new projection whose state has both margins one larger and τ one larger.
When the other margin is at least −1, also the
moving exception restored and τ two larger. -/
def ResetTraceSplit : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)) →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf (v := v) t)).mx ∧
    m.my + 1 ≤ (revisit m1 (visitOf (v := v) t)).my ∧
    m.τ + 1 ≤ (revisit m1 (visitOf (v := v) t)).τ ∧
    (-1 ≤ m.my →
      (1 ≤ (revisit m1 (visitOf (v := v) t)).mx ∨
        S3Core.Eligible (revisit m1 (visitOf (v := v) t)).ex) ∧
      m.τ + 2 ≤ (revisit m1 (visitOf (v := v) t)).τ)

/-- **Named input: the reset at the state.** The
setting of `ResetTraceSplit`. Asked: a trace from the visited cell to a cell over the new
projection whose precision `K'` and the new lag `s'` meet `Gain` (the larger or the smaller
reset). `ofLarger` and `ofSmaller` give exactly this from `S3Amplify.reset_larger` and
`reset_smaller` (inputs `Transport`, `MarkLift`, `BottomPrice` and the amplification), once the
reset is matched to the state. -/
def ResetGain : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)) →
  ∃ (d kk' : ℕ), CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
    Gain m.flip m1.flip m.K m.s (hmax ((m1.cA.core + m1.N) / 2) + 1 + kk') m1.s m1.jx

/-! ## The resets read as `Gain` -/

/-- **Larger reset as `Gain`.** `S3Amplify.reset_larger` from the visited cell
`cellR Y n` to the new midpoint `Y' ≥ 1`, with x the larger side before and after and `I = 0`. -/
theorem ofLarger {a Y Y' : ℚ} {s n mA s' ν d₁ m₁ : ℕ}
    (amp : CellTrace (a + 1) (cellR Y n) d₁ (cellR a m₁))
    (gain : 2*(hmax Y + 1 + n) + 2 ≤ hmax a + 1 + m₁ + s)
    (tr : S3Amplify.Transport a Y' mA s' ν) (below : Y' ≤ a)
    (sK : s ≤ hmax Y + 1 + n) (mK : mA ≤ hmax Y + 1 + n)
    (guard : ν + 1 + mA + s ≤ 2*(hmax Y + 1 + n) + 2) (Y1 : 1 ≤ Y') :
    ∃ d kk', CellTrace 2 (cellR Y n) d (cellR Y' kk') ∧
      Gain false false (hmax Y + 1 + n) s (hmax Y' + 1 + kk') s' 0 := by
  obtain ⟨d, m, t, -, h1, h2⟩ := S3Amplify.reset_larger amp gain tr below sK mK guard
  have h1' : 2*(hmax Y + 1 + n) + 2 ≤ (hmax Y' + 1 + m) + s := by omega
  exact ⟨d, m, t.lower (by linarith), gain_larger sK mK h1' h2⟩

/-- **Smaller reset as `Gain`.** `S3Amplify.reset_smaller` from the visited cell
`cellR Y n` to the new midpoint `Ynew ≥ 1`, with x the smaller side before and after. -/
theorem ofSmaller {a x Y Y' E Ynew : ℚ} {s n s' I : ℕ} (L : S3Amplify.MarkLift a x Y Y' s)
    (bp : S3Amplify.BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (fnew : IsFusible Ynew) (gnew : EnxLimit.Grid Ynew (hmax Y + 1 + n))
    (below : Ynew < S3Amplify.up Y Y' s E)
    (sK : s ≤ hmax Y + 1 + n) (lag : s' + 2 ≤ hmax Y + 1 + n) (Y1 : 1 ≤ Ynew) :
    ∃ d kk', CellTrace 2 (cellR Y n) d (cellR Ynew kk') ∧
      Gain true true (hmax Y + 1 + n) s (hmax Ynew + 1 + kk') s' I := by
  obtain ⟨d, m, t, h1, h2⟩ :=
    S3Amplify.reset_smaller (s' := s') L bp xE EY gE fnew gnew below sK lag
  have h1' : 2*(hmax Y + 1 + n) + 2 ≤ (hmax Ynew + 1 + m) + s := by omega
  exact ⟨d, m, t.lower (by linarith), gain_smaller sK h1' h2⟩

/-! ## Main theorem: the split form from the reset gains -/

/-- **`ResetTraceSplit`, PROVED UNDER `ResetGain`.** The new state is `revisit m1 (visitOf t)`;
arm x's clock is kept (`XLowered`), arm y's clock and run are kept (`Leaf_limitcell2.y_clock`,
`CWDouble.y_stable`), the run is below the clock (`Leaf_jointtrace.run_le`), clocks are positive
(`Leaf_jointsmaller.clock_pos`), and `reset_pays` counts. -/
theorem resetSplit (gain : ResetGain) : ResetTraceSplit := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hf
  obtain ⟨d, kk', t, g⟩ := gain data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf
  let m' : Mid P v x y (k+1) gy (k+1) R := revisit m1 (visitOf (v := v) t)
  have hcx : clx m' = clx m := low.2.2
  have hcy : clx m'.swap = clx m.swap := Leaf_limitcell2.y_clock m m'
  have hjy : m'.jy = m.jy := (CWDouble.y_stable m m').1
  have run : m'.jx + 1 ≤ clx m' ∨ m'.jx = 0 := by
    obtain ⟨A, cx, -, hj, -, hc⟩ := xcore m'
    rw [← hj, ← hc]; exact Leaf_jointtrace.run_le cx
  have cx1 : 1 ≤ clx m := by
    obtain ⟨A, cx, -, -, -, hc⟩ := xcore m
    rw [← hc]; exact Leaf_jointsmaller.clock_pos cx
  have cy1 : 1 ≤ clx m.swap := by
    obtain ⟨A, cy, -, -, -, hc⟩ := xcore m.swap
    rw [← hc]; exact Leaf_jointsmaller.clock_pos cy
  obtain ⟨mx1, my2⟩ := cond_low j0 cond
  have hd : (0 : ℤ) ≤ m'.d0 := show (0 : ℤ) ≤ (d : ℤ) by positivity
  obtain ⟨a, b, c, -, e⟩ := reset_pays m m' g hcx hcy hjy j0 d0 hd run cx1 cy1 mx1 my2
  exact ⟨d, kk', t, a, b, c, fun h => ⟨Or.inl (e h).1, (e h).2⟩⟩

/-! ## Built into the consumers -/

/-- `Leaf_limitsplit.ExcReset` from the split form (its exceptional case, τ+1 only). -/
theorem excReset (reset : ResetTraceSplit) : Leaf_limitsplit.ExcReset := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond lo R1 m1
    hc hf
  have low := Leaf_limitcell2.lowered data hk kl arms dx m j0 m1
  obtain ⟨d, kk', t, a, b, c, -⟩ := reset data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf
  exact ⟨d, kk', t, a, b, c⟩

/-- `Leaf_limitsplit.NewFrame`: `LeafLimitCell2`'s `newMid` and `lowered`. -/
theorem newFrame : Leaf_limitsplit.NewFrame := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m j0
  obtain ⟨R1, ⟨m1⟩⟩ := Leaf_limitcell2.newMid data hk kl arms hgy m
  exact ⟨R1, m1, (Leaf_limitcell2.lowered data hk kl arms dx m j0 m1).2.2⟩

/-- `Leaf_limitsplit.ExcFixed` from `LeafLimitCell2`'s `FixedTrace` (its extra fields dropped). -/
theorem excFixed (fixed : Leaf_limitcell2.FixedTrace) : Leaf_limitsplit.ExcFixed := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond lo R1 m1
    hc hs hfl
  have low := Leaf_limitcell2.lowered data hk kl arms dx m j0 m1
  obtain ⟨d, kk', t, hK', -, -⟩ := fixed data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
  exact ⟨d, kk', t, hK'⟩

/-- **`Leaf_limitsplit.LimitCellMain` (other margin ≥ −1)** from `LeafLimitCell2`'s
`FixedTrace` and the split reset: as `LeafLimitCell2`'s `limitTrace`/`limitCell`, with the reset's
strong clause read at `−1 ≤ my`. -/
theorem limitCellMain (fixed : Leaf_limitcell2.FixedTrace) (reset : ResetTraceSplit) :
    Leaf_limitsplit.LimitCellMain := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 ⟨kk, hR, hK⟩ j0 cond my1
  obtain ⟨R1, ⟨m1⟩⟩ := Leaf_limitcell2.newMid data hk kl arms hgy m
  have low := Leaf_limitcell2.lowered data hk kl arms dx m j0 m1
  by_cases hf : m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)
  · obtain ⟨d, kk', t, hK', hd, run⟩ :=
      fixed data hk kl arms dx hgy m d0 hR rfl hK j0 cond m1 low hf.1 hf.2
    have hjy : (revisit m1 (visitOf (v := v) t)).jy = m.jy := (CWDouble.y_stable m _).1
    obtain ⟨a, b, c, e⟩ := Leaf_limitcell2.fixed_pays m (revisit m1 (visitOf (v := v) t)) hf.1
      hf.2 low.2.2 (Leaf_limitcell2.y_clock m _) hjy j0 d0 hK'
      (show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd) (cond_low j0 cond).1 run
    exact ⟨revisit m1 (visitOf (v := v) t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, Or.inl b,
      c, e⟩
  · obtain ⟨d, kk', t, a, b, -, e⟩ := reset data hk kl arms dx hgy m d0 hR rfl hK j0 cond m1 low hf
    exact ⟨revisit m1 (visitOf (v := v) t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, (e my1).1,
      b, (e my1).2⟩

/-- **`Leaf_limitsplit.LimitCellSplit`, PROVED UNDER `FixedTrace` and `ResetTraceSplit`.** -/
theorem limitCellSplit (fixed : Leaf_limitcell2.FixedTrace) (reset : ResetTraceSplit) :
    Leaf_limitsplit.LimitCellSplit :=
  Leaf_limitsplit.limitCellSplit (limitCellMain fixed reset) newFrame (excFixed fixed)
    (excReset reset)

/-- The same from the reset gains. -/
theorem limitCellSplit_gain (fixed : Leaf_limitcell2.FixedTrace) (gain : ResetGain) :
    Leaf_limitsplit.LimitCellSplit :=
  limitCellSplit fixed (resetSplit gain)

/-- **Walk** with the limit side from `FixedTrace` and `ResetGain`. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (fixed : Leaf_limitcell2.FixedTrace)
    (gain : ResetGain) (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble)
    (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaf_limitsplit.walk_split iw (limitCellSplit_gain fixed gain) joint hd atL

#print axioms gain_larger
#print axioms gain_smaller
#print axioms reset_pays
#print axioms cond_low
#print axioms ofLarger
#print axioms ofSmaller
#print axioms resetSplit
#print axioms excReset
#print axioms newFrame
#print axioms excFixed
#print axioms limitCellMain
#print axioms limitCellSplit
#print axioms limitCellSplit_gain
#print axioms walk_leaves

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetsplit
