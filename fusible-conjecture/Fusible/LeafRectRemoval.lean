-- `LeafRectRemoval`: the rectangle of case 3 of the joint trace, so that
-- `Leaf_jointthreeshifts.RunRemoval` and `Leaf_jointtrace.ThreeShifts` hold with no named input
module

public import Fusible.LeafRemovalShape
public import Fusible.LeafJointSmall

@[expose] public section

/-! **The rectangle.** Write `a, b` for the old cores (equal to their
stages, `j_A = j_B = 0`), `N` for the old first witness, `s` for the old lag and
`Y = (a+N)/2`; `a', b'` for the new cores with runs `I, J` (read by arm).

* **Runs are bits** (`run_gap`, `arm_run`). The lowered stage `a − b_{m_A}` is `S^I a'`.
  Since a lies on grid `m_A − 1`, a grid count gives `h(a') + I = m_A` when `I > 0`, so
  `a − S^t a' = b_{m_A − I + t}` for every `t ≤ I`.
* **Kept order** (`kept_point`): for every intermediate pair `(x, y)` with `a' ≤ x ≤ a`,
  `b' ≤ y ≤ b`, `y ≤ x`, the projection of `(y, x)` has first witness
  `N − (b − y)/2^s`. The lag of y at a is s ("monotonicity keeps their lag at a constant";
  `rectLag`, `lag_window`), and `¬Larger` puts the new witness above a, so the witness at x
  is the one at a ("the final witness above a stays above a"). Hence its midpoint is
  `Y − (a−x)/2 − (b−y)/2^(s+1)` and is fusible (`S3Project.projection`).
* **Crossing** (`mid_sym`): both lags are zero, every pair is within one, and the midpoint is
  `(x+y+1)/2` in either order.
* **The rectangle** (`shape_of`, `shapes`): these points are the rectangle points
  `rect (Y − b_K) K j i = Y − b_{K+1−i} − b_{K+1−j}`. The path taken is the second run first,
  then the first ("in both orders"): then every pair is ordered (`y ≤ x`).

So `RectRemovalBA` (the rectangle, second run first) is proved, and with it `RunRemoval`
and `ThreeShifts` (`Leaf_rectlag.threeShifts`). Nothing is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rectremoval
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open ColumnWalkCore (State baseOf)
open Leaf_jointtrace (Kept Crossed Runs Setup Smaller Larger)
open Leaf_jointlanding (Lowered)
open Leaf_removalshape (rect RectShape)
open S3Project (Lag First Projection)
noncomputable section

/-! ## Bits and runs -/

theorem bit_div (e s : ℕ) : bit e / 2 ^ (s + 1) = bit (e + s + 1) := by
  show (1:ℚ) / 2 ^ e / 2 ^ (s + 1) = 1 / 2 ^ (e + s + 1)
  rw [div_div, ← pow_add, ← add_assoc]

/-- A run point in bits: `S^t x = x + b_{h(x)} − b_{h(x)+t}`. -/
theorem sj_bit (x : ℚ) (t : ℕ) : Splits.sj x t = x + bit (hmax x) - bit (hmax x + t) := by
  show _ = x + 1 / 2 ^ hmax x - 1 / 2 ^ (hmax x + t)
  rw [Splits.sj_eq, pow_add, div_div]

/-- **A lowered stage is a run whose points are bits below a.** If a lies on
grid `m−1` and `S^I a' = a − b_m`, then `I ≤ m` and `a − S^t a' = b_{m−I+t}` for `t ≤ I`
(for `I > 0` a grid count gives `h(a') + I = m`). -/
theorem run_gap {a a' : ℚ} {m I : ℕ} (fa' : IsFusible a') (ga : EnxLimit.Grid a (m - 1)) (m1 : 1 ≤ m)
    (e : Splits.sj a' I = a - bit m) :
    I ≤ m ∧ ∀ t ≤ I, a - Splits.sj a' t = bit (m - I + t) := by
  rw [sj_bit] at e
  have ga' : EnxLimit.Grid a' (hmax a') := Splits.gridF fa' le_rfl
  rcases Nat.eq_zero_or_pos I with h0 | hI
  · subst h0
    refine ⟨Nat.zero_le _, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    rw [sj_bit]
    simp only [Nat.add_zero, Nat.sub_zero] at e ⊢
    linarith
  · have hm : hmax a' + I = m := by
      rcases lt_trichotomy (hmax a' + I) m with lt | eq | gt
      · exfalso
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        have g : EnxLimit.Grid (bit (n + 1)) n := by
          have h' : bit (n + 1) = a - a' - bit (hmax a') + bit (hmax a' + I) := by linarith
          rw [h']
          exact gAdd (gSub (gSub (gUp ga (by omega)) (gUp ga' (by omega))) (gPow _ _ (by omega)))
            (gPow _ _ (by omega))
        exact Splits.not_grid_half n g
      · exact eq
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q, hmax a' + I = q + 1 := ⟨hmax a' + I - 1, by omega⟩
        have g : EnxLimit.Grid (bit (q + 1)) q := by
          have h' : bit (q + 1) = a' + bit (hmax a') - a + bit m := by rw [← hq]; linarith
          rw [h']
          exact gAdd (gSub (gAdd (gUp ga' (by omega)) (gPow _ _ (by omega))) (gUp ga (by omega)))
            (gPow _ _ (by omega))
        exact Splits.not_grid_half q g
    refine ⟨by omega, fun t ht => ?_⟩
    rw [sj_bit, show m - I + t = hmax a' + t by omega]
    rw [← hm] at e
    linarith

/-- **One arm of the rectangle.** An old limit core (`j = 0`) and its lowered core `c'`
(`Lowered`, stage `a − b_m`): `a − S^t a' = b_{m−j'+t}` for `t ≤ j'`, and `j' ≤ m`. -/
theorem arm_run {P v A A' : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (c' : S3Core.CeilingCore P v A' (k+1)) (hj : c.j = 0) (low : Lowered c c') :
    c'.j ≤ S3Core.clock k c.p c.i ∧ ∀ t ≤ c'.j,
      c.core - Splits.sj c'.core t = bit (S3Core.clock k c.p c.i - c'.j + t) := by
  obtain ⟨-, hs, -, -⟩ := low
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  have de := c.depth e le
  have ez := Leaf_jointtrace.stage_core c hj
  have ga : EnxLimit.Grid c.core (S3Core.clock k c.p c.i - 1) := by
    rw [← ez]; exact gUp le.1 (by omega)
  exact run_gap c'.limit.1 ga (by omega) (c'.run.trans (by rw [hs, ez]))

/-! ## The intermediate projections -/

/-- **Kept order ("the final witness above a stays above a for all intermediate
smaller stages, and monotonicity keeps their lag at a constant. Changing the larger argument
below that witness keeps the lag").** Let `(b, a)` have lag s and witness N ≤ P, let the new
witness `N0 = N(b0, a0)` lie above a, and let `b0` have lag s at a. Then for `a0 ≤ x ≤ a`,
`b0 ≤ y ≤ b`, `y ≤ x`, the projection of `(y, x)` has witness `N − (b − y)/2^s`, and its
midpoint is fusible. -/
theorem kept_point {P : ℚ} (ih : IH P) {b b0 : OmegaBase} {a N a0 N0 : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P)
    (first0 : First b0 a0 N0) (aN0 : a < N0) (lag0 : Lag b0 a s)
    {x : ℚ} (y : OmegaBase) (fx : IsFusible x) (a0x : a0 ≤ x) (xa : x ≤ a)
    (b0y : b0.val ≤ y.val) (yb : y.val ≤ b.val) (yx : y.val ≤ x) :
    IsFusible ((x + (N - (b.val - y.val) / 2 ^ s)) / 2) ∧
      ∀ s' N', Projection y x s' N' → N' = N - (b.val - y.val) / 2 ^ s := by
  obtain ⟨lag, first, -, -, hN, -⟩ := pr
  have lagy : Lag y a s :=
    ⟨by have := lag0.1; linarith, fun i hi => by have := lag.2 i hi; linarith⟩
  have wN : OrderedOmegaDerivative y N := OrderedOmegaDerivative.mono first.2.1 yb
  obtain ⟨s1, N1, pr1, N1N⟩ := S3Project.projection ih y fa (yx.trans xa) first.1 NP wN
  have s1e : s1 = s := S3Project.Lag.unique pr1.1 lagy
  have hN1 := pr1.2.2.2.2.1
  rw [s1e] at hN1
  have eN1 : N1 = N - (b.val - y.val) / 2 ^ s := by
    have h1 : N1 = a + (y.val + 1 - T^[s] a) / 2 ^ s := by linarith
    have h2 : N = a + (b.val + 1 - T^[s] a) / 2 ^ s := by linarith
    rw [h1, h2]; ring
  obtain ⟨s2, N2, pr2, N2N1⟩ := S3Project.projection ih y fx yx (xa.trans_lt pr1.2.1.1)
    (N1N.trans NP) pr1.2.1.2.1
  have N0N2 : N0 ≤ N2 :=
    first0.2.2 N2 (a0x.trans_lt pr2.2.1.1) (OrderedOmegaDerivative.mono pr2.2.1.2.1 b0y)
  have N1N2 : N1 ≤ N2 := pr1.2.1.2.2 N2 (aN0.trans_le N0N2) pr2.2.1.2.1
  have e2 : N2 = N1 := le_antisymm N2N1 N1N2
  refine ⟨?_, fun s' N' pr' => ?_⟩
  · have f := pr2.2.2.2.2.2.1
    rw [e2, eN1] at f
    exact f
  · rw [S3Project.First.unique pr'.2.1 pr2.2.1, e2, eN1]

/-- **Lag zero ("with both lags zero").** Below `y+1` the projection of `(y, x)`
has lag 0, witness `y+1` and fusible midpoint `(x+y+1)/2`. -/
theorem mid_zero {P : ℚ} (ih : IH P) {x : ℚ} (y : OmegaBase) (fx : IsFusible x)
    (yx : y.val ≤ x) (xy : x < y.val + 1) (yP : y.val + 1 ≤ P) :
    IsFusible ((x + y.val + 1) / 2) := by
  obtain ⟨s, N, pr, -⟩ := S3Project.projection ih y fx yx xy yP
    (orderedOmegaDerivative_translate y y.2.1 le_rfl)
  have s0 : s = 0 := (Leaf_rectlag.lag_zero_iff xy s).mp pr.1
  have h := pr.2.2.2.2.1
  rw [s0] at h
  simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at h
  have f := pr.2.2.2.2.2.1
  rw [show N = y.val + 1 by linarith, ← add_assoc] at f
  exact f

/-- **Across a crossing the rectangle is legal throughout.** Two fusible points
`≥ 1` within one of each other, both below `P − 1`: the midpoint `(x+y+1)/2` is fusible. -/
theorem mid_sym {P : ℚ} (ih : IH P) {x y : ℚ} (fx : IsFusible x) (fy : IsFusible y)
    (x1 : 1 ≤ x) (y1 : 1 ≤ y) (xy : x < y + 1) (yx : y < x + 1) (xP : x + 1 ≤ P)
    (yP : y + 1 ≤ P) : IsFusible ((x + y + 1) / 2) := by
  rcases le_total y x with h | h
  · exact mid_zero ih ⟨y, fy, y1⟩ fx h xy yP
  · have h2 : IsFusible ((y + x + 1) / 2) := mid_zero ih ⟨x, fx, x1⟩ fy h yx xP
    rwa [add_comm y x] at h2

/-! ## The rectangle points -/

/-- `rect (Y − b_K) K i j = Y − b_{K+1−i} − b_{K+1−j}`. -/
theorem rect_eq (Y : ℚ) (K i j : ℕ) :
    rect (Y - bit K) K i j = Y - bit (K + 1 - i) - bit (K + 1 - j) := by
  unfold Leaf_removalshape.rect
  have := Theorem6.bit_succ K
  linarith

/-- A point `Y − (a−x)/2 − (b−y)/2^(s+1)` with `a − x = b_{K−i}` and
`(b − y)/2^(s+1) = b_{K+1−j}` is the rectangle point `rect (Y − b_K) K j i`. -/
theorem point_rect {Y a b x y : ℚ} {s K i j e : ℕ} (hx : a - x = bit (K - i)) (iK : i ≤ K)
    (hy : b - y = bit e) (he : e + s + 1 = K + 1 - j) :
    Y - (a - x) / 2 - (b - y) / 2 ^ (s + 1) = rect (Y - bit K) K j i := by
  rw [rect_eq, hx, hy, bit_div, he, show K + 1 - i = K - i + 1 by omega, Theorem6.bit_succ]
  ring

/-- **The rectangle from its points.** Runs of lengths I, J below the old cores
(`a − S^t a' = b_{m_A−I+t}`, `b − S^t b' = b_{m_B−J+t}`), effective lengths `I0 ≤ I`,
`J0 ≤ J` with `m_A + I0 = K + I`, `s + m_B + J0 = K + J`, fusible intermediate points
`Y − (a−x)/2 − (b−y)/2^(s+1)` (for ordered pairs when `b' ≤ a'`), and the far corner `Y'`:
the rectangle `RectShape (Y − b_K) Y' K J0 I0` (second run first). -/
theorem shape_of {Y Y' a b a' b' : ℚ} {s K I J I0 J0 mA mB : ℕ}
    (ra : ∀ t ≤ I, a - Splits.sj a' t = bit (mA - I + t)) (Im : I ≤ mA)
    (rb : ∀ t ≤ J, b - Splits.sj b' t = bit (mB - J + t)) (Jm : J ≤ mB)
    (hA : mA + I0 = K + I) (hB : s + mB + J0 = K + J) (I0I : I0 ≤ I) (J0J : J0 ≤ J)
    (ba : b ≤ a)
    (fus : ∀ t ≤ I, ∀ u ≤ J, (b' ≤ a' → Splits.sj b' u ≤ Splits.sj a' t) →
      IsFusible (Y - (a - Splits.sj a' t) / 2 - (b - Splits.sj b' u) / 2 ^ (s + 1)))
    (disp : Y - (a - a') / 2 - (b - b') / 2 ^ (s + 1) = Y') :
    RectShape (Y - bit K) Y' K J0 I0 := by
  refine ⟨?_, by omega, by omega, ?_, ?_⟩
  · have hx : a - Splits.sj a' 0 = bit (K - I0) := by
      rw [ra 0 (Nat.zero_le _), show mA - I + 0 = K - I0 by omega]
    have p := point_rect (Y := Y) (s := s) (j := J0) hx (by omega) (rb 0 (Nat.zero_le _))
      (by omega)
    rw [RunWords.sj_zero, RunWords.sj_zero] at p
    rw [← p, disp]
  · intro i hi
    have hx : a - Splits.sj a' I0 = bit (K - 0) := by
      rw [ra I0 I0I, show mA - I + I0 = K - 0 by omega]
    have hy := rb (J0 - i) (by omega)
    rw [← point_rect (Y := Y) (s := s) (j := i) hx (Nat.zero_le K) hy (by omega)]
    refine fus I0 I0I (J0 - i) (by omega) (fun _ => ?_)
    have h1 := ra I0 I0I
    have h2 : bit K ≤ bit (mB - J + (J0 - i)) := bit_le (by omega)
    rw [show mA - I + I0 = K by omega] at h1
    linarith
  · intro j hj
    have hx : a - Splits.sj a' (I0 - j) = bit (K - j) := by
      rw [ra (I0 - j) (by omega), show mA - I + (I0 - j) = K - j by omega]
    rw [← point_rect (Y := Y) (s := s) (j := J0) hx (by omega) (rb 0 (Nat.zero_le _))
      (by omega)]
    refine fus (I0 - j) (by omega) 0 (Nat.zero_le _) (fun h => ?_)
    rw [RunWords.sj_zero]
    exact h.trans (S3Core.sj_ge a' _)

/-- **The three clock cases.** Double equality: lengths `(I, J)`.
A short (`m_A = K+1`, `I > 0`): `(I−1, J)`. B short (`s+m_B = K+1`, `J > 0`): `(I, J−1)`. -/
theorem shapes {Y Y' a b a' b' : ℚ} {s K I J mA mB : ℕ}
    (ra : ∀ t ≤ I, a - Splits.sj a' t = bit (mA - I + t)) (Im : I ≤ mA)
    (rb : ∀ t ≤ J, b - Splits.sj b' t = bit (mB - J + t)) (Jm : J ≤ mB)
    (ba : b ≤ a)
    (fus : ∀ t ≤ I, ∀ u ≤ J, (b' ≤ a' → Splits.sj b' u ≤ Splits.sj a' t) →
      IsFusible (Y - (a - Splits.sj a' t) / 2 - (b - Splits.sj b' u) / 2 ^ (s + 1)))
    (disp : Y - (a - a') / 2 - (b - b') / 2 ^ (s + 1) = Y')
    (cl : (mA = K ∧ s + mB = K) ∨ (mA = K + 1 ∧ s + mB = K ∧ 0 < I) ∨
      (mA = K ∧ s + mB = K + 1 ∧ 0 < J)) :
    (mA = K → s + mB = K → RectShape (Y - bit K) Y' K J I) ∧
    (mA = K + 1 → RectShape (Y - bit K) Y' K J (I - 1)) ∧
    (s + mB = K + 1 → RectShape (Y - bit K) Y' K (J - 1) I) := by
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · exact shape_of ra Im rb Jm (by omega) (by omega) le_rfl le_rfl ba fus disp
  · have : s + mB = K ∧ 0 < I := by rcases cl with c | c | c <;> omega
    exact shape_of (I0 := I - 1) (J0 := J) ra Im rb Jm (by omega) (by omega) (by omega) le_rfl
      ba fus disp
  · have : mA = K ∧ 0 < J := by rcases cl with c | c | c <;> omega
    exact shape_of (I0 := I) (J0 := J - 1) ra Im rb Jm (by omega) (by omega) le_rfl (by omega)
      ba fus disp

/-- `Y = (a+N)/2` moved by both arms. -/
theorem q_eq (a N x y b : ℚ) (s : ℕ) :
    (a + N) / 2 - (a - x) / 2 - (b - y) / 2 ^ (s + 1) = (x + (N - (b - y) / 2 ^ s)) / 2 := by
  have h := Leaf_jointthreeshifts.displaced a N (a - x) (b - y) s
  rw [sub_sub_cancel] at h
  exact h.symm

theorem quarter {z : ℚ} (h2 : 2 ≤ hmax z) : (1:ℚ) / 2 ^ hmax z ≤ 1 / 4 := by
  have : (4:ℚ) ≤ 2 ^ hmax z := by
    calc (4:ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ hmax z := pow_le_pow_right₀ (by norm_num) h2
  exact one_div_le_one_div_of_le (by norm_num) this

/-! ## The rectangle in case 3 -/

/-- **Named statement `RectRemovalBA`.** As
`Leaf_removalshape.RectRemoval`, with the rectangle walked second run first
(`RectShape … K J I`, `K J (I−1)`, `K (J−1) I`): the same rectangle and far corner, the other
monotone path ("Removing both runs in both orders"). -/
def RectRemovalBA : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ I J : ℕ, Runs st fr I J ∧
      (st.mA = st.K → st.s + st.mB = st.K → RectShape (Y - bit st.K) fr.Y st.K J I) ∧
      (st.mA = st.K + 1 → RectShape (Y - bit st.K) fr.Y st.K J (I - 1)) ∧
      (st.s + st.mB = st.K + 1 → RectShape (Y - bit st.K) fr.Y st.K (J - 1) I)

/-- **`RectRemovalBA`, PROVED.** -/
theorem rectRemovalBA : RectRemovalBA := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  have ih := data.ih
  have ea := Leaf_jointtrace.stage_core st.cA S.ja
  have eb := Leaf_jointtrace.stage_core st.cB S.jb
  have hY : (st.cA.core + st.N) / 2 = Y := S.hY
  have hYe : ∀ A B : ℚ, Y - A - B = (st.cA.core + st.N) / 2 - A - B := fun A B => by rw [hY]
  have NP := Leaf_jointthreeshifts.N_le data st
  have ba : st.cB.core ≤ st.cA.core := by
    have := st.order; rw [ea, eb] at this; exact this
  have av : st.cA.core ≤ v := by rw [← ea]; exact st.cA.stage_le
  have cut := data.cut
  have cl0 := Leaf_jointmove.joint_clocks st S.lv S.ja S.jb S.a0 S.b0
  rcases S.low with ⟨LA, LB⟩ | ⟨LA, LB⟩
  · -- the order is kept: arm A is fr.cA, arm B is fr.cB
    have kp : Kept st fr := ⟨LA, LB⟩
    obtain ⟨Im, ra⟩ := arm_run st.cA fr.cA S.ja LA
    obtain ⟨Jm, rb⟩ := arm_run st.cB fr.cB S.jb LB
    have Im' : fr.cA.j ≤ st.mA := Im
    have Jm' : fr.cB.j ≤ st.mB := Jm
    have ra' : ∀ t ≤ fr.cA.j, st.cA.core - Splits.sj fr.cA.core t =
        bit (st.mA - fr.cA.j + t) := ra
    have rb' : ∀ t ≤ fr.cB.j, st.cB.core - Splits.sj fr.cB.core t =
        bit (st.mB - fr.cB.j + t) := rb
    have cl : (st.mA = st.K ∧ st.s + st.mB = st.K) ∨
        (st.mA = st.K + 1 ∧ st.s + st.mB = st.K ∧ 0 < fr.cA.j) ∨
        (st.mA = st.K ∧ st.s + st.mB = st.K + 1 ∧ 0 < fr.cB.j) := by
      rcases cl0 with c | ⟨c1, c2, el⟩ | ⟨c1, c2, el⟩
      · exact Or.inl c
      · exact Or.inr (Or.inl ⟨c1, c2, Leaf_jointsmall.shortRun st.cA fr.cA S.ja el LA⟩)
      · exact Or.inr (Or.inr ⟨c1, c2, Leaf_jointsmall.shortRun st.cB fr.cB S.jb el LB⟩)
    have aN : st.cA.core < fr.N := by
      by_contra h
      push_neg at h
      exact n2 ⟨kp, h⟩
    have a'a : fr.cA.core ≤ st.cA.core := by
      have h := ra' 0 (Nat.zero_le _)
      rw [RunWords.sj_zero] at h
      linarith [bit_pos (st.mA - fr.cA.j + 0)]
    have b'b : fr.cB.core ≤ st.cB.core := by
      have h := rb' 0 (Nat.zero_le _)
      rw [RunWords.sj_zero] at h
      linarith [bit_pos (st.mB - fr.cB.j + 0)]
    have lagA : Lag (baseOf fr.cB) st.cA.core st.s := by
      have w := Leaf_rectlag.lag_window ih (baseOf fr.cB) ⟨fr.cA.core, fr.cA.limit.1⟩ a'a
        fr.proj.2.1 aN (Leaf_rectlag.frame_N_le data fr)
      rw [← Leaf_rectlag.rectLag data st fr S n1 n2 kp]
      exact (w fr.s).mp fr.proj.1
    have b'a' : fr.cB.core ≤ fr.cA.core :=
      S3Core.core_le fr.cA.limit fr.cB.limit (by rw [fr.cA.run, fr.cB.run]; exact fr.order)
    have fus : ∀ t ≤ fr.cA.j, ∀ u ≤ fr.cB.j,
        (fr.cB.core ≤ fr.cA.core → Splits.sj fr.cB.core u ≤ Splits.sj fr.cA.core t) →
        IsFusible (Y - (st.cA.core - Splits.sj fr.cA.core t) / 2 -
          (st.cB.core - Splits.sj fr.cB.core u) / 2 ^ (st.s + 1)) := by
      intro t ht u hu ord
      have hx := ra' t ht
      have hy := rb' u hu
      have px := bit_pos (st.mA - fr.cA.j + t)
      have py := bit_pos (st.mB - fr.cB.j + u)
      have y1 : 1 ≤ Splits.sj fr.cB.core u :=
        (WalkAdapter.core_one fr.cB).trans (S3Core.sj_ge _ _)
      have kpt := kept_point ih st.cA.limit.1 st.proj NP fr.proj.2.1 aN lagA
        ⟨Splits.sj fr.cB.core u, (Splits.sj_fus fr.cB.limit.1 u).1, y1⟩
        (Splits.sj_fus fr.cA.limit.1 t).1 (S3Core.sj_ge _ _) (by linarith) (S3Core.sj_ge _ _)
        (by show Splits.sj fr.cB.core u ≤ st.cB.core; linarith) (ord b'a')
      rw [hYe, q_eq]
      exact kpt.1
    have disp : Y - (st.cA.core - fr.cA.core) / 2 - (st.cB.core - fr.cB.core) / 2 ^ (st.s + 1) =
        fr.Y := by
      have kpt := kept_point ih st.cA.limit.1 st.proj NP fr.proj.2.1 aN lagA (baseOf fr.cB)
        fr.cA.limit.1 le_rfl a'a le_rfl b'b b'a'
      have e : fr.N = st.N - (st.cB.core - fr.cB.core) / 2 ^ st.s := kpt.2 fr.s fr.N fr.proj
      show _ = (fr.cA.core + fr.N) / 2
      rw [hYe, q_eq, e]
    exact ⟨fr.cA.j, fr.cB.j, Or.inl ⟨kp, rfl, rfl⟩, shapes ra' Im' rb' Jm' ba fus disp cl⟩
  · -- a crossing: arm A is fr.cB, arm B is fr.cA, both lags zero
    have cr : Crossed st fr := ⟨LA, LB⟩
    have s0 := Leaf_jointtrace.crossed_lag st fr S.ja S.jb cr
    have s0' := Leaf_jointthreeshifts.crossed_new_lag st fr cr
    obtain ⟨Im, ra⟩ := arm_run st.cA fr.cB S.ja LA
    obtain ⟨Jm, rb⟩ := arm_run st.cB fr.cA S.jb LB
    have Im' : fr.cB.j ≤ st.mA := Im
    have Jm' : fr.cA.j ≤ st.mB := Jm
    have ra' : ∀ t ≤ fr.cB.j, st.cA.core - Splits.sj fr.cB.core t =
        bit (st.mA - fr.cB.j + t) := ra
    have rb' : ∀ t ≤ fr.cA.j, st.cB.core - Splits.sj fr.cA.core t =
        bit (st.mB - fr.cA.j + t) := rb
    have cl : (st.mA = st.K ∧ st.s + st.mB = st.K) ∨
        (st.mA = st.K + 1 ∧ st.s + st.mB = st.K ∧ 0 < fr.cB.j) ∨
        (st.mA = st.K ∧ st.s + st.mB = st.K + 1 ∧ 0 < fr.cA.j) := by
      rcases cl0 with c | ⟨c1, c2, el⟩ | ⟨c1, c2, el⟩
      · exact Or.inl c
      · exact Or.inr (Or.inl ⟨c1, c2, Leaf_jointsmall.shortRun st.cA fr.cB S.ja el LA⟩)
      · exact Or.inr (Or.inr ⟨c1, c2, Leaf_jointsmall.shortRun st.cB fr.cA S.jb el LB⟩)
    -- the witnesses at lag zero
    have hN : st.N = st.cB.core + 1 := by
      have h := st.proj.2.2.2.2.1
      rw [s0] at h
      simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at h
      have h' : st.N - st.cA.core = st.cB.core + 1 - st.cA.core := h
      linarith
    have hN' : fr.N = fr.cB.core + 1 := by
      have h := fr.proj.2.2.2.2.1
      rw [s0'] at h
      simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at h
      have h' : fr.N - fr.cA.core = fr.cB.core + 1 - fr.cA.core := h
      linarith
    -- all cores within 3/4 ("a core moves at most 1/4")
    obtain ⟨-, sA, -, -⟩ := LA
    have mAle := Leaf_jointthreeshifts.bit_clock_le st.cA
    have o := fr.order
    have qa := Leaf_jointthreeshifts.stage_le_core fr.cB
    have qb := Leaf_jointthreeshifts.stage_le_core fr.cA
    have q4a := quarter (Leaf_jointthreeshifts.two_le_h fr.cB.limit)
    have q4b := quarter (Leaf_jointthreeshifts.two_le_h fr.cA.limit)
    have a1 := WalkAdapter.core_one fr.cB
    have b1 := WalkAdapter.core_one fr.cA
    have fus : ∀ t ≤ fr.cB.j, ∀ u ≤ fr.cA.j,
        (fr.cA.core ≤ fr.cB.core → Splits.sj fr.cA.core u ≤ Splits.sj fr.cB.core t) →
        IsFusible (Y - (st.cA.core - Splits.sj fr.cB.core t) / 2 -
          (st.cB.core - Splits.sj fr.cA.core u) / 2 ^ (st.s + 1)) := by
      intro t ht u hu _
      have hx := ra' t ht
      have hy := rb' u hu
      have px := bit_pos (st.mA - fr.cB.j + t)
      have py := bit_pos (st.mB - fr.cA.j + u)
      have x0 := S3Core.sj_ge fr.cB.core t
      have y0 := S3Core.sj_ge fr.cA.core u
      have e : Y - (st.cA.core - Splits.sj fr.cB.core t) / 2 -
          (st.cB.core - Splits.sj fr.cA.core u) / 2 ^ (st.s + 1) =
          (Splits.sj fr.cB.core t + Splits.sj fr.cA.core u + 1) / 2 := by
        rw [hYe, hN, s0]; ring
      rw [e]
      exact mid_sym ih (Splits.sj_fus fr.cB.limit.1 t).1 (Splits.sj_fus fr.cA.limit.1 u).1
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have disp : Y - (st.cA.core - fr.cB.core) / 2 - (st.cB.core - fr.cA.core) / 2 ^ (st.s + 1) =
        fr.Y := by
      show _ = (fr.cA.core + fr.N) / 2
      rw [hYe, hN, hN', s0]; ring
    exact ⟨fr.cB.j, fr.cA.j, Or.inr ⟨cr, rfl, rfl⟩, shapes ra' Im' rb' Jm' ba fus disp cl⟩

/-! ## RunRemoval and ThreeShifts, with no named input -/

/-- **`Leaf_jointthreeshifts.RunRemoval`, PROVED.** As
`Leaf_removalshape.runRemoval`, from `rectRemovalBA` (the rectangle is symmetric in its two
runs, so `rect_count` gives the same counts). -/
theorem runRemoval : Leaf_jointthreeshifts.RunRemoval := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, runs, w₁, w₂, w₃⟩ := rectRemovalBA data st fr S n1 n2
  obtain ⟨fL, nL, gL, hL⟩ := Leaf_removalcount.landing_facts data st S.hY S.hK
  obtain ⟨fY', nY', Y'1⟩ := Leaf_removalcount.frame_limit data fr
  rcases Leaf_removalcount.cases3 S with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := Leaf_removalshape.rect_count fL nL gL hL fY' nY' Y'1 (w₁ h1 h2)
    rw [max_comm] at hp
    exact ⟨I, J, d, kk', runs, t, fun _ _ => ⟨hp, by omega⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := Leaf_removalshape.rect_count fL nL gL hL fY' nY' Y'1 (w₂ h1)
    rw [max_comm] at hp
    exact ⟨I, J, d, kk', runs, t, fun h => absurd h (by omega), fun _ => ⟨hp, by omega⟩,
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := Leaf_removalshape.rect_count fL nL gL hL fY' nY' Y'1 (w₃ h2)
    exact ⟨I, J, d, kk', runs, t, fun _ h => absurd h (by omega), fun h => absurd h (by omega),
      fun _ => ⟨hp, by omega⟩⟩

/-- **`Leaf_jointtrace.ThreeShifts`, PROVED.** `RectLag` is
`Leaf_rectlag.rectLag`, `RunRemoval` is `runRemoval`. -/
theorem threeShifts : Leaf_jointtrace.ThreeShifts := Leaf_rectlag.threeShifts runRemoval

#print axioms bit_div
#print axioms sj_bit
#print axioms run_gap
#print axioms arm_run
#print axioms kept_point
#print axioms mid_zero
#print axioms mid_sym
#print axioms rect_eq
#print axioms point_rect
#print axioms shape_of
#print axioms shapes
#print axioms q_eq
#print axioms quarter
#print axioms rectRemovalBA
#print axioms runRemoval
#print axioms threeShifts

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rectremoval
