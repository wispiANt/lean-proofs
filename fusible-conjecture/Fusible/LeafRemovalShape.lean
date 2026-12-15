-- `LeafRemovalShape`: the run removal of case 3 of the joint trace, from the rectangle
module

public import Fusible.LeafRemovalCount
public import Fusible.LeafRectLag
public import Fusible.WalkApi

@[expose] public section

/-! **Removing both runs through the rectangle.**

`Leaf_removalcount.RemovalShape` asks, per case, for `Window ∨ Parent`: height facts about the new
projection Y' (an upper height window, or a coarser parent limit) that the argument never states.
The window's upper end is false for deep Y' (a' = 25/16, b' = 11/8, K = 11), and `Parent` is a bare
existence claim. This module proves the run removal from what the argument does state: the two
displacement formulas hold throughout the rectangle, so the rectangle points are the
projections the walk passes (`RectShape`). No height of Y' is used.

* Steps (`visit_chain`, `rect_steps`): the canonical walk visits every fusible point on a grid no
  finer than its precision, below its start (`grid_visit_trace`), without losing precision. The
  rectangle path from L down to Y' has a+b strictly decreasing fusible points on grid K+1, so the
  walk takes at least a+b steps.
* Precision (`prec_far`, `prec_one`): one `to_limit` from L to Y'. With both runs nonempty,
  `L − Y' ≥ b_{K+1−max}`; with one run, the sharpened `to_limit_sharp` (the run-down branch that ends
  at Y' itself pins Y' to the ladder of L, `L − Y' = 2b_{h(Y')} − 2b_{h(L)}`).
* The two traces end over the same base, so they are one trace (`Leaf_walkapi.visit_unique`).
-/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_removalshape
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open ColumnWalkCore (State)
open Leaf_twoarmwalk (Chain chain_walk)
open Leaf_chains (chain_trans)
open Leaf_descent (two_bit_succ)
open Leaf_rungheight (NonRun RunDownAt DescentAt)
open Leaf_jointtrace (Runs Setup Smaller Larger)
noncomputable section

/-! ## The rectangle -/

/-- The rectangle point after `i` removals on the first run and `j` on the second, measured from
the landing L at precision K: `L − (b_{K+1−i} − b_{K+1}) − (b_{K+1−j} − b_{K+1})`. -/
def rect (L : ℚ) (K i j : ℕ) : ℚ := L - (bit (K + 1 - i) - bit (K + 1)) - (bit (K + 1 - j) - bit (K + 1))

/-- **The rectangle.** The new projection is the far corner of
the rectangle (`disp`, the two displacement formulas), the run lengths are at most K, and the
points along one monotone path through the rectangle (first run, then second) are fusible: they
are the projections of the intermediate core pairs, at the lag kept on the rectangle. -/
structure RectShape (L Y : ℚ) (K a b : ℕ) : Prop where
  disp : rect L K a b = Y
  aK : a ≤ K
  bK : b ≤ K
  fusA : ∀ i ≤ a, IsFusible (rect L K i 0)
  fusB : ∀ j ≤ b, IsFusible (rect L K a j)

theorem rect_zero (L : ℚ) (K : ℕ) : rect L K 0 0 = L := by
  unfold rect; simp

theorem rect_grid (L : ℚ) {K : ℕ} (gL : EnxLimit.Grid L K) (i j : ℕ) :
    EnxLimit.Grid (rect L K i j) (K + 1) := by
  unfold rect
  have g1 : EnxLimit.Grid (bit (K + 1 - i)) (K + 1) := gPow _ _ (by omega)
  have g2 : EnxLimit.Grid (bit (K + 1 - j)) (K + 1) := gPow _ _ (by omega)
  have g3 : EnxLimit.Grid (bit (K + 1)) (K + 1) := gPow _ _ le_rfl
  exact gSub (gSub (gUp gL (by omega)) (gSub g1 g3)) (gSub g2 g3)

/-- One more removal on a run of length at most K lowers the point. -/
theorem bit_step {K i : ℕ} (h : i + 1 ≤ K + 1) : bit (K + 1 - i) < bit (K + 1 - (i + 1)) :=
  bit_lt (by omega)

/-! ## Steps: visiting a decreasing chain of fusible points -/

/-- The successor of x is at most any larger fusible z (a copy of WalkApi's private lemma). -/
theorem succ_le_of_lt {x z : ℚ} (fx : IsFusible x) (fz : IsFusible z) (lt : x < z) :
    S x ≤ z := by
  by_contra! h
  exact (succ_eq fx).2 _ fz ⟨lt, h⟩

/-- **Visits ("this resolves all remaining steps").** From the cell over `p 0` at
precision at least G, the walk visits every point of a strictly decreasing chain of fusible points
on grid G, one step at least per point, without losing precision (`grid_visit_trace`). -/
theorem visit_chain (p : ℕ → ℚ) (G : ℕ) :
    ∀ N : ℕ, (∀ i ≤ N, IsFusible (p i)) → (∀ i ≤ N, EnxLimit.Grid (p i) G) →
      (∀ i < N, p (i + 1) < p i) → ∀ n : ℕ, G ≤ hmax (p 0) + 1 + n →
      ∃ d m, CellTrace 1 (cellR (p 0) n) d (cellR (p N) m) ∧ N ≤ d ∧
        hmax (p 0) + 1 + n ≤ hmax (p N) + 1 + m := by
  intro N
  induction N with
  | zero => intro _ _ _ n _; exact ⟨0, n, .nil _, le_rfl, le_rfl⟩
  | succ N ih =>
    intro fp gp dec n cap
    obtain ⟨d, m, w, hN, hp⟩ := ih (fun i hi => fp i (by omega)) (fun i hi => gp i (by omega))
      (fun i hi => dec i (by omega)) n cap
    have fa := fp (N + 1) le_rfl
    have fy := fp N (by omega)
    have lt := dec N (by omega)
    obtain ⟨d', m', w', pr, -⟩ := grid_visit_trace fa fy (nonneg fa) lt.le m G (gp (N + 1) le_rfl)
      (by omega)
    have w₁ : CellTrace 1 (cellR (p N) m) d' (cellR (p (N + 1)) m') :=
      w'.lower (by linarith [nonneg fa])
    have d1 : 1 ≤ d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | h0
      · subst h0
        have e := w₁.at_end
        simp only [Function.iterate_zero, id_eq] at e
        have sl := succ_le_of_lt fa fy lt
        have b1 := (ReferenceBit.cell_bounds (p N) m).1
        have b2 := (ReferenceBit.cell_bounds (p (N + 1)) m').2
        rw [e] at b1
        linarith
      · exact h0
    exact ⟨d + d', m', w.append w₁, by omega, by omega⟩

/-- **Steps through the rectangle.** From the landing cell, the walk reaches the cell over the far
corner `rect L K a b` in at least `a + b` steps, keeping precision at least `h(L)+1`. -/
theorem rect_steps {L : ℚ} {K a b : ℕ} (gL : EnxLimit.Grid L K) (hL : K + 1 ≤ hmax L + 1)
    (aK : a ≤ K) (bK : b ≤ K) (fusA : ∀ i ≤ a, IsFusible (rect L K i 0))
    (fusB : ∀ j ≤ b, IsFusible (rect L K a j)) :
    ∃ d m, CellTrace 1 (cellR L 0) d (cellR (rect L K a b) m) ∧ a + b ≤ d := by
  obtain ⟨d1, m1, w₁, s1, p1⟩ := visit_chain (fun i => rect L K i 0) (K + 1) a fusA
    (fun i _ => rect_grid L gL i 0)
    (fun i hi => by
      show rect L K (i + 1) 0 < rect L K i 0
      unfold rect; linarith [bit_step (K := K) (i := i) (by omega)])
    0 (by show K + 1 ≤ hmax (rect L K 0 0) + 1 + 0; rw [rect_zero]; omega)
  have p1' : hmax (rect L K 0 0) + 1 + 0 ≤ hmax (rect L K a 0) + 1 + m1 := p1
  rw [rect_zero] at p1'
  obtain ⟨d2, m2, w₂, s2, -⟩ := visit_chain (fun j => rect L K a j) (K + 1) b fusB
    (fun j _ => rect_grid L gL a j)
    (fun j hj => by
      show rect L K a (j + 1) < rect L K a j
      unfold rect; linarith [bit_step (K := K) (i := j) (by omega)])
    m1 (by show K + 1 ≤ hmax (rect L K a 0) + 1 + m1; omega)
  have w₁' : CellTrace 1 (cellR (rect L K 0 0) 0) d1 (cellR (rect L K a 0) m1) := w₁
  have w₂' : CellTrace 1 (cellR (rect L K a 0) m1) d2 (cellR (rect L K a b) m2) := w₂
  rw [rect_zero] at w₁'
  exact ⟨d1 + d2, m2, w₁'.append w₂', by omega⟩

/-! ## Precision: one walk from L to Y' -/

/-- **`to_limit`, sharpened.** As `Leaf_removalcount.to_limit`, but the loss of one place occurs
only when the run-down of L ends at y itself; then y lies on the ladder of z:
`z − y + 2 b_{h(z)} = 2 b_{h(y)}` and the precision is `h(z) + 1 + (h(z) − h(y))`. -/
theorem to_limit_sharp {z y : ℚ} {c : ℕ} (fz : IsFusible z) (z1 : 1 < z) (ns : ¬ IsSucc z)
    (fy : IsFusible y) (ny : ¬ IsSucc y) (y1 : 1 ≤ y) (yz : y < z)
    (gy : EnxLimit.Grid y (hmax z + 1)) (hc : bit c ≤ z - y) :
    ∃ q d : ℕ, Chain z (hmax z + 1) y q d ∧
      (2 * (hmax z + 1) ≤ q + c ∨
        (∃ t : ℕ, q = hmax z + 1 + t ∧ hmax z = hmax y + t ∧
          z - y + 2 * bit (hmax z) = 2 * bit (hmax y))) := by
  obtain ⟨u, t, d1, ch1, fu, nu, yu, uz, alt, hzu, e⟩ :=
    (Leaf_rungheight.run_down fz : RunDownAt z) z1 ns (hmax z + 1) le_rfl y fy ny y1 yz gy
  have bz := bit_pos (hmax z)
  rcases yu.lt_or_eq with yu' | uy
  · have nru : NonRun u := by
      rcases alt with h | h
      · exact absurd h (ne_of_gt yu')
      · exact h
    have u1 : 1 < u := by linarith
    have gyu : EnxLimit.Grid y (hmax z + 1 + t) := gUp gy (by omega)
    by_cases h3 : c + 2 ≤ hmax u
    · have b1 : bit (hmax u) ≤ bit (c + 2) := bit_le h3
      have b2 : 2 * bit (c + 2) = bit (c + 1) := two_bit_succ (c + 1)
      have b3 : 2 * bit (c + 1) = bit c := two_bit_succ c
      have far : bit (c + 1) ≤ u - y := by linarith
      obtain ⟨q, d2, ch2, hq, -⟩ := (Leaf_rungheight.descent fu : DescentAt u) u1 nu nru
        (hmax z + 1 + t) (by omega) y fy ny y1 yu' gyu (c + 1) far
      exact ⟨q, d1 + d2, chain_trans ch1 ch2, Or.inl (by omega)⟩
    · have gu : EnxLimit.Grid u (hmax z + 1 + t) := Splits.gridF fu (by omega)
      have st : y + 1 / 2 ^ (hmax z + 1 + t) ≤ u := gStep gyu gu yu'
      change y + bit (hmax z + 1 + t) ≤ u at st
      obtain ⟨q, d2, ch2, hq, -⟩ := (Leaf_rungheight.descent fu : DescentAt u) u1 nu nru
        (hmax z + 1 + t) (by omega) y fy ny y1 yu' gyu (hmax z + 1 + t) (by linarith)
      exact ⟨q, d1 + d2, chain_trans ch1 ch2, Or.inl (by omega)⟩
  · rw [← uy] at ch1 e hzu
    exact ⟨hmax z + 1 + t, d1, ch1, Or.inr ⟨t, rfl, hzu, e⟩⟩

/-- **Both runs nonempty.** With `L − Y' ≥ b_{K+1−m}` (m = max(a,b), both runs ≥ 1), one walk
from L reaches Y' with precision at least `K+2+m`. -/
theorem prec_far {L Y : ℚ} {K m : ℕ} (fL : IsFusible L) (L1 : 1 < L) (nL : ¬ IsSucc L)
    (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y) (Y1 : 1 ≤ Y) (YL : Y < L)
    (gY : EnxLimit.Grid Y (K + 1)) (mK : m ≤ K) (far : bit (K + 1 - m) ≤ L - Y) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧ K + 2 + m ≤ hmax Y + 1 + n' := by
  obtain ⟨q, d, ch, hq⟩ := Leaf_removalcount.to_limit fL L1 nL fY nY Y1 YL (gUp gY (by omega)) far
  obtain ⟨d', n', t, -, qq⟩ := chain_walk ch 0 (by omega)
  exact ⟨d', n', t, by omega⟩

/-- **One run.** If `L − Y' = b_{K+1−m} − b_{K+1}` with `1 ≤ m ≤ K` (the other run is empty), one
walk from L reaches Y' with precision at least `K+2+m`. The ladder branch of `to_limit_sharp`
forces `h(L) ≥ K+2` and `h(Y') ≤ K+2−m`. -/
theorem prec_one {L Y : ℚ} {K m : ℕ} (fL : IsFusible L) (L1 : 1 < L) (nL : ¬ IsSucc L)
    (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y) (Y1 : 1 ≤ Y)
    (gY : EnxLimit.Grid Y (K + 1)) (m1 : 1 ≤ m) (mK : m ≤ K)
    (dY : L - Y = bit (K + 1 - m) - bit (K + 1)) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧ K + 2 + m ≤ hmax Y + 1 + n' := by
  have e1 : bit (K + 1 - m) = 2 * bit (K + 2 - m) := by
    rw [show K + 2 - m = (K + 1 - m) + 1 by omega, two_bit_succ]
  have e2 : bit (K + 2 - m) ≥ bit (K + 1) := bit_le (by omega)
  have far : bit (K + 2 - m) ≤ L - Y := by linarith
  have YL : Y < L := by linarith [bit_pos (K + 2 - m)]
  obtain ⟨q, d, ch, alt⟩ := to_limit_sharp fL L1 nL fY nY Y1 YL (gUp gY (by omega)) far
  obtain ⟨d', n', t, -, qq⟩ := chain_walk ch 0 (by omega)
  refine ⟨d', n', t, ?_⟩
  rcases alt with h | ⟨s, hq, hs, e⟩
  · omega
  · -- the ladder: 2 b_{h(Y)} = (b_{K+1−m} − b_{K+1}) + 2 b_{h(L)}
    have e3 : bit (K + 2 - m) = 2 * bit (K + 3 - m) := by
      rw [show K + 3 - m = (K + 2 - m) + 1 by omega, two_bit_succ]
    have big : bit (K + 3 - m) < bit (hmax Y) := by
      have := bit_pos (hmax L); linarith
    have hY : hmax Y ≤ K + 2 - m := by
      by_contra hc; push_neg at hc
      have := bit_le (show K + 3 - m ≤ hmax Y by omega); linarith
    have hL2 : K + 2 ≤ hmax L := by
      by_contra hc; push_neg at hc
      have hLe : hmax L = K + 1 := by omega
      rw [hLe] at e
      have big2 : bit (K + 2 - m) < bit (hmax Y) := by
        have := bit_pos (K + 1); linarith
      have hY2 : hmax Y ≤ K + 1 - m := by
        by_contra hc2; push_neg at hc2
        have := bit_le (show K + 2 - m ≤ hmax Y by omega); linarith
      have b3 : bit (K + 1 - m) ≤ bit (hmax Y) := bit_le hY2
      have b4 : bit (K + 1) < bit (K + 1 - m) := bit_lt (by omega)
      linarith
    omega

/-- **The count from the rectangle.** From the landing cell over L
(a limit on grid K, `h(L)+1 ≥ K+2`) to the cell over Y' (a limit ≥ 1): precision at least
`K+2+max(a,b)` and at least `a+b` steps. -/
theorem rect_count {L Y : ℚ} {K a b : ℕ} (fL : IsFusible L) (nL : ¬ IsSucc L)
    (gL : EnxLimit.Grid L K) (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y)
    (Y1 : 1 ≤ Y) (r : RectShape L Y K a b) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      K + 2 + max a b ≤ hmax Y + 1 + n' ∧ a + b ≤ d := by
  obtain ⟨ds, ms, ws, hs⟩ := rect_steps gL (by omega) r.aK r.bK r.fusA r.fusB
  rw [r.disp] at ws
  have gY : EnxLimit.Grid Y (K + 1) := by rw [← r.disp]; exact rect_grid L gL a b
  have dY : L - Y = (bit (K + 1 - a) - bit (K + 1)) + (bit (K + 1 - b) - bit (K + 1)) := by
    rw [← r.disp]; unfold rect; ring
  have aK := r.aK
  have bK := r.bK
  -- one walk with the precision bound
  have prec : ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧ K + 2 + max a b ≤ hmax Y + 1 + n' := by
    rcases Nat.eq_zero_or_pos a with a0 | a0 <;> rcases Nat.eq_zero_or_pos b with b0 | b0
    · subst a0; subst b0
      have : Y = L := by rw [← r.disp, rect_zero]
      subst this
      exact ⟨0, 0, .nil _, by rw [max_self]; omega⟩
    · subst a0
      have dY' : L - Y = bit (K + 1 - b) - bit (K + 1) := by rw [dY, Nat.sub_zero]; ring
      have L1 : 1 < L := by
        have : bit (K + 1) < bit (K + 1 - b) := bit_lt (by omega)
        linarith
      obtain ⟨d, n', t, hp⟩ := prec_one fL L1 nL hL fY nY Y1 gY b0 bK dY'
      exact ⟨d, n', t, by rw [max_eq_right (Nat.zero_le b)]; exact hp⟩
    · subst b0
      have dY' : L - Y = bit (K + 1 - a) - bit (K + 1) := by rw [dY, Nat.sub_zero]; ring
      have L1 : 1 < L := by
        have : bit (K + 1) < bit (K + 1 - a) := bit_lt (by omega)
        linarith
      obtain ⟨d, n', t, hp⟩ := prec_one fL L1 nL hL fY nY Y1 gY a0 aK dY'
      exact ⟨d, n', t, by rw [max_eq_left (Nat.zero_le a)]; exact hp⟩
    · have ea : bit (K + 1) ≤ bit (K + 1 - a) - bit (K + 1) := by
        have := two_bit_succ K
        have : bit K ≤ bit (K + 1 - a) := bit_le (by omega)
        linarith
      have eb : bit (K + 1) ≤ bit (K + 1 - b) - bit (K + 1) := by
        have := two_bit_succ K
        have : bit K ≤ bit (K + 1 - b) := bit_le (by omega)
        linarith
      have far : bit (K + 1 - max a b) ≤ L - Y := by
        rcases le_total a b with ab | ab
        · rw [max_eq_right ab, dY]; linarith
        · rw [max_eq_left ab, dY]; linarith
      have YL : Y < L := by linarith [bit_pos (K + 1)]
      exact prec_far fL (by linarith) nL hL fY nY Y1 YL gY (max_le aK bK) far
  obtain ⟨dp, np, wp, hp⟩ := prec
  -- the two walks end over the same base: one walk
  obtain ⟨e1, e2⟩ := Leaf_walkapi.visit_unique fY (wp.lower (by norm_num)) ws
  subst e1; subst e2
  exact ⟨dp, np, wp, hp, hs⟩

/-! ## RunRemoval and ThreeShifts -/

/-- **Named input `RectRemoval`.** In case 3 of the joint
trace (binders of `Leaf_jointthreeshifts.RunRemoval`), with the new run lengths I, J read by arm
(`Runs`): the landing `L = Y − b_K` and the new projection `fr.Y` are the corners of the rectangle
(`RectShape`), with effective run lengths `(I, J)` in double equality, `(I−1, J)` if A is short,
`(I, J−1)` if B is short. This is the "the two displacement formulas hold throughout the
rectangle" with the rectangle points (the intermediate projections) fusible. It asks no height of
the new projection. -/
def RectRemoval : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ I J : ℕ, Runs st fr I J ∧
      (st.mA = st.K → st.s + st.mB = st.K → RectShape (Y - bit st.K) fr.Y st.K I J) ∧
      (st.mA = st.K + 1 → RectShape (Y - bit st.K) fr.Y st.K (I - 1) J) ∧
      (st.s + st.mB = st.K + 1 → RectShape (Y - bit st.K) fr.Y st.K I (J - 1))

/-- **`Leaf_jointthreeshifts.RunRemoval`, PROVED UNDER `RectRemoval`.** As `Leaf_removalcount.runRemoval`, with `rect_count` in place of `route_count`. -/
theorem runRemoval (rr : RectRemoval) : Leaf_jointthreeshifts.RunRemoval := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, runs, w₁, w₂, w₃⟩ := rr data st fr S n1 n2
  obtain ⟨fL, nL, gL, hL⟩ := Leaf_removalcount.landing_facts data st S.hY S.hK
  obtain ⟨fY', nY', Y'1⟩ := Leaf_removalcount.frame_limit data fr
  rcases Leaf_removalcount.cases3 S with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := rect_count fL nL gL hL fY' nY' Y'1 (w₁ h1 h2)
    exact ⟨I, J, d, kk', runs, t, fun _ _ => ⟨hp, hs⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := rect_count fL nL gL hL fY' nY' Y'1 (w₂ h1)
    exact ⟨I, J, d, kk', runs, t, fun h => absurd h (by omega), fun _ => ⟨hp, hs⟩,
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := rect_count fL nL gL hL fY' nY' Y'1 (w₃ h2)
    rw [max_comm] at hp
    exact ⟨I, J, d, kk', runs, t, fun _ h => absurd h (by omega), fun h => absurd h (by omega),
      fun _ => ⟨hp, hs⟩⟩

/-- `Leaf_jointtrace.ThreeShifts` under `RectRemoval` alone (`RectLag` is proved,
`Leaf_rectlag.rectLag`). -/
theorem threeShifts (rr : RectRemoval) : Leaf_jointtrace.ThreeShifts :=
  Leaf_jointthreeshifts.threeShifts Leaf_rectlag.rectLag (runRemoval rr)

#print axioms rect_grid
#print axioms succ_le_of_lt
#print axioms visit_chain
#print axioms rect_steps
#print axioms to_limit_sharp
#print axioms prec_far
#print axioms prec_one
#print axioms rect_count
#print axioms runRemoval
#print axioms threeShifts

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_removalshape
