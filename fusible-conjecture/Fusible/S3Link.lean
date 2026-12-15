module

public import Fusible.S3Core
public import Fusible.S3Project
public import Fusible.S3Amplify

@[expose] public section

/-! # Linking the three modules (`S3Core`, -project, -amplify)

`S3Project` proves (10): `projection` gives the least threshold lag s, the first
witness N, x = T^s a with b ≤ x < b+1, N − a = (b+1−x)/2^s and the occupied midpoint
Y = (a+N)/2. Its inductive step keeps Y strictly inside the chart window of a. Here that
step is read off as strict evidence: for every w in (x, Y'] with Y' = (x+b+1)/2, the
affine inverse `up Y Y' s w` (`S3Amplify`) reaches w by s interior steps
(`lift_window`). With w = Y' this is the lift `InteriorPrefix Y s Y'` that `S3Core`
takes as input (`strict_lift`), and with the `rank_iff` and `price` it gives the three
lifting fields of `S3Amplify`'s `MarkLift` (`markLift`).

Nothing from project, core, amplify or is restated: `Projection`, `projection`,
`first_low`, `Lag.unique` (project), `up`, `up_lt`, `up_le`, `MarkLift`,
`MarkLift.of_projection` (amplify), `limit_of_rank_one` and the midpoint theorems (core),
`half_open`, `affine`, `affine_top`, `window_labels`, `bottom_iff`, `closed_inverse`,
`rank_iff`, `price` are imported. Only IH P and N ≤ P are assumed.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.S3Link
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit Digits Ordered Point)
open S3Project (Projection Lag)
open S3Amplify (up)
noncomputable section

/-- A point strictly inside a chart window is not a bottom (as in `edge_interior`). -/
theorem window_not_bottom {v q : ℚ} {n : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n < q) (hi : q < Theorem6.edge v (n+1)) : ¬ Bottom q := by
  intro bot
  obtain ⟨v', n', fv', eq⟩ := StrictCharts.bottom_iff.mp bot
  have h := StrictCharts.window_labels fv lo.le hi
  have h' := StrictCharts.window_labels fv' eq.ge
    (eq.trans_lt (Theorem6.edge_strict v' (Nat.lt_succ_self n')))
  rw [← h'.1, ← h'.2, h.1, h.2] at eq
  exact lo.ne eq.symm

/-- One step of (10) at positive lag: a ≥ b+1 lies in the chart window of
v = base a, the midpoint stays strictly below the upper edge, T acts affinely there, and
the projection at T a with witness v+1 (project's `projection`) has lag s with
N − a = (N' − T a)/2. -/
theorem step_data {P : ℚ} (ih : IH P) (b : OmegaBase) {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a (s+1) N) (NP : N ≤ P) :
    ∃ v n N', IsFusible v ∧ b.val ≤ v ∧ Theorem6.edge v n ≤ a ∧ (a+N)/2 < Theorem6.edge v (n+1) ∧
      2 ≤ a ∧ IsFusible (T a) ∧ (∀ y, ref y v n = T a + 2*(y-a)) ∧
      Projection b (T a) s N' ∧ N' ≤ P ∧ N - a = (N' - T a)/2 := by
  have lag0 : b.val+1 ≤ a := pr.1.2 0 (by omega)
  have a1 : 1 ≤ a := by linarith [b.2.2]
  have aN : a < N := pr.2.1.1
  have iv := strip_spec a1
  set v := base a with hv
  set n := idx a with hn
  have fv : IsFusible v := iv.1
  have lo : Theorem6.edge v n ≤ a := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : a < Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  have bv : b.val ≤ v := (base_spec a1).2.2 _ b.2.1 (by linarith)
  have good := ih a fa (aN.trans_le NP) v _ n iv
  have fTa : IsFusible (T a) := good.1
  have Tdef : T a = ref a v n := StrictCharts.half_open fv lo hi
  have aff : ∀ y, ref y v n = T a + 2*(y-a) := fun y => by
    have h := StrictCharts.affine v a (y-a) n
    rw [show a + (y-a) = y by ring] at h
    rw [h, Tdef]
  have hE := aff (Theorem6.edge v (n+1))
  rw [StrictCharts.affine_top] at hE
  have Ta_lt : T a < v+1 := by linarith
  have v1a : v+1 ≤ a := by
    have := (Theorem6.edge_strict v).monotone (Nat.zero_le n)
    rw [Theorem6.edge_zero] at this
    linarith
  have bTa : b.val ≤ T a := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      exact pr.2.2.2.1
    · have h1 : b.val+1 ≤ T a := pr.1.2 1 (by omega)
      linarith
  have wv1 := orderedOmegaDerivative_translate b fv bv
  obtain ⟨s', N', pr', N'v⟩ :=
    S3Project.projection ih b fTa bTa Ta_lt (by linarith) wv1
  have lagT : Lag b (T a) s := ⟨pr.1.1, fun i hi => pr.1.2 (i+1) (by omega)⟩
  have ss : s' = s := S3Project.Lag.unique pr'.1 lagT
  rw [ss] at pr'
  have f1 : N - a = (b.val+1 - T^[s] (T a))/2^(s+1) := pr.2.2.2.2.1
  have f2 : N' - T a = (b.val+1 - T^[s] (T a))/2^s := pr'.2.2.2.2.1
  have NN : N - a = (N' - T a)/2 := by rw [f1, f2, pow_succ, div_div]
  refine ⟨v, n, N', fv, bv, lo, ?_, by linarith [b.2.2], fTa, aff, pr', by linarith, NN⟩
  linarith

/-- **The strict lift of the window.** Under IH P, with
`Projection b a s N` and N ≤ P, put x = T^s a, Y = (a+N)/2, Y' = (x+b+1)/2. Every w with
x < w ≤ Y' is reached from `up Y Y' s w = Y − (Y'−w)/2^s` by s interior chart steps
(each one strictly inside its window, never at a bottom), and the lifted point is
occupied when w is. -/
theorem lift_window {P : ℚ} (ih : IH P) (b : OmegaBase) :
    ∀ (s : ℕ) {a N : ℚ}, IsFusible a → Projection b a s N → N ≤ P →
    ∀ w, T^[s] a < w → w ≤ (T^[s] a + b.val + 1)/2 →
      InteriorPrefix (up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s w) s w ∧
      (IsFusible w → IsFusible (up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s w)) := by
  intro s
  induction s with
  | zero =>
    intro a N fa pr NP w _ _
    have Neq := S3Project.first_low ih pr.2.1 NP pr.1.1
    have e : up ((a+N)/2) ((T^[0] a + b.val + 1)/2) 0 w = w := by
      show (a+N)/2 - ((a + b.val + 1)/2 - w)/2^0 = w
      rw [Neq]
      ring
    rw [e]
    exact ⟨.nil w, id⟩
  | succ s ihs =>
    intro a N fa pr NP w xw wY
    obtain ⟨v, n, N', fv, -, lo, hiY, a2, fTa, aff, pr', N'P, NN⟩ := step_data ih b fa pr NP
    have hx : T^[s+1] a = T^[s] (T a) := rfl
    rw [hx] at xw wY ⊢
    obtain ⟨tail, ftail⟩ := ihs fTa pr' N'P w xw wY
    have f2 : N' - T a = (b.val+1 - T^[s] (T a))/2^s := pr'.2.2.2.2.1
    have baseT : up ((T a + N')/2) ((T^[s] (T a) + b.val + 1)/2) s (T^[s] (T a)) = T a := by
      have c : ((T^[s] (T a) + b.val + 1)/2 - T^[s] (T a))/2^s = (N' - T a)/2 := by
        rw [f2]; ring
      show (T a + N')/2 - ((T^[s] (T a) + b.val + 1)/2 - T^[s] (T a))/2^s = T a
      rw [c]; ring
    have w₁gt := S3Amplify.up_lt (Y := (T a + N')/2) (Y' := (T^[s] (T a) + b.val + 1)/2) (s := s) xw
    rw [baseT] at w₁gt
    have refq : ref (up ((a+N)/2) ((T^[s] (T a) + b.val + 1)/2) (s+1) w) v n =
        up ((T a + N')/2) ((T^[s] (T a) + b.val + 1)/2) s w := by
      rw [aff]
      show T a + 2*((a+N)/2 - ((T^[s] (T a) + b.val + 1)/2 - w)/2^(s+1) - a) =
        (T a + N')/2 - ((T^[s] (T a) + b.val + 1)/2 - w)/2^s
      linear_combination NN
    have hq := aff (up ((a+N)/2) ((T^[s] (T a) + b.val + 1)/2) (s+1) w)
    rw [refq] at hq
    have aq : a < up ((a+N)/2) ((T^[s] (T a) + b.val + 1)/2) (s+1) w := by linarith
    have qY := S3Amplify.up_le (Y := (a+N)/2) (s := s+1) wY
    have lo_q := lo.trans_lt aq
    have hi_q := qY.trans_lt hiY
    have Tq := (StrictCharts.half_open fv lo_q.le hi_q).trans refq
    exact ⟨.step (by linarith) (window_not_bottom fv lo_q hi_q) (by rw [Tq]; exact tail),
      fun fw => StrictCharts.closed_inverse fv lo_q.le hi_q.le (by rw [refq]; exact ftail fw)⟩

theorem up_top (Y Y' : ℚ) (s : ℕ) : up Y Y' s Y' = Y := by
  show Y - (Y' - Y')/2^s = Y
  simp

theorem leg {b : OmegaBase} {a N : ℚ} {s : ℕ} (pr : Projection b a s N) :
    |T^[s] a - b.val| < 1 :=
  abs_sub_lt_iff.mpr ⟨by linarith [pr.1.1], by linarith [pr.2.2.2.1, b.2.2]⟩

/-- **Item (1a): the lift input of `S3Core`.** Under IH P, the midpoint
Y = (a+N)/2 of (10) lifts strictly to the legal fusion (x+b+1)/2 of x = T^s a and b. -/
theorem strict_lift {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) :
    InteriorPrefix ((a+N)/2) s ((T^[s] a + b.val + 1)/2) := by
  have h := (lift_window ih b s fa pr NP ((T^[s] a + b.val + 1)/2)
    (by linarith [pr.1.1]) le_rfl).1
  rwa [up_top] at h

/-- **Item (1b): `S3Amplify`'s `MarkLift`, all fields.** Under IH P, the
projection data with N ≤ P give `MarkLift a x Y Y' s` with x = T^s a, Y = (a+N)/2,
Y' = (x+b+1)/2: the five projection fields through `MarkLift.of_projection`, and the
three lifting fields (limit, height, depart at q > h(x)) from `lift_window`, `rank_iff`
and `price`. -/
theorem markLift {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) :
    S3Amplify.MarkLift a (T^[s] a) ((a+N)/2) ((T^[s] a + b.val + 1)/2) s := by
  have W := lift_window ih b s fa pr NP
  have YP : (a+N)/2 < P := by linarith [pr.2.1.1]
  have fx : IsFusible (T^[s] a) := pr.2.2.1
  have hgt : ∀ w, T^[s] a < w → w ≤ (T^[s] a + b.val + 1)/2 → IsFusible w →
      hmax (up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s w) = hmax w + s := by
    intro w xw wY fw
    obtain ⟨pre, fus⟩ := W w xw wY
    have := (StrictCharts.price pre ih (fus fw) ((S3Amplify.up_le wY).trans_lt YP)).2.2
    omega
  refine S3Amplify.MarkLift.of_projection ih YP pr.2.2.2.2.2.1 rfl pr.2.2.2.2.1
    (strict_lift ih fa pr NP) rfl fx b.2.1 (leg pr) ?_ ?_ ?_
  · intro u xu uY lu
    obtain ⟨pre, _⟩ := W u xu uY
    exact S3Core.limit_of_rank_one
      ((StrictCharts.rank_iff pre ih ((S3Amplify.up_le uY).trans YP.le) 1).mpr
        (Limit.hasLeftRank lu))
  · intro u xu uY lu
    exact hgt u xu uY lu.1
  · intro u q xu uY lu hq hxq
    have gu : EnxLimit.Grid u (q-1) := Splits.gridF lu.1 (by omega)
    have gx : EnxLimit.Grid (T^[s] a) (q-1) := Splits.gridF fx (by omega)
    have st := gStep gx gu xu
    have bq : bit q < bit (q-1) := Theorem6.bit_lt (by omega)
    have bpos : 0 < bit q := Theorem6.bit_pos q
    have gq : EnxLimit.Grid u q := Splits.gridF lu.1 (by omega)
    have fu := limit_sub_grid lu.1 lu.2.1 lu.2.2 gq
    change IsFusible (u - bit q) at fu
    exact hgt (u - bit q) (by linarith) (by linarith) fu

/-! ## The core and amplify results with the lift discharged -/

/-- `S3Core` `midpoint_rank` with the lift and the leg from (10). -/
theorem midpoint_rank {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s m k : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P)
    (rx : HasLeftRank m (T^[s] a)) (rb : HasLeftRank k b.val) :
    HasLeftRank (m + k) ((a+N)/2) :=
  S3Core.midpoint_rank ih (by linarith [pr.2.1.1]) (strict_lift ih fa pr NP) (leg pr) rx rb

/-- `S3Core` `limit_midpoint`: a limit mate b gives a limit midpoint. -/
theorem limit_midpoint {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (lb : Limit b.val) :
    Limit ((a+N)/2) :=
  S3Core.limit_midpoint ih (by linarith [pr.2.1.1]) (strict_lift ih fa pr NP) (leg pr)
    pr.2.2.1 lb

/-- `S3Core` `two_limit_gain`: two limit mates give rank two and a
departure gain of at least two places. -/
theorem two_limit_gain {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s K : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P)
    (lx : Limit (T^[s] a)) (lb : Limit b.val) (gY : EnxLimit.Grid ((a+N)/2) K) :
    HasLeftRank 2 ((a+N)/2) ∧ IsFusible ((a+N)/2 - bit (K+1)) ∧
      K + 2 ≤ hmax ((a+N)/2 - bit (K+1)) :=
  S3Core.two_limit_gain ih (by linarith [pr.2.1.1]) (strict_lift ih fa pr NP) (leg pr) lx lb gY

/-- `S3Amplify` `amplify` with `MarkLift` discharged. -/
theorem amplify {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s n : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (la : Limit a)
    (lo : 15/8 ≤ T^[s] a) (core : b.val = 1 ∨ 5/4 ≤ b.val) (unit : b.val = 1 → T^[s] a < 2)
    (edge : 5/4 ≤ b.val → 2 ≤ T^[s] a → ∃ E, S3Amplify.BottomPrice E ∧ T^[s] a < E ∧
      E ≤ (T^[s] a + b.val + 1)/2 ∧
      EnxLimit.Grid E (hmax ((T^[s] a + b.val + 1)/2) + 1 + n))
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR ((a+N)/2) n) d (cellR (S^[j] a) m) ∧
      2*(hmax ((a+N)/2) + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s :=
  S3Amplify.amplify (markLift ih fa pr NP) la pr.2.2.1 lo core unit edge j grid

/-! ## Rank up to two survives the descent a ↦ x = T^s a

The threshold descent of (10) may pass a bottom, where the strict transfer does not
apply. At a bottom E = edge v n with v ≥ 1 the image is T E = v+1−b_{h(v)+1+n}
(`T_bottom`). It has rank at least two (`T_bottom_rank`): for a limit v it is a fusion of
v with v+1−b_{k−1} (a singleton deficit below 2 when v = 1), and for a successor v = S p it is
the positive edge E(p, n+1), which has every rank. Inside windows ranks transfer both ways.
-/

/-- The image of a bottom: T (edge v n) = v + 1 − b_{h(v)+1+n}. -/
theorem T_bottom {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    T (Theorem6.edge v n) = v + 1 - bit (hmax v + 1 + n) := by
  rw [(StrictCharts.lower_endpoint fv n).1]
  have r : ref (Theorem6.edge v n) v n =
      2 * Theorem6.edge v n - 1 - (Theorem6.Z v - bit (hmax v + 1 + n)) :=
    Theorem6.partner_eq v _ n
  have e : bit (hmax v + 1 + n) = gapOf v / 2^n := by
    show (1:ℚ) / 2^(hmax v + 1 + n) = 1 / 2^(hmax v + 1) / 2^n
    rw [pow_add, div_div]
  rw [r, e]
  show 2 * (v + gapOf v + 1 - gapOf v / 2^n) - 1 - (v + 2 * gapOf v - gapOf v / 2^n) =
    v + 1 - gapOf v / 2^n
  ring

/-- Repeated fusion with a point of rank one: v+1−b_k has rank two for k ≥ 1. -/
theorem rank_two_below_translate {v : ℚ} (rv : HasLeftRank 1 v) :
    ∀ k, 1 ≤ k → HasLeftRank 2 (v + 1 - bit k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h := HasLeftRank.fuse rv rv (by simp)
    have e : (v + v + 1)/2 = v + 1 - bit 1 := by
      show (v + v + 1)/2 = v + 1 - 1/2^1
      ring
    rw [e] at h
    exact h
  | succ k hk ihk =>
    have b1 : bit k ≤ 1 := by
      show (1:ℚ)/2^k ≤ 1
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have bp := Theorem6.bit_pos k
    have h := HasLeftRank.fuse rv ihk
      (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    have e : (v + (v + 1 - bit k) + 1)/2 = v + 1 - bit (k+1) := by
      rw [Theorem6.bit_succ]
      ring
    rw [e] at h
    exact rank_weaken (by omega) h

/-- **Descent from a bottom.** At a bottom edge v n over an occupied v ≥ 1
the image T has left rank at least two: a limit v gives the fusion chain above (for v = 1
the singleton deficit 2 − b_{n+2}), and a successor v = S p gives the positive edge
E(p, n+1), which has every rank. -/
theorem T_bottom_rank {v : ℚ} (fv : IsFusible v) (v1 : 1 ≤ v) (n : ℕ) :
    HasLeftRank 2 (T (Theorem6.edge v n)) := by
  rw [T_bottom fv n]
  by_cases sv : IsSucc v
  · obtain ⟨p, fp, hvd⟩ := sv
    have hv : hmax v = hmax p + 1 := by rw [hvd]; exact hmax_succ fp
    have p1 : 1 ≤ p := by
      by_contra! small
      rcases v1.lt_or_eq with lt | eq
      · exact (succ_eq fp).2 1 R2.one_fus ⟨small, by
          have : v = p + 1 / 2^(hmax p + 1) := hvd
          linarith⟩
      · exact S3Core.one_not_succ ⟨p, fp, by rw [eq]; exact hvd⟩
    have e : v + 1 - bit (hmax v + 1 + n) = Theorem6.edge p (n+1) := by
      rw [hv, hvd]
      show p + gapOf p + 1 - 1/2^(hmax p + 1 + 1 + n) =
        p + gapOf p + 1 - gapOf p / 2^(n+1)
      unfold gapOf
      ring
    rw [e]
    exact (orderedOmegaDerivative_bottom omegaBaseOne (n+1) fp p1).infinite 2
  · exact rank_two_below_translate (Limit.hasLeftRank ⟨fv, by linarith, sv⟩) _ (by omega)

/-- **Item (2): rank up to two is preserved by the descent of (10)**. Under IH
P with `Projection b a s N`, N ≤ P: if a has left rank k ≤ 2, so does x = T^s a. Interior
steps use the strict `rank_iff`; a bottom step uses `T_bottom_rank`. -/
theorem descent_rank {P : ℚ} (ih : IH P) (b : OmegaBase) :
    ∀ (s : ℕ) {a N : ℚ}, IsFusible a → Projection b a s N → N ≤ P →
    ∀ k, k ≤ 2 → HasLeftRank k a → HasLeftRank k (T^[s] a) := by
  intro s
  induction s with
  | zero => intro a N _ _ _ k _ r; exact r
  | succ s ihs =>
    intro a N fa pr NP k hk r
    obtain ⟨v, n, N', fv, bv, lo, hiY, a2, fTa, aff, pr', N'P, NN⟩ := step_data ih b fa pr NP
    have aP : a ≤ P := (pr.2.1.1.trans_le NP).le
    have aY : a < (a+N)/2 := by linarith [pr.2.1.1]
    have rT : HasLeftRank k (T a) := by
      rcases lo.lt_or_eq with lt | eq
      · have pre : InteriorPrefix a 1 (T a) :=
          .step a2 (window_not_bottom fv lt (aY.trans hiY)) (.nil _)
        exact (StrictCharts.rank_iff pre ih aP k).mp r
      · rw [← eq]
        exact rank_weaken hk (T_bottom_rank fv (by linarith [b.2.2]) n)
    exact ihs fTa pr' N'P k hk rT

/-- A limit core descends to a limit x = T^s a. -/
theorem limit_descent {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (la : Limit a) :
    Limit (T^[s] a) :=
  S3Core.limit_of_rank_one (descent_rank ih b s fa pr NP 1 (by omega) (Limit.hasLeftRank la))

/-- Two limit mates, or one mate of rank at least two, give the
midpoint Y = (a+N)/2 rank at least two (descent, strict lift, rank addition). -/
theorem midpoint_rank_two {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P)
    (mates : (Limit a ∧ Limit b.val) ∨ HasLeftRank 2 a ∨ HasLeftRank 2 b.val) :
    HasLeftRank 2 ((a+N)/2) := by
  rcases mates with ⟨la, lb⟩ | ra | rb
  · exact midpoint_rank ih fa pr NP (Limit.hasLeftRank (limit_descent ih fa pr NP la))
      (Limit.hasLeftRank lb)
  · exact midpoint_rank (k := 0) ih fa pr NP (descent_rank ih b s fa pr NP 2 le_rfl ra) b.2.1
  · have h := midpoint_rank (m := 0) ih fa pr NP pr.2.2.1 rb
    simpa using h

/-- Two limit mates gain at least two places at the midpoint. -/
theorem two_mates_gain {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s K : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P)
    (mates : (Limit a ∧ Limit b.val) ∨ HasLeftRank 2 a ∨ HasLeftRank 2 b.val)
    (gY : EnxLimit.Grid ((a+N)/2) K) :
    IsFusible ((a+N)/2 - bit (K+1)) ∧ K + 2 ≤ hmax ((a+N)/2 - bit (K+1)) :=
  S3Core.rank_two_gain (midpoint_rank_two ih fa pr NP mates) gY

/-! ## Bottom prices and the next edge

A positive edge E = edge z (m+1) over z ≥ 1 is one strict chart above the translate z+1:
E − b_q lies strictly inside window m, and T(E − b_q) = z + 1 − b_{q−1}. So its price
reduces to the translate price at precision q−1 (`positive_edge_price`), which must be
2(q−1)+2 for the edge to get 2q+1. At z = 1 this is h(2 − b_p) = 2p+2 (`translate_price_one`,
level-one heights). For z > 1 it is the named input `TranslatePrice z`.
-/

/-- **Named input ("the pure price at a translate").** At the translate z+1,
precision p > h(z+1) gives h(z+1−b_p) ≥ 2p+2. -/
structure TranslatePrice (z : ℚ) : Prop where
  price : ∀ p, hmax (z + 1) < p → 2*p + 2 ≤ hmax (z + 1 - bit p)

/-- The singleton price at 2 in the form the positive edges over 1 need. -/
theorem translate_price_one : TranslatePrice 1 := by
  refine ⟨fun q hq => ?_⟩
  have pos : 0 < q := by omega
  have w : Digits [q] := by simp [Digits, Ordered, pos]
  have law := Theorem6.level_one_height w
  have fp := law.1.mpr (by simp only [List.length_singleton]; omega)
  rw [show (1:ℚ) + 1 - bit q = Point 1 [q] by norm_num [Point], law.2.2 fp]
  show 2 * q + 2 ≤ 2 * q + 2
  omega

/-- A window bottom over an occupied z ≥ 1 is a limit (it has every rank). -/
theorem edge_limit {z : ℚ} (fz : IsFusible z) (z1 : 1 ≤ z) (j : ℕ) :
    Limit (Theorem6.edge z j) :=
  S3Core.limit_of_rank_one ((orderedOmegaDerivative_bottom omegaBaseOne j fz z1).infinite 1)

/-- A positive edge is the legal fusion of S^(m+1) z and the translate z+1, so it is
occupied with h(E) ≥ max(h(z)+m+1, h(z+1)) + 1. -/
theorem edge_fusion {z : ℚ} (fz : IsFusible z) (z1 : 1 ≤ z) (m : ℕ) :
    IsFusible (Theorem6.edge z (m+1)) ∧
      hmax z + (m+1) + 1 ≤ hmax (Theorem6.edge z (m+1)) ∧
      hmax (z + 1) + 1 ≤ hmax (Theorem6.edge z (m+1)) ∧
      EnxLimit.Grid (Theorem6.edge z (m+1)) (hmax z + (m+1) + 1) := by
  have lo := (Theorem6.edge_strict z).monotone (Nat.le_succ m)
  obtain ⟨leg, eq⟩ := StrictCharts.closed_fusion lo le_rfl
  rw [StrictCharts.affine_top] at leg eq
  have fsj := Splits.sj_fus fz (m+1)
  have f1 : IsFusible (z + 1) := by
    have := (orderedOmegaDerivative_bottom omegaBaseOne 0 fz z1).infinite 0
    rwa [Theorem6.edge_zero] at this
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fsj.1) (fusH_hmax f1) leg
  rw [eq] at tree
  have hh : max (hmax z + (m+1)) (hmax (z+1)) + 1 ≤ hmax (Theorem6.edge z (m+1)) := by
    have h0 := le_hmax tree
    rw [fsj.2] at h0
    exact h0
  have gs : EnxLimit.Grid (Splits.sj z (m+1)) (hmax z + (m+1)) :=
    Splits.gridF fsj.1 (by rw [fsj.2])
  have gz : EnxLimit.Grid z (hmax z + (m+1)) := Splits.gridF fz (by omega)
  have g1 : EnxLimit.Grid (z + 1) (hmax z + (m+1)) := gAdd gz (gOne _)
  have gE := gFuse gs g1
  rw [eq] at gE
  have m1 := le_max_left (hmax z + (m+1)) (hmax (z+1))
  have m2 := le_max_right (hmax z + (m+1)) (hmax (z+1))
  exact ⟨tree.isFusible, by omega, by omega, gE⟩

/-- **Bottom price at a positive edge (one preceding strict chart).** Under IH P
with the edge E = edge z (m+1) ≤ P over an occupied z ≥ 1, the translate price at z gives
h(E − b_q) ≥ 2q+1 for every q > h(E). -/
theorem positive_edge_price {P z : ℚ} (ih : IH P) (fz : IsFusible z) (z1 : 1 ≤ z) (m : ℕ)
    (EP : Theorem6.edge z (m+1) ≤ P) (tp : TranslatePrice z) :
    S3Amplify.BottomPrice (Theorem6.edge z (m+1)) := by
  obtain ⟨fE, hE1, hE2, _⟩ := edge_fusion fz z1 m
  have lE := edge_limit fz z1 (m+1)
  refine ⟨lE, fun q hq => ?_⟩
  have gE : EnxLimit.Grid (Theorem6.edge z (m+1)) q := Splits.gridF fE (by omega)
  have fw := limit_sub_grid lE.1 lE.2.1 lE.2.2 gE
  change IsFusible (Theorem6.edge z (m+1) - bit q) at fw
  have ed : Theorem6.edge z m = Theorem6.edge z (m+1) - bit (hmax z + 1 + (m+1)) := by
    show z + gapOf z + 1 - gapOf z / 2^m =
      (z + gapOf z + 1 - gapOf z / 2^(m+1)) - 1 / 2^(hmax z + 1 + (m+1))
    unfold gapOf
    ring
  have bq : bit q < bit (hmax z + 1 + (m+1)) := Theorem6.bit_lt (by omega)
  have bp := Theorem6.bit_pos q
  have lo : Theorem6.edge z m < Theorem6.edge z (m+1) - bit q := by rw [ed]; linarith
  have hi : Theorem6.edge z (m+1) - bit q < Theorem6.edge z (m+1) := by linarith
  have good := ih _ fw (by linarith) z _ m (Theorem6.iv_of_edges fz lo.le hi)
  have Tw := StrictCharts.half_open fz lo.le hi
  have aff := StrictCharts.affine z (Theorem6.edge z (m+1)) (-bit q) m
  rw [StrictCharts.affine_top, ← sub_eq_add_neg] at aff
  have two : 2 * bit q = bit (q-1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Theorem6.bit_succ]
    ring
  have img : T (Theorem6.edge z (m+1) - bit q) = z + 1 - bit (q-1) := by
    rw [Tw, aff, ← two]; ring
  have tpq := tp.price (q-1) (by omega)
  have hw : hmax (Theorem6.edge z (m+1) - bit q) = hmax (ref (Theorem6.edge z (m+1) - bit q) z m) + 1 :=
    good.2
  rw [← Tw, img] at hw
  omega

/-- A translate z+1 over z ≥ 1 with the translate price is a priced bottom. -/
theorem translate_bottom_price {z : ℚ} (fz : IsFusible z) (z1 : 1 ≤ z) (tp : TranslatePrice z) :
    S3Amplify.BottomPrice (z + 1) := by
  refine ⟨?_, fun q hq => by have := tp.price q hq; omega⟩
  have := edge_limit fz z1 0
  rwa [Theorem6.edge_zero] at this

/-- **The next-edge input of `amplify`.** Under IH P with `Projection b a s N`,
N ≤ P and x = T^s a ≥ 2, let z = base x and i = idx x. The next edge E = edge z (i+1)
satisfies x < E ≤ (x+b+1)/2 (because b ≥ S z), is aligned at h(Y')+1+n, and is a priced
bottom given the translate price at z. -/
theorem next_edge {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (x2 : 2 ≤ T^[s] a) (n : ℕ)
    (tp : TranslatePrice (base (T^[s] a))) :
    ∃ E, S3Amplify.BottomPrice E ∧ T^[s] a < E ∧ E ≤ (T^[s] a + b.val + 1)/2 ∧
      EnxLimit.Grid E (hmax ((T^[s] a + b.val + 1)/2) + 1 + n) := by
  set x := T^[s] a with hx
  have fx : IsFusible x := pr.2.2.1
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
  -- heights: h(Y') ≥ h(x)+1 and h(x) ≥ h(z)+i+2
  have lift := strict_lift ih fa pr NP
  obtain ⟨_, Y'P, _⟩ := StrictCharts.price lift ih pr.2.2.2.2.2.1 (by linarith [pr.2.1.1])
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax b.2.1) (leg pr)
  have hY' := le_hmax tree
  have xP : x < P := by linarith [pr.1.1]
  have good := ih x fx xP z _ i iv
  have Tx : T x = ref x z i := StrictCharts.half_open fz lo hi
  have Tlow : z + 1 - bit (hmax z + 1 + i) ≤ T x := by
    have h1 := T_bottom fz i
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
  obtain ⟨_, _, _, gE⟩ := edge_fusion fz z1 i
  have gE' : EnxLimit.Grid (Theorem6.edge z (i+1)) (hmax ((x + b.val + 1)/2) + 1 + n) :=
    gUp gE (by have := le_max_left (hmax x) (hmax b.val); omega)
  refine ⟨Theorem6.edge z (i+1), positive_edge_price ih fz z1 i ?_ tp, hi, ?_, gE'⟩
  · linarith
  · linarith

/-- `S3Amplify` `amplify` with `MarkLift` and the next edge discharged:
only the translate price at the base of x remains (for b > 1, x ≥ 2). -/
theorem amplify_edge {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s n : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (la : Limit a)
    (lo : 15/8 ≤ T^[s] a) (core : b.val = 1 ∨ 5/4 ≤ b.val) (unit : b.val = 1 → T^[s] a < 2)
    (tp : 5/4 ≤ b.val → 2 ≤ T^[s] a → TranslatePrice (base (T^[s] a)))
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR ((a+N)/2) n) d (cellR (S^[j] a) m) ∧
      2*(hmax ((a+N)/2) + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s :=
  amplify ih fa pr NP la lo core unit
    (fun hb hx => next_edge ih fa pr NP hx n (tp hb hx)) j grid

/-- (10) and its lift together: from an occupied stage-b witness a < B ≤ P. -/
theorem projection_lift {P : ℚ} (ih : IH P) (b : OmegaBase) {a B : ℚ} (fa : IsFusible a)
    (ba : b.val ≤ a) (aB : a < B) (BP : B ≤ P) (wB : OrderedOmegaDerivative b B) :
    ∃ s N, Projection b a s N ∧ N ≤ B ∧
      InteriorPrefix ((a+N)/2) s ((T^[s] a + b.val + 1)/2) ∧
      S3Amplify.MarkLift a (T^[s] a) ((a+N)/2) ((T^[s] a + b.val + 1)/2) s := by
  obtain ⟨s, N, pr, NB⟩ := S3Project.projection ih b fa ba aB BP wB
  exact ⟨s, N, pr, NB, strict_lift ih fa pr (NB.trans BP), markLift ih fa pr (NB.trans BP)⟩

end

#print axioms window_not_bottom
#print axioms step_data
#print axioms lift_window
#print axioms up_top
#print axioms leg
#print axioms strict_lift
#print axioms markLift
#print axioms midpoint_rank
#print axioms limit_midpoint
#print axioms two_limit_gain
#print axioms amplify
#print axioms projection_lift
#print axioms T_bottom
#print axioms rank_two_below_translate
#print axioms T_bottom_rank
#print axioms descent_rank
#print axioms limit_descent
#print axioms midpoint_rank_two
#print axioms two_mates_gain
#print axioms translate_price_one
#print axioms edge_limit
#print axioms edge_fusion
#print axioms positive_edge_price
#print axioms translate_bottom_price
#print axioms next_edge
#print axioms amplify_edge

end FusibleNumber.TheoremC.HeightBridge.EB.S3Link
