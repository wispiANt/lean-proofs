-- `Shifts`: the slots Rigid, EqualLift, Shift and NewTrace of
-- `Integration`.
module

public import Fusible.Integration

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Shifts
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration
noncomputable section

/-! ## Grid parity helpers -/

/-- A grid-(k+1) point is on grid k, or is after one more tick. -/
theorem grid_halve {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid x k ∨ EnxLimit.Grid (x + bit (k+1)) k := by
  obtain ⟨U, rfl⟩ := g
  obtain ⟨W, hW | hW⟩ := Int.even_or_odd' U
  · left
    refine ⟨W, ?_⟩
    rw [hW, pow_succ]
    push_cast
    field_simp <;> ring
  · right
    refine ⟨W+1, ?_⟩
    rw [hW]
    unfold bit
    push_cast
    rw [pow_succ]
    field_simp <;> ring

theorem not_grid_bit (k : ℕ) : ¬ EnxLimit.Grid (bit (k+1)) k := by
  rintro ⟨U, h⟩
  have pk : (0:ℚ) < 2^k := by positivity
  have hU : (U:ℚ) = 1/2 := by
    have e : (U:ℚ) = (U/2^k) * 2^k := by field_simp
    rw [e, ← h]
    unfold bit
    rw [pow_succ]
    field_simp <;> ring
  have h2 : ((2*U : ℤ) : ℚ) = 1 := by push_cast; rw [hU]; norm_num
  have : 2*U = 1 := by exact_mod_cast h2
  omega

theorem not_grid_bit_of_lt {j k : ℕ} (lt : j < k) : ¬ EnxLimit.Grid (bit k) j := by
  intro g
  have g' := gUp g (show j ≤ k-1 by omega)
  rw [show k = (k-1)+1 by omega] at g'
  exact not_grid_bit _ g'

theorem least_of_pred {x : ℚ} {k : ℕ} (pos : 0 < k) (g : EnxLimit.Grid x k)
    (ng : ¬ EnxLimit.Grid x (k-1)) : LeastGrid x k :=
  ⟨g, fun j lt h => ng (gUp h (by omega))⟩

/-- An odd grid-k point minus one tick is on grid k-1. -/
theorem odd_sub_bit {x : ℚ} {k : ℕ} (pos : 0 < k) (g : EnxLimit.Grid x k)
    (ng : ¬ EnxLimit.Grid x (k-1)) : EnxLimit.Grid (x - bit k) (k-1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel] at ng ⊢
  have h := (grid_halve g).resolve_left ng
  have two : EnxLimit.Grid (2 * bit (k'+1)) k' := by
    rw [bit_succ]
    have : 2 * (bit k' / 2) = bit k' := by ring
    rw [this]; exact gPow k' k' le_rfl
  have := gSub h two
  have e : x + bit (k'+1) - 2 * bit (k'+1) = x - bit (k'+1) := by ring
  rwa [e] at this

/-- The difference of two odd grid-k points is on grid k-1. -/
theorem odd_sub_odd {x y : ℚ} {k : ℕ} (pos : 0 < k) (gx : EnxLimit.Grid x k)
    (nx : ¬ EnxLimit.Grid x (k-1)) (gy : EnxLimit.Grid y k) (ny : ¬ EnxLimit.Grid y (k-1)) :
    EnxLimit.Grid (x - y) (k-1) := by
  have := gSub (odd_sub_bit pos gx nx) (odd_sub_bit pos gy ny)
  have e : x - bit k - (y - bit k) = x - y := by ring
  rwa [e] at this

/-! ## Shift -/

/-- (unequal depths). `J = max(E, ν(V)) = ν(B) > M`, `J < l` because X and R are
odd on grid l and `c` is even there (so V is even), and `Y = B - b_J` lies in the window
`[R_0, R]`, above V, on a grid finer than J. The exclusion of `B = v+1` is the
hypothesis `R + bit l < v+1`, which Rigid supplies. -/
theorem shift_proved : Shift := by
  intro P v X V R Z b n l H p q k s i E e f u pos gr lim bs top gu gv el ne
  dsimp only
  obtain ⟨J, hJ⟩ : ∃ J, J = max E e := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = R + bit l - bit J := ⟨_, rfl⟩
  rw [← hY]
  have JE : E ≤ J := hJ ▸ le_max_left E e
  have Je : e ≤ J := hJ ▸ le_max_right E e
  have JEe : J = E ∨ J = e := by rw [hJ]; exact max_choice E e
  obtain ⟨M, hM⟩ : ∃ M, M = hmax v+1+n := ⟨_, rfl⟩
  have wM : Integration.width v n = bit M := by rw [hM]; exact width_eq v n
  have M1 : 1 ≤ M := by omega
  have gv0 : EnxLimit.Grid v M := Splits.gridF f.fv (by omega)
  have gv1 : EnxLimit.Grid (v+1) M := gAdd gv0 (gOne _)
  have gc : EnxLimit.Grid (v+2*gapOf v-Integration.width v n) M := by
    rw [two_gapOf, wM]
    exact gSub (gAdd gv0 (gPow _ _ (by omega))) (gPow _ _ le_rfl)
  have gR0 : EnxLimit.Grid (v+1-bit M) M := gSub gv1 (gPow _ _ le_rfl)
  have baseR : v+1-bit M ≤ R := wM ▸ f.baseR
  have bl := bit_pos l
  have sum : X+bit l+V = (v+2*gapOf v-Integration.width v n)+(R+bit l) := by linarith [u.sum]
  -- B = R + b_l is strictly inside (R_0, v+1), so it is not on grid M.
  have nB : ¬ EnxLimit.Grid (R+bit l) M := by
    intro g
    have := PullBack.bit_le_of_grid_lt gR0 g (by linarith)
    linarith
  have lM : M < l := by
    by_contra h
    exact nB (gUp (gAdd gr.1 (gPow l l le_rfl)) (by omega))
  have l1 : 0 < l := by omega
  -- X is odd on grid l, since X + b_l is on grid E < l.
  have gX : EnxLimit.Grid X l := by
    have g2 := gSub (gUp gu.1 el.le) (gPow l l le_rfl)
    have e : X + bit l - bit l = X := by ring
    rwa [e] at g2
  have nX : ¬ EnxLimit.Grid X (l-1) := by
    intro h
    have := gSub (gUp gu.1 (show E ≤ l-1 by omega)) h
    have e : X + bit l - X = bit l := by ring
    rw [e] at this
    exact not_grid_bit_of_lt (by omega) this
  have nR : ¬ EnxLimit.Grid R (l-1) := gr.2 _ (by omega)
  -- V = c + (R - X) is even on grid l.
  have gVl : EnxLimit.Grid V (l-1) := by
    have h := gAdd (gUp gc (show M ≤ l-1 by omega)) (odd_sub_odd l1 gr.1 nR gX nX)
    have e : v+2*gapOf v-Integration.width v n + (R - X) = V := by linarith
    rwa [e] at h
  have el' : e ≤ l-1 := le_of_not_gt fun lt => gv.2 _ lt gVl
  have Jl : J < l := by omega
  have J1 : 0 < J := by omega
  -- W = X + b_l + V has least grid J = max(E, e).
  have gW : EnxLimit.Grid (X+bit l+V) J := gAdd (gUp gu.1 (by omega)) (gUp gv.1 (by omega))
  have nW : ¬ EnxLimit.Grid (X+bit l+V) (J-1) := by
    intro h
    rcases lt_or_gt_of_ne ne.symm with lt | gt
    · have := gSub h (gUp gu.1 (show E ≤ J-1 by omega))
      have e' : X+bit l+V-(X+bit l) = V := by ring
      rw [e'] at this
      exact gv.2 _ (by omega) this
    · have := gSub h (gUp gv.1 (show e ≤ J-1 by omega))
      have e' : X+bit l+V-V = X+bit l := by ring
      rw [e'] at this
      exact gu.2 _ (by omega) this
  have MJ : M < J := by
    by_contra h
    have := gSub (gUp gW (show J ≤ M by omega)) gc
    rw [sum, add_sub_cancel_left] at this
    exact nB this
  have gB : EnxLimit.Grid (R+bit l) J := by
    have := gSub gW (gUp gc MJ.le)
    rwa [sum, add_sub_cancel_left] at this
  have nB' : ¬ EnxLimit.Grid (R+bit l) (J-1) := by
    intro h
    have := gAdd (gUp gc (show M ≤ J-1 by omega)) h
    rw [← sum] at this
    exact nW this
  have least : LeastGrid (R+bit l) J := least_of_pred J1 gB nB'
  have bJl := bit_lt Jl
  have bMJ := bit_le MJ.le
  refine ⟨Jl, ?_, ?_, ?_, least, J-1, by omega, ?_⟩
  · rw [wM, hY]
    have := PullBack.bit_le_of_grid_lt (gUp gR0 MJ.le) gB (by linarith)
    linarith
  · rw [hY]; linarith
  · rw [hY]
    have hx := f.high
    have wpos : 0 < Integration.width v n := wM ▸ bit_pos M
    linarith [u.sum]
  · rw [hY]; exact odd_sub_bit J1 gB nB'

/-! ## Successor cells and pure bottoms -/

theorem S_spec {w : ℚ} (fw : IsFusible w) : IsFusible (S w) ∧ hmax (S w) = hmax w + 1 := by
  have e : S w = w + 1/2^(hmax w+1) := rfl
  rw [e]
  exact ⟨(succ_eq fw).1, hmax_succ fw⟩

theorem iter_spec {w : ℚ} (fw : IsFusible w) (j : ℕ) :
    IsFusible (S^[j] w) ∧ hmax (S^[j] w) = hmax w + j := by
  induction j with
  | zero => exact ⟨fw, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨f', h'⟩ := S_spec ih.1
    exact ⟨f', by rw [h', ih.2]; ring⟩

theorem iter_mono {w : ℚ} (a d : ℕ) : S^[a] w ≤ S^[a+d] w := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have : S^[a+d] w ≤ S (S^[a+d] w) := by
      show S^[a+d] w ≤ S^[a+d] w + gapOf (S^[a+d] w)
      linarith [gapOf_pos (S^[a+d] w)]
    exact ih.trans this

/-- The successor departure: from a cell over `S w` the actual step lands on the
next cell over `w`, one index later (same precision). -/
theorem T_succ_cell {w : ℚ} (fw : IsFusible w) (k : ℕ) :
    T (cellR (S w) k) = cellR w (k+1) := by
  rw [T_cellR (S_spec fw).1 k]
  have hg : gapOf (S w) = gapOf w / 2 := by
    unfold gapOf
    rw [(S_spec fw).2]
    ring
  rw [hg]
  have hS : S w = w + gapOf w := rfl
  rw [hS]
  unfold cellR
  ring

/-- `σ−2`-style successor runs: `j` departures from `C(S^j w, k)` reach `C(w, k+j)`. -/
theorem walk_succ {w : ℚ} (fw : IsFusible w) (j : ℕ) :
    ∀ k, CellTrace 1 (cellR (S^[j] w) k) j (cellR w (k+j)) := by
  induction j with
  | zero => intro k; exact .nil _
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply']
    have fj := (iter_spec fw j).1
    have step := ih (k+1)
    rw [← T_succ_cell fj k] at step
    have e : k + (j+1) = k+1+j := by omega
    rw [e]
    exact .step (by linarith [(ReferenceBit.cell_bounds (S (S^[j] w)) k).1,
      (S_spec fj).1.nonneg]) step

/-- The bottom reference `v+1-b_{h(v)+m+1}` is pure (a cell), so its strict lag is 0
(as in compare_column). -/
theorem pure_excluded {v Y b : ℚ} {q k m : ℕ} (fv : IsFusible v) (band : 2 < v)
    (inf : InfiniteLeftRank Y) (lag : StrictLag Y q b k) (pos : 0 < q)
    (bot : Y = v+1-bit (hmax v+m+1)) : False := by
  have occ : IsFusible (base Y) :=
    (base_spec (by linarith [infinite_left_rank_ge_two inf] : 1 ≤ Y)).1
  have head : Y = cellR (base Y) (idx Y) := by
    rw [bot]; exact (StageTransfer.bottom_reference_pure fv (by linarith) m).1
  have one : 1 ≤ base Y := by
    rw [bot]; exact le_trans (by norm_num) (StageTransfer.bottom_reference_base_ge_two fv band m)
  have start : StrictLag Y 0 (base Y) (idx Y) := ⟨occ,one,by rw [← head]; exact .nil _⟩
  exact (pos.ne' (lag_unique lag start).1).elim

/-! ## Rigid -/

/-- **Named hypothesis.** "X has rank σ−2", σ = H − l, for the finite floor X
of the normalized row. -/
def RankX : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  Normal C P v F g n D l X V → ¬ InfiniteLeftRank X → HasLeftRank (hmax g - l - 2) X

/-- `D = ν(R) = l` from the carry depth (AlignWidth; its two
`f = 0` cases put R at the pure R₀, contradicting `q > 0`); X is finite since infinite X
gives `D < l`; transfer in the split V, X at `P₀ = P − tail/2` (stage_transfer_window, with
RankX) gives `b ≥ S^{σ−2} Z`; successor departures give `s = j`, `M₁ = K`; (21) forces (25);
`k > 0` since at a translate `ν(b) ≤ h(b) < K`; `B = R + b_l < v+1` since `B = v+1` makes R pure. -/
theorem rigid_proved (align : AlignWidth) (rank : RankX) : Rigid := by
  intro C n D l p q k s i P v F g X V R Z b z eq f u pos gr lim run
  obtain ⟨M, hM⟩ : ∃ M, M = hmax v+1+n := ⟨_, rfl⟩
  have wM : Integration.width v n = bit M := by rw [hM]; exact width_eq v n
  have gv0 : EnxLimit.Grid v M := Splits.gridF f.fv (by omega)
  have gv1 : EnxLimit.Grid (v+1) M := gAdd gv0 (gOne _)
  have gR0 : EnxLimit.Grid (v+1-bit M) M := gSub gv1 (gPow _ _ le_rfl)
  have baseR : v+1-bit M ≤ R := wM ▸ f.baseR
  have pureAt : ∀ m, R ≠ v+1-bit (hmax v+m+1) := fun m e =>
    pure_excluded f.fv f.band u.inf u.lag pos e
  have R0R : v+1-bit M < R := by
    refine lt_of_le_of_ne baseR fun e => pureAt n ?_
    rw [← e, hM, show hmax v+1+n = hmax v+n+1 by omega]
  have lM : M < l := by
    by_contra h
    have := PullBack.bit_le_of_grid_lt gR0 (gUp gr.1 (by omega)) R0R
    linarith [f.top]
  have top : R + bit l < v+1 := by
    have st := gStep gr.1 (gUp gv1 lM.le) f.top
    refine lt_of_le_of_ne st fun e => pureAt (l - hmax v - 1) ?_
    rw [show hmax v + (l - hmax v - 1) + 1 = l by omega]
    show R = v+1-1/2^l
    linarith
  -- D = l
  have w := align z.failed z.surv z.start z.deep
  rw [← eq] at w
  have Dl : D = l := by
    rcases w.2.2.2 with ⟨_,_,gD,_⟩ | ⟨f0,_,_⟩ | ⟨f0,_,_⟩
    · exact le_antisymm (le_of_not_gt fun lt => gD.2 _ lt gr.1)
        (le_of_not_gt fun lt => gr.2 _ lt gD.1)
    · exfalso; rw [wM] at f0; linarith
    · exfalso; rw [wM] at f0; linarith
  -- X is finite, of rank σ−2
  have nX : ¬ InfiniteLeftRank X := fun h => (z.half h).ne Dl
  have rX := rank z nX
  -- the split V, X at P₀ = P − tail/2
  have fl := z.failed
  have size := wide w z.start z.deep
  obtain ⟨t0,tu⟩ := tail_bounds P v g n
  have deep := z.deep
  have sum : V+X = 2*P-1-Integration.tail P v g n := by
    linarith [fl.row.split.value,arms z.toBaseRow,z.arm]
  have sp : Split (P-Integration.tail P v g n/2) V X := by
    refine ⟨z.infiniteV 0,z.occupied,?_,by linarith⟩
    have vl := floor_high z.toBaseRow (by omega)
    rw [abs_lt]
    constructor <;> linarith [parent_lt fl.row,z.high,bit_pos (hmax g)]
  have rQ : ref (P - Integration.tail P v g n/2) v n = R := by rw [eq, ref_eq, ref_eq]; ring
  have rr := ref_eq (P - Integration.tail P v g n/2) v n
  rw [rQ] at rr
  have wd : Integration.width v n = gapOf v / 2^n := rfl
  have e1 : gapOf v / 2^(n+1) = gapOf v / 2^n / 2 := by rw [pow_succ]; ring
  have R0R' : v + 1 - gapOf v / 2^n < R := by rw [← wd, wM]; exact R0R
  have lo : Theorem6.edge v n < P - Integration.tail P v g n/2 := by
    unfold Theorem6.edge Theorem6.S; linarith
  have hi : P - Integration.tail P v g n/2 < Theorem6.edge v (n+1) := by
    unfold Theorem6.edge Theorem6.S; rw [e1]; linarith [f.top]
  obtain ⟨A, hA, exA⟩ := f.stage
  have tr := StageTransfer.stage_transfer_window f.ih f.fv lo hi (by linarith) exA.1 rX sp
  rw [rQ] at tr
  -- the exact stage of R is b
  have fb : IsFusible b := u.lag.1
  have b1 : 1 ≤ b := u.lag.2.1
  have exB := (lag_stage u.lag f.ih f.below.le (⟨b, fb, b1⟩ : OmegaBase)).mpr rfl
  -- successor departures from b to Z
  obtain ⟨j, hj⟩ := run
  have fZ : IsFusible Z := lim.1
  have hbZ := (iter_spec fZ j).2
  rw [← hj] at hbZ
  have w₁ := walk_succ fZ j k
  rw [← hj] at w₁
  obtain ⟨js, ki⟩ := PullBack.visit_unique fZ w₁ (u.walk.lower (by norm_num))
  -- b ≥ S^{σ−2} Z
  have sj : hmax g - l - 2 ≤ j := by
    by_contra lt
    push_neg at lt
    apply exB.2
    apply tr.mono
    show S b ≤ (omegaBaseSucc^[hmax g - l - 2] A).val
    rw [succ_val, hA, hj, ← Function.iterate_succ_apply' S j Z]
    obtain ⟨d, hd⟩ : ∃ d, hmax g - l - 2 = (j+1) + d := ⟨hmax g - l - 2 - (j+1), by omega⟩
    rw [hd]
    exact iter_mono (j+1) d
  -- counting (21), (25)
  obtain ⟨ql, lg⟩ := lag_grid u.lag gr
  have cellLe : l - q ≤ hmax b + 1 + k :=
    le_of_not_gt fun lt => lg.2 _ lt (ReferenceBit.cell_grid fb k)
  have k0 : k = 0 → l - q ≤ hmax b := by
    intro k0
    subst k0
    refine le_of_not_gt fun lt => lg.2 _ lt ?_
    have e : cellR b 0 = b + 1 := by
      rw [ReferenceBit.cell_value]
      show b + 1/2^(hmax b+1) + 1 - 1/2^(hmax b+1+0) = b+1
      rw [Nat.add_zero]; ring
    rw [e]
    exact gAdd (Splits.gridF fb le_rfl) (gOne _)
  have time := u.time
  refine ⟨Dl, by omega, js ▸ hj, by omega, ?_, by omega, top⟩
  rcases Nat.eq_zero_or_pos k with k0' | kp
  · have := k0 k0'; omega
  · exact kp

/-! ## EqualLift -/

/-- **Named hypothesis.** "An infinite point of depth j and stage z keeps at
least stage z on adding `b_j − b_a` for `a ≥ j` when the result is below P." -/
def StageKeep : Prop := ∀ {P x : ℚ} {j a : ℕ} (A : OmegaBase), IH P →
  OrderedOmegaDerivative A x → LeastGrid x j → j ≤ a → x + bit j - bit a < P →
  OrderedOmegaDerivative A (x + bit j - bit a)

/-- **Named hypothesis.** At equal depths `E = ν(U) = ν(V)`, the arm `U − b_E`
(`U = X + b_l`) "is infinite by the previous tick of U". -/
def PrevTick : Prop := ∀ {C D : ℕ} {F g P v X V : ℚ} {n l E : ℕ},
  Normal C P v F g n D l X V → LeastGrid (X+bit l) E → LeastGrid V E →
  InfiniteLeftRank (X + bit l - bit E)

/-- Integration's EqualLift with the two antecedents the split uses and the slot omits:
the row `Normal` and `R = ref − tail` (both are in scope at its only caller, `twice`). They give
`P₀ = P − tail/2 ≤ P` (IH at the parent) and the legality `|V − X| < 1`; Fixed and Column alone
give neither (Fixed bounds X only by `X + b_l < P`, and P only by `v+1 ≤ P`). -/
def EqualLiftN : Prop := ∀ {C D : ℕ} {P v F g X V R Z b : ℚ} {n l p q k s i E : ℕ},
  Normal C P v F g n D l X V → R = ref P v n - Integration.tail P v g n →
  Fixed P v X V R Z n l (hmax g) p → Column X V R Z R v b n l (hmax g) p l q k s i →
  0 < q → LeastGrid R l → Limit Z → b = S^[s] Z → R+bit l < v+1 →
  LeastGrid (X+bit l) E → LeastGrid V E →
  ∃ A : OmegaBase, A.val = Z ∧ OrderedOmegaDerivative (omegaBaseSucc^[s+1] A) R

/-- `E > M` (U + V = c + B is on grid E, B is not on grid M); the arms
`V' = V + b_E − w` (stage ≥ Z by StageKeep, below R) and `U' = U − b_E` (infinite by PrevTick)
sum to `c + R`, form a legal split of `P₀ = P − tail/2 ≤ P` in the window of v, and transfer
(stage_transfer_window, infinite arm) puts every finite successor of Z, in particular
`S^{s+1} Z`, below the stage of `R = ref P₀ v n`. -/
theorem equalLiftN_proved (keep : StageKeep) (prev : PrevTick) : EqualLiftN := by
  intro C D P v F g X V R Z b n l p q k s i E z eq f u pos gr lim bs top gu gv
  obtain ⟨M, hM⟩ : ∃ M, M = hmax v+1+n := ⟨_, rfl⟩
  have wM : Integration.width v n = bit M := by rw [hM]; exact width_eq v n
  have gv0 : EnxLimit.Grid v M := Splits.gridF f.fv (by omega)
  have gv1 : EnxLimit.Grid (v+1) M := gAdd gv0 (gOne _)
  have gc : EnxLimit.Grid (v+2*gapOf v-Integration.width v n) M := by
    rw [two_gapOf, wM]
    exact gSub (gAdd gv0 (gPow _ _ (by omega))) (gPow _ _ le_rfl)
  have gR0 : EnxLimit.Grid (v+1-bit M) M := gSub gv1 (gPow _ _ le_rfl)
  have baseR : v+1-bit M ≤ R := wM ▸ f.baseR
  have bl := bit_pos l
  have bMp := bit_pos M
  have sum : X+bit l+V = (v+2*gapOf v-Integration.width v n)+(R+bit l) := by linarith [u.sum]
  have nB : ¬ EnxLimit.Grid (R+bit l) M := by
    intro g'
    have := PullBack.bit_le_of_grid_lt gR0 g' (by linarith)
    linarith
  have lM : M < l := by
    by_contra h
    exact nB (gUp (gAdd gr.1 (gPow l l le_rfl)) (by omega))
  have EM : M < E := by
    by_contra h
    have gW : EnxLimit.Grid (X+bit l+V) M := gAdd (gUp gu.1 (by omega)) (gUp gv.1 (by omega))
    have := gSub gW gc
    rw [sum, add_sub_cancel_left] at this
    exact nB this
  have El : E ≤ l := le_of_not_gt fun lt => gu.2 _ lt u.gu
  have bE := bit_le El
  have bEM : bit E ≤ bit (M+1) := bit_le (by omega)
  have bM1 : bit (M+1) = bit M / 2 := bit_succ M
  have R0R : v+1-bit M < R := by
    refine lt_of_le_of_ne baseR fun e => pure_excluded (m := n) f.fv f.band u.inf u.lag pos ?_
    rw [← e, hM, show hmax v+1+n = hmax v+n+1 by omega]
  obtain ⟨A, hA, exA⟩ := f.stage
  have hx := f.high
  have V'R : V + bit E - bit l < R := by linarith [u.sum]
  have sV := keep A f.ih exA.1 gv El (by linarith [f.below])
  have iU := prev z gu gv
  have fl := z.failed
  have deep := z.deep
  obtain ⟨t0,tu⟩ := tail_bounds P v g n
  have sumP : V+X = 2*P-1-Integration.tail P v g n := by
    linarith [fl.row.split.value,arms z.toBaseRow,z.arm]
  have vl := floor_high z.toBaseRow (by omega)
  have pl := parent_lt fl.row
  have gp := gapOf_pos v
  have sp : Split (P-Integration.tail P v g n/2) (V + bit E - bit l) (X + bit l - bit E) := by
    refine ⟨sV.infinite 0, iU 0, ?_, by linarith⟩
    rw [abs_lt]
    constructor <;> linarith [bit_pos (hmax g), u.sum, f.top]
  have rQ : ref (P - Integration.tail P v g n/2) v n = R := by rw [eq, ref_eq, ref_eq]; ring
  have rr := ref_eq (P - Integration.tail P v g n/2) v n
  rw [rQ] at rr
  have wd : Integration.width v n = gapOf v / 2^n := rfl
  have e1 : gapOf v / 2^(n+1) = gapOf v / 2^n / 2 := by rw [pow_succ]; ring
  have R0R' : v + 1 - gapOf v / 2^n < R := by rw [← wd, wM]; exact R0R
  have lo : Theorem6.edge v n < P - Integration.tail P v g n/2 := by
    unfold Theorem6.edge Theorem6.S; linarith
  have hi : P - Integration.tail P v g n/2 < Theorem6.edge v (n+1) := by
    unfold Theorem6.edge Theorem6.S; rw [e1]; linarith [f.top]
  have tr := StageTransfer.stage_transfer_window f.ih f.fv lo hi (by linarith) sV (iU (s+1)) sp
  rw [rQ] at tr
  exact ⟨A, hA, tr⟩

/-! ## NewTrace -/

/-- **Named hypothesis.** The chart shift: Y = B − b_J is occupied (lifted
by legal inverse fusions), and its actual walk reaches a cell over Z after q+s steps (q charts to
`b+1`, or q−1 charts to the preceding edge on `Sb`, then σ−2 resp. σ−1 successor departures) at
precision `N' = J − q`. -/
def ShiftedWalk : Prop := ∀ {P v X V R Z b : ℚ} {n l H p q k s i J : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z R v b n l H p l q k s i →
  0 < q → LeastGrid R l → b = S^[s] Z → q+(hmax b+1+k) = l → 0 < k →
  LeastGrid (R+bit l) J → J < l →
  let Y := R + bit l - bit J
  V < Y → IsFusible Y ∧ ∃ i', CellTrace 2 Y (q+s) (cellR Z i') ∧ q+(hmax Z+1+i') = J

/-- An interior prefix stops no later than any actual walk reaches a bottom. -/
theorem prefix_le_trace {x y z : ℚ} {p d : ℕ} (w : InteriorPrefix x p z)
    (t : CellTrace 2 x d y) (bot : Bottom y) : p ≤ d := by
  by_contra lt
  push_neg at lt
  have h := (first w lt).2
  rw [t.at_end] at h
  exact h bot

/-- Infinite rank of Y from occupancy and the walk (its first stop is a cell,
strict charts), and the first pure point: `q', b', K'` from the actual strict lag of Y and `s'` the
remaining actual steps to Z, so `q' + s' = q + s` (27). -/
theorem newTrace_proved (sw : ShiftedWalk) : NewTrace := by
  intro P v X V R Z b n l H p q k s i J f u pos gr bs depth kp gb jl Y vy
  obtain ⟨fY, i', tr, cnt⟩ := sw f u pos gr bs depth kp gb jl vy
  have hY : Y = R + bit l - bit J := rfl
  clear_value Y
  rw [← hY] at fY tr
  obtain ⟨A, hA, _⟩ := f.stage
  have fZ : IsFusible Z := hA ▸ A.2.1
  have Z2 : 2 ≤ cellR Z i' := by linarith [(ReferenceBit.cell_bounds Z i').1, f.major]
  have tr1 : CellTrace 1 Y (q+s) (cellR Z i') := tr.lower (show (1:ℚ) ≤ 2 by norm_num)
  have Y2 : 2 ≤ Y := Z2.trans (PullBack.trace_le tr1)
  have YP : Y ≤ P := by rw [hY]; linarith [bit_lt jl, f.below]
  obtain ⟨_, p0, z0, _, w₀, _, _, _, _, stop, iff⟩ := chart f.ih fY Y2 YP
  have pd : p0 ≤ q+s := prefix_le_trace w₀ tr (cell_bottom fZ i')
  have inf : InfiniteLeftRank Y := by
    apply iff.mp
    refine stop.resolve_right fun low => ?_
    have suf := PullBack.trace_suffix tr1 p0 pd
    rw [w₀.to_trace.at_end] at suf
    have := PullBack.trace_le suf
    linarith [low.2]
  obtain ⟨q', b', k', lag⟩ := lag_exists f.ih YP inf
  have qd : q' ≤ q+s := prefix_le_trace lag.2.2 tr (cell_bottom fZ i')
  have suf := PullBack.trace_suffix tr q' qd
  rw [lag.2.2.to_trace.at_end] at suf
  exact ⟨inf, b', q', k', q+s-q', i', lag, suf, by omega, cnt⟩

#print axioms shift_proved
#print axioms rigid_proved
#print axioms equalLiftN_proved
#print axioms newTrace_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Shifts
