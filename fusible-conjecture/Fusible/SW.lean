module

public import Fusible.SWTrees

@[expose] public section

/-! # Lemma SW (swap descent), 

Lemma SW: exchange two depth-3 leaves of a split.
`a = A1 ~ a1`, `a1 = A2 ~ A3` (`a1 = T a`, `A3 = T a1`), `b = cb ~ tb`, `cb = B1 ~ B2` (`tb = T b`,
`B2 = T cb`); `x = B1 ~ A3`, `Q = x ~ tb`, `a1' = A2 ~ B2`, `C = A1 ~ a1'`, and `C ~ Q = a ~ b`.
With Good and HighFromOne below a bound `M` (as `md_core`), `h u ≥ max (h a) (h b) + 2`.

1. `cell_frame`: for every `q ≥ 1`, `2q-1-T q` (the fixed part) is fusible and
   `base q + 1 - m(base q) ≤ T q < base q + 1`.
2. `hmax_base_ge` (grid gap bound): a fusible `w ≤ q-1` on the `2^-k` grid with `h w ≥ k` and
   `q - 1 < w + 2^-k` give `h (base q) ≥ k`.
3. `sw_core` (Lemma SW, general), `sw1_core` (the plain medial move, `SW_1`, any `a`).
4. Gap bounds: every fusible in `[65/32, 33/16)` has `m ≤ 2^-8` (`hmax_ge_33`), in `[135/64, 17/8)`
   `m ≤ 2^-10` (`hmax_ge_17`), in `[251/128, 2)` `m ≤ 2^-7` (`hmax_ge_2`).
5. Strip instances: `strip_33_16` (`a ∈ [67/32 - 2^-10, 67/32)`), `strip_17_8`
   (`a ∈ [137/64 - 2^-11, 137/64)`), `strip_2` (`a ∈ [33/16 - 2^-8, 33/16)`, by `sw1_core`).
6. `BaseBand` from two named premises for the rows outside the strips; `conj_below_13_4_sw`. -/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace SW

/-! ## General cell facts -/

theorem cell_frame {q : ℚ} (h : 1 ≤ q) :
    IsFusible (2*q-1-T q) ∧ base q + 1 - gapOf (base q) ≤ T q ∧ T q < base q + 1 := by
  have bs := base_spec h
  have iv := strip_spec h
  let v := base q
  let n := idx q
  let H := gapOf v / (2 : ℚ)^n
  have eqc : MD.fixedPart q = Z v - H := by
    change Splits.sj v (n+1) = _
    rw [Splits.sj_c, show hmax v+(n+1)=hmax v+1+n by omega, Splits.pw_add]
    rfl
  have hH : 0 < H := div_pos (gapOf_pos v) (by positivity)
  have hHm : H ≤ gapOf v := by
    have h := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simpa [H] using h
  have lo : edge v (S v) n ≤ q := iv.2.2.2.2.1
  have hi : q < edge v (S v) (n+1) := iv.2.2.2.2.2
  rw [edges] at lo hi
  change S v+1-H ≤ q at lo
  change q < S v+1-gapOf v/2^(n+1) at hi
  have half : gapOf v/2^(n+1) = H/2 := by dsimp only [H]; rw [pow_succ]; ring
  rw [half] at hi
  have tr : T q = 2*q-1-MD.fixedPart q := by
    rw [T_eq iv, FusibleNumber.Theorem6.partner_eq, eqc]
    change 2*q-1-(Z v-1/2^(hmax v+1+n)) = _
    rw [Splits.pw_add]
    rfl
  have e2 : 2*q-1-T q = MD.fixedPart q := by rw [tr]; ring
  have fF : IsFusible (MD.fixedPart q) := (Splits.sj_fus bs.1 _).1
  refine ⟨e2 ▸ fF, ?_, ?_⟩
  · rw [tr, eqc]; dsimp only [S, Z] at lo hi ⊢; linarith
  · rw [tr, eqc]; dsimp only [S, Z] at lo hi ⊢; linarith

theorem base_le {q : ℚ} (h : 1 ≤ q) : base q ≤ q - 1 := (base_spec h).2.1

theorem base_ge {q w : ℚ} (h : 1 ≤ q) (hw : IsFusible w) (wq : w ≤ q - 1) : w ≤ base q :=
  (base_spec h).2.2 w hw wq

theorem gap_le {v : ℚ} {k : ℕ} (hk : k ≤ hmax v) : gapOf v ≤ 1/2^(k+1) := by
  unfold gapOf
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Grid gap bound.** -/
theorem hmax_base_ge {q w : ℚ} {k : ℕ} (h : 1 ≤ q) (hw : IsFusible w) (wq : w ≤ q - 1)
    (qw : q - 1 < w + 1/2^k) (gw : EnxLimit.Grid w k) (hk : k ≤ hmax w) : k ≤ hmax (base q) := by
  by_contra! hlt
  have bs := base_spec h
  have gb : EnxLimit.Grid (base q) k := Splits.gridF bs.1 hlt.le
  have wb : w ≤ base q := bs.2.2 w hw wq
  rcases wb.lt_or_eq with wlt | weq
  · have := gStep gw gb wlt
    linarith [bs.2.1]
  · rw [← weq] at hlt; omega

theorem T_cell {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) : T q = 2*q-1-x-(2-1/2^n)*(y-x) :=
  T_eq iv

theorem no_fus_one : ∀ w, IsFusible w → w ∉ Set.Ioo (1 : ℚ) (9/8) := by
  intro w hw hm
  have h := (succ_eq R2.one_fus).2 w hw
  rw [R2.hmax_one_eq] at h
  apply h
  refine ⟨hm.1, ?_⟩
  have := hm.2
  norm_num
  linarith

theorem hmax_nine_eighths : hmax (9/8 : ℚ) = 3 := by
  have h := hmax_succ R2.one_fus
  rw [R2.hmax_one_eq] at h
  norm_num at h
  exact h

theorem no_fus_98 : ∀ w, IsFusible w → w ∉ Set.Ioo (9/8 : ℚ) (19/16) := by
  intro w hw hm
  have h := (succ_eq fus_n9_8.1).2 w hw
  rw [hmax_nine_eighths] at h
  apply h
  refine ⟨hm.1, ?_⟩
  have := hm.2
  norm_num
  linarith

theorem iv_one {q : ℚ} {n : ℕ} (lo : 9/8 + 1 - (9/8 - 1)/2^n ≤ q)
    (hi : q < 9/8 + 1 - (9/8 - 1)/2^(n+1)) : InIv 1 (9/8) q n :=
  ⟨R2.one_fus, fus_n9_8.1, by norm_num, no_fus_one, lo, hi⟩

theorem iv_98 {q : ℚ} {n : ℕ} (lo : 19/16 + 1 - (19/16 - 9/8)/2^n ≤ q)
    (hi : q < 19/16 + 1 - (19/16 - 9/8)/2^(n+1)) : InIv (9/8) (19/16) q n :=
  ⟨fus_n9_8.1, fus_n19_16.1, by norm_num, no_fus_98, lo, hi⟩

/-! ## Lemma SW -/

/-- **Lemma SW (swap descent), general form.** IH below `M` (Good and HighFromOne, as `md_core`);
`u = a ~ b`; the cells `a1 = T a`, `A3 = T a1`, `tb = T b`, `cb = 2b-1-tb`, `B2 = T cb` (fixed parts
`A1 = 2a-1-a1`, `A2 = 2a1-1-A3`, `B1 = 2cb-1-B2`); (H1) the five fusions legal; (H2) the split
`{x, tb}` of `Q` HIGH; (H3) `a, a1, b, cb, Q < M`. Then `h u ≥ max (h a) (h b) + 2`. -/
theorem sw_core {M u a b a1 A3 tb cb B2 x Q a1' C : ℚ}
    (ih : ∀ t, IsFusible t → t < M → Good t ∧ HighFromOne t) (s : Split u a b)
    (ea1 : a1 = T a) (eA3 : A3 = T a1) (etb : tb = T b) (ecb : cb = 2*b-1-tb) (eB2 : B2 = T cb)
    (ex : x = ((2*cb-1-B2) + A3 + 1)/2) (eQ : Q = (x + tb + 1)/2)
    (ea1' : a1' = ((2*a1-1-A3) + B2 + 1)/2) (eC : C = ((2*a-1-a1) + a1' + 1)/2)
    (ha : 1 ≤ a) (ha1 : 1 ≤ a1) (hb : 1 ≤ b) (hcb : 1 ≤ cb)
    (aM : a < M) (a1M : a1 < M) (bM : b < M) (cbM : cb < M) (QM : Q < M)
    (L1 : |(2*cb-1-B2) - A3| < 1) (L2 : |x - tb| < 1) (L3 : |(2*a1-1-A3) - B2| < 1)
    (L4 : |(2*a-1-a1) - a1'| < 1) (L5 : |C - Q| < 1)
    (Q2 : 2 ≤ Q) (high : Z (base Q) ≤ min x tb) :
    max (hmax a) (hmax b) + 2 ≤ hmax u := by
  have gA := (ih a s.left aM).1 _ _ _ (strip_spec ha)
  change IsFusible (T a) ∧ hmax a = hmax (T a) + 1 at gA
  rw [← ea1] at gA
  have gA1 := (ih a1 gA.1 a1M).1 _ _ _ (strip_spec ha1)
  change IsFusible (T a1) ∧ hmax a1 = hmax (T a1) + 1 at gA1
  rw [← eA3] at gA1
  have gB := (ih b s.right bM).1 _ _ _ (strip_spec hb)
  change IsFusible (T b) ∧ hmax b = hmax (T b) + 1 at gB
  rw [← etb] at gB
  have fA1 : IsFusible (2*a-1-a1) := by have := (cell_frame ha).1; rwa [← ea1] at this
  have fA2 : IsFusible (2*a1-1-A3) := by have := (cell_frame ha1).1; rwa [← eA3] at this
  have fcb : IsFusible cb := by have := (cell_frame hb).1; rwa [← etb, ← ecb] at this
  have gCB := (ih cb fcb cbM).1 _ _ _ (strip_spec hcb)
  change IsFusible (T cb) ∧ hmax cb = hmax (T cb) + 1 at gCB
  rw [← eB2] at gCB
  have fB1 : IsFusible (2*cb-1-B2) := by have := (cell_frame hcb).1; rwa [← eB2] at this
  have fx := Splits.fuse_lb fB1 gA1.1 L1 ex
  have fQ := Splits.fuse_lb fx.1 gB.1 L2 eQ
  have fa1' := Splits.fuse_lb fA2 gCB.1 L3 ea1'
  have fC := Splits.fuse_lb fA1 fa1'.1 L4 eC
  have eu : u = (C + Q + 1)/2 := by
    have := s.value
    rw [eC, ea1', eQ, ex, ecb]
    linarith
  have fu := Splits.fuse_lb fC.1 fQ.1 L5 eu
  have bQ : 1 ≤ base Q := (base_spec (by linarith)).2.2 1 R2.one_fus (by linarith)
  have hQ := (ih Q fQ.1 QM).2
  have sQ : Split Q x tb := ⟨fx.1, gB.1, L2, eQ.symm⟩
  have notAtt : max (hmax x) (hmax tb) + 1 ≠ hmax Q := by
    rcases le_total x tb with h | h
    · exact hQ _ _ _ bQ (strip_spec (by linarith)) x tb sQ h (high.trans (min_le_left _ _))
    · have := hQ _ _ _ bQ (strip_spec (by linarith)) tb x sQ.swap h (high.trans (min_le_right _ _))
      rwa [max_comm] at this
  have := gA.2
  have := gA1.2
  have := gB.2
  have := fx.2.2
  have := fQ.2
  have := fu.2.2
  omega

/-- **`SW_1`, the plain medial move** (`md_core` without `17/8 ≤ a ≤ b < 3`): `u = C ~ Q` with
`Q = T a ~ T b`, `C = A1 ~ B1` (fixed parts). (H1) three fusions legal, (H2) `{T a, T b}` HIGH in
`Q`, (H3) `a, b, Q < M`. -/
theorem sw1_core {M u a b Q C : ℚ}
    (ih : ∀ t, IsFusible t → t < M → Good t ∧ HighFromOne t) (s : Split u a b)
    (eQ : Q = (T a + T b + 1)/2) (eC : C = ((2*a-1-T a) + (2*b-1-T b) + 1)/2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (aM : a < M) (bM : b < M) (QM : Q < M)
    (L1 : |T a - T b| < 1) (L2 : |(2*a-1-T a) - (2*b-1-T b)| < 1) (L3 : |C - Q| < 1)
    (Q2 : 2 ≤ Q) (high : Z (base Q) ≤ min (T a) (T b)) :
    max (hmax a) (hmax b) + 2 ≤ hmax u := by
  have gA := (ih a s.left aM).1 _ _ _ (strip_spec ha)
  change IsFusible (T a) ∧ hmax a = hmax (T a) + 1 at gA
  have gB := (ih b s.right bM).1 _ _ _ (strip_spec hb)
  change IsFusible (T b) ∧ hmax b = hmax (T b) + 1 at gB
  have fQ := Splits.fuse_lb gA.1 gB.1 L1 eQ
  have fC := Splits.fuse_lb (cell_frame ha).1 (cell_frame hb).1 L2 eC
  have eu : u = (C + Q + 1)/2 := by
    have := s.value
    rw [eC, eQ]
    linarith
  have fu := Splits.fuse_lb fC.1 fQ.1 L3 eu
  have bQ : 1 ≤ base Q := (base_spec (by linarith)).2.2 1 R2.one_fus (by linarith)
  have hQ := (ih Q fQ.1 QM).2
  have sQ : Split Q (T a) (T b) := ⟨gA.1, gB.1, L1, eQ.symm⟩
  have notAtt : max (hmax (T a)) (hmax (T b)) + 1 ≠ hmax Q := by
    rcases le_total (T a) (T b) with h | h
    · exact hQ _ _ _ bQ (strip_spec (by linarith)) _ _ sQ h (high.trans (min_le_left _ _))
    · have := hQ _ _ _ bQ (strip_spec (by linarith)) _ _ sQ.swap h (high.trans (min_le_right _ _))
      rwa [max_comm] at this
  have := gA.2
  have := gB.2
  have := fQ.2
  have := fu.2.2
  omega

/-- A paired row whose split misses its height by two is impossible (`S P` is a successor).
The closing step of `MD.paired_md`. -/
theorem paired_of_gap {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (a0 : 0 < a)
    (h : max (hmax a) (hmax b) + 2 ≤ hmax (S P)) : False := by
  have s := row.split
  have hp := SE1.hmax_pos s.left a0
  have gg := gFuse (Splits.gridF s.left (m := hmax (S P)-2) (by omega))
    (Splits.gridF s.right (m := hmax (S P)-2) (by omega))
  rw [s.value, show hmax (S P)-2+1=hmax (S P)-1 by omega] at gg
  exact RunLow32.not_succ_of_grid (q := hmax (S P)-1) (by omega) gg ⟨P, row.pred.1, rfl⟩

/-! ## Gap bounds on the strip images (the missing lemma, stronger form) -/

/-- Every fusible in `[65/32, 33/16)` has `h ≥ 7`, i.e. `m ≤ 2^-8 = 16e` (`e = 2^-12`). -/
theorem hmax_ge_33 {w : ℚ} (hw : IsFusible w) (lo : 65/32 ≤ w) (hi : w < 33/16) : 7 ≤ hmax w := by
  by_contra! hlt
  obtain ⟨W, hW⟩ := Splits.gridF hw (m := 6) (by omega)
  rw [hW] at lo hi
  norm_num at lo hi
  have l : (130 : ℤ) ≤ W := by exact_mod_cast (show (130 : ℚ) ≤ W by linarith)
  have r : W < 132 := by exact_mod_cast (show (W : ℚ) < 132 by linarith)
  interval_cases W
  · have e : w = 65/32 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n65_32.2; omega
  · have e : w = 131/64 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n131_64.2; omega

/-- Every fusible in `[135/64, 17/8)` has `h ≥ 9`, i.e. `m ≤ 2^-10 = 8e` (`e = 2^-13`). -/
theorem hmax_ge_17 {w : ℚ} (hw : IsFusible w) (lo : 135/64 ≤ w) (hi : w < 17/8) : 9 ≤ hmax w := by
  by_contra! hlt
  obtain ⟨W, hW⟩ := Splits.gridF hw (m := 8) (by omega)
  rw [hW] at lo hi
  norm_num at lo hi
  have l : (540 : ℤ) ≤ W := by exact_mod_cast (show (540 : ℚ) ≤ W by linarith)
  have r : W < 544 := by exact_mod_cast (show (W : ℚ) < 544 by linarith)
  interval_cases W
  · have e : w = 135/64 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n135_64.2; omega
  · have e : w = 541/256 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n541_256.2; omega
  · have e : w = 271/128 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n271_128.2; omega
  · have e : w = 543/256 := by rw [hW]; norm_num
    rw [e] at hlt; have := fus_n543_256.2; omega

/-- Every fusible in `[251/128, 2)` has `h ≥ 6`, i.e. `m ≤ 2^-7`. -/
theorem hmax_ge_2 {w : ℚ} (hw : IsFusible w) (lo : 251/128 ≤ w) (hi : w < 2) : 6 ≤ hmax w := by
  by_contra! hlt
  obtain ⟨W, hW⟩ := Splits.gridF hw (m := 5) (by omega)
  rw [hW] at lo hi
  norm_num at lo hi
  have l : (63 : ℤ) ≤ W := by exact_mod_cast (show (62 : ℚ) < W by linarith)
  have r : W < 64 := by exact_mod_cast (show (W : ℚ) < 64 by linarith)
  interval_cases W
  have e : w = 63/32 := by rw [hW]; norm_num
  rw [e] at hlt; have := fus_n63_32.2; omega

/-! ## Window arithmetic -/

/-- `S P` in `[v + 1, v + 1 + m(v))` for a row at base `v`. -/
theorem window_bounds {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) :
    v + 1 ≤ S P ∧ S P < v + 1 + gapOf v := by
  have lo : edge v (S v) n ≤ S P := row.window.2.2.2.2.1
  have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
  rw [edges] at lo hi
  have lo' : (v + gapOf v) + 1 - gapOf v / 2^n ≤ S P := lo
  have hi' : S P < (v + gapOf v) + 1 - gapOf v / 2^(n+1) := hi
  have d1 := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
  simp only [pow_zero, div_one] at d1
  have d2 : 0 < gapOf v / 2^(n+1) := div_pos (gapOf_pos v) (by positivity)
  constructor <;> linarith

theorem ih_split {P : ℚ} (ih : HeightIHFromOne P) :
    ∀ t, IsFusible t → t < P → Good t ∧ HighFromOne t :=
  fun t ht tl => ⟨(ih t ht tl).1, (ih t ht tl).2.1⟩

/-! ## Strip 33/16 (`e = 2^-12`) -/

theorem strip_33_16 {P a b : ℚ} {n : ℕ} (row : PairedHigh P (33/16) a b n) (ih : HeightIHFromOne P)
    (alo : 67/32 - 1/1024 ≤ a) (ahi : a < 67/32) : False := by
  have gv : gapOf (33/16 : ℚ) ≤ 1/4096 := by
    have := gap_le fus_n33_16.2; norm_num at this; exact this
  have wb := window_bounds row
  have hP : 33/16 + 1 ≤ P := (Band.band_bounds row (by norm_num)).2.1
  have sv := row.split.value
  -- the cells of a: base 1, index 1
  have Ta : T a = 2*a - 35/16 := by
    rw [T_cell (iv_one (n := 1) (by norm_num; linarith) (by norm_num; linarith))]; ring
  set a1 := T a with ea1
  have cfa1 := cell_frame (show (1:ℚ) ≤ a1 by linarith)
  have bA := base_ge (q := a1) (by linarith) fus_n511_512.1 (by linarith)
  have bA' := base_le (q := a1) (by linarith)
  have kA := hmax_base_ge (q := a1) (w := 511/512) (k := 9) (by linarith) fus_n511_512.1
    (by linarith) (by norm_num; linarith) ⟨511, by norm_num⟩ fus_n511_512.2
  have gA := gap_le kA
  norm_num at gA
  set A3 := T a1 with eA3
  -- the cells of b
  have b1lo : 65/32 ≤ b - 1 := by linarith
  have b1hi : b - 1 < 65/32 + 1/512 := by linarith
  have cfb := cell_frame (q := b) (by linarith)
  have bB := base_ge (q := b) (by linarith) fus_n65_32.1 b1lo
  have bB' := base_le (q := b) (by linarith)
  have kB := hmax_base_ge (q := b) (w := 65/32) (k := 9) (by linarith) fus_n65_32.1 b1lo
    (by norm_num; linarith) ⟨1040, by norm_num⟩ (by have := fus_n65_32.2; omega)
  have gB := gap_le kB
  norm_num at gB
  set tb := T b with etb
  set cb := 2*b-1-tb with ecb
  have Tcb : T cb = 2*cb - 17/8 := by
    rw [T_cell (iv_one (n := 0) (by norm_num; linarith) (by norm_num; linarith))]; ring
  set B2 := T cb with eB2
  set x := ((2*cb-1-B2) + A3 + 1)/2 with ex
  set Q := (x + tb + 1)/2 with eQ
  have q1lo : 65/32 ≤ Q - 1 := by linarith
  have q1hi : Q - 1 < 33/16 := by linarith
  have bQ := base_ge (q := Q) (by linarith) fus_n65_32.1 q1lo
  have bQ' := base_le (q := Q) (by linarith)
  have kQ := hmax_ge_33 (base_spec (show (1:ℚ) ≤ Q by linarith)).1 bQ (by linarith)
  have gQ := gap_le kQ
  norm_num at gQ
  have zQ : Z (base Q) ≤ min x tb := by
    apply le_min <;> dsimp only [Z] <;> linarith
  have key := sw_core (M := P) (a1' := ((2*a1-1-A3) + B2 + 1)/2)
    (C := ((2*a-1-a1) + (((2*a1-1-A3) + B2 + 1)/2) + 1)/2) (ih_split ih) row.split
    ea1 eA3 etb ecb eB2 ex eQ rfl rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by linarith) zQ
  exact paired_of_gap row (by linarith) key

/-! ## Strip 17/8 (`e = 2^-13`) -/

theorem strip_17_8 {P a b : ℚ} {n : ℕ} (row : PairedHigh P (17/8) a b n) (ih : HeightIHFromOne P)
    (alo : 137/64 - 1/2048 ≤ a) (ahi : a < 137/64) : False := by
  have gv : gapOf (17/8 : ℚ) ≤ 1/8192 := by
    have := gap_le fus_n17_8.2; norm_num at this; exact this
  have wb := window_bounds row
  have hP : 17/8 + 1 ≤ P := (Band.band_bounds row (by norm_num)).2.1
  have sv := row.split.value
  -- the cells of a: base 9/8, index 0; then a1 has base 1, index 1
  have Ta : T a = 2*a - 35/16 := by
    rw [T_cell (iv_98 (n := 0) (by norm_num; linarith) (by norm_num; linarith))]; ring
  set a1 := T a with ea1
  have Ta1 : T a1 = 2*a1 - 35/16 := by
    rw [T_cell (iv_one (n := 1) (by norm_num; linarith) (by norm_num; linarith))]; ring
  set A3 := T a1 with eA3
  -- the cells of b
  have b1lo : 135/64 ≤ b - 1 := by linarith
  have b1hi : b - 1 < 135/64 + 1/1024 := by linarith
  have cfb := cell_frame (q := b) (by linarith)
  have bB := base_ge (q := b) (by linarith) fus_n135_64.1 b1lo
  have bB' := base_le (q := b) (by linarith)
  have kB := hmax_base_ge (q := b) (w := 135/64) (k := 10) (by linarith) fus_n135_64.1 b1lo
    (by norm_num; linarith) ⟨2160, by norm_num⟩ (by have := fus_n135_64.2; omega)
  have gB := gap_le kB
  norm_num at gB
  set tb := T b with etb
  set cb := 2*b-1-tb with ecb
  have Tcb : T cb = 2*cb - 143/64 := by
    rw [T_cell (iv_one (n := 3) (by norm_num; linarith) (by norm_num; linarith))]; ring
  set B2 := T cb with eB2
  set x := ((2*cb-1-B2) + A3 + 1)/2 with ex
  set Q := (x + tb + 1)/2 with eQ
  have q1lo : 135/64 ≤ Q - 1 := by linarith
  have q1hi : Q - 1 < 17/8 := by linarith
  have bQ := base_ge (q := Q) (by linarith) fus_n135_64.1 q1lo
  have bQ' := base_le (q := Q) (by linarith)
  have kQ := hmax_ge_17 (base_spec (show (1:ℚ) ≤ Q by linarith)).1 bQ (by linarith)
  have gQ := gap_le kQ
  norm_num at gQ
  have zQ : Z (base Q) ≤ min x tb := by
    apply le_min <;> dsimp only [Z] <;> linarith
  have key := sw_core (M := P) (a1' := ((2*a1-1-A3) + B2 + 1)/2)
    (C := ((2*a-1-a1) + (((2*a1-1-A3) + B2 + 1)/2) + 1)/2) (ih_split ih) row.split
    ea1 eA3 etb ecb eB2 ex eQ rfl rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by linarith) zQ
  exact paired_of_gap row (by linarith) key

/-! ## Strip at base 2 (plain medial move, `SW_1`) -/

theorem strip_2 {P a b : ℚ} {n : ℕ} (row : PairedHigh P 2 a b n) (ih : HeightIHFromOne P)
    (alo : 33/16 - 1/256 ≤ a) (ahi : a < 33/16) : False := by
  have gv : gapOf (2 : ℚ) ≤ 1/1024 := by
    have := gap_le fus_two.2; norm_num at this; exact this
  have wb := window_bounds row
  have hP : 2 + 1 ≤ P := (Band.band_bounds row (by norm_num)).2.1
  have sv := row.split.value
  have Ta : T a = 2*a - 17/8 := by
    rw [T_cell (iv_one (n := 0) (by norm_num; linarith) (by norm_num; linarith))]; ring
  have b1lo : 31/16 ≤ b - 1 := by linarith
  have b1hi : b - 1 < 31/16 + 1/128 := by linarith
  have cfb := cell_frame (q := b) (by linarith)
  have bB := base_ge (q := b) (by linarith) fus_n31_16.1 b1lo
  have bB' := base_le (q := b) (by linarith)
  have kB := hmax_base_ge (q := b) (w := 31/16) (k := 7) (by linarith) fus_n31_16.1 b1lo
    (by norm_num; linarith) ⟨248, by norm_num⟩ (by have := fus_n31_16.2; omega)
  have gB := gap_le kB
  norm_num at gB
  set Q := (T a + T b + 1)/2 with eQ
  have q1lo : 251/128 ≤ Q - 1 := by linarith
  have q1hi : Q - 1 < 2 := by linarith
  have bQ := base_ge (q := Q) (by linarith) fus_n251_128.1 q1lo
  have bQ' := base_le (q := Q) (by linarith)
  have kQ := hmax_ge_2 (base_spec (show (1:ℚ) ≤ Q by linarith)).1 bQ (by linarith)
  have gQ := gap_le kQ
  norm_num at gQ
  have zQ : Z (base Q) ≤ min (T a) (T b) := by
    apply le_min <;> dsimp only [Z] <;> linarith
  have key := sw1_core (M := P) (C := ((2*a-1-T a) + (2*b-1-T b) + 1)/2) (ih_split ih) row.split
    eQ rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by linarith) zQ
  exact paired_of_gap row (by linarith) key

/-! ## BaseBand -/

/-- The three strips. -/
def InStrip (v a : ℚ) : Prop :=
  (v = 2 ∧ 33/16 - 1/256 ≤ a ∧ a < 33/16) ∨ (v = 33/16 ∧ 67/32 - 1/1024 ≤ a ∧ a < 67/32) ∨
    (v = 17/8 ∧ 137/64 - 1/2048 ≤ a ∧ a < 137/64)

/-- **Strip rows: proved.** No paired HIGH row at a special base with `a` in its strip. -/
theorem stripRows_proved : ∀ P v a b n, PairedHigh P v a b n → InStrip v a →
    HeightIHFromOne P → False := by
  intro P v a b n row hs ih
  rcases hs with ⟨rfl, lo, hi⟩ | ⟨rfl, lo, hi⟩ | ⟨rfl, lo, hi⟩
  · exact strip_2 row ih lo hi
  · exact strip_33_16 row ih lo hi
  · exact strip_17_8 row ih lo hi

/-- Named premise of `baseBand_of_screens`: base 2 outside its strip. -/
def Base2OffStrip : Prop := ∀ P a b n, PairedHigh P 2 a b n →
  ¬ (33/16 - 1/256 ≤ a ∧ a < 33/16) → HeightIHFromOne P → False

/-- Named premise of `baseBand_of_screens`: bases 33/16 and 17/8 outside their strips. -/
def ScreensOffStrip : Prop := ∀ P v a b n, PairedHigh P v a b n → (v = 33/16 ∨ v = 17/8) →
  ¬ InStrip v a → HeightIHFromOne P → False

theorem baseBand_of_screens (b2 : Base2OffStrip) (scr : ScreensOffStrip) : Band.BaseBand := by
  intro P v a b n row hv ih
  by_cases hs : InStrip v a
  · exact stripRows_proved P v a b n row hs ih
  rcases hv with rfl | rfl | rfl
  · exact b2 P a b n row (fun h => hs (Or.inl ⟨rfl, h⟩)) ih
  · exact scr P _ a b n row (Or.inl rfl) hs ih
  · exact scr P _ a b n row (Or.inr rfl) hs ih

/-- **7.1 below 13/4** with BaseBand replaced by its two off-strip premises. -/
theorem conj_below_13_4_sw (leaf : Band.StarLeafBand) (res : MD.LowRowsResidual)
    (b2 : Base2OffStrip) (scr : ScreensOffStrip) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  MD.conj_below_13_4_md leaf res (baseBand_of_screens b2 scr) iv hq hlt

end SW

#print axioms SW.cell_frame
#print axioms SW.hmax_base_ge
#print axioms SW.sw_core
#print axioms SW.sw1_core
#print axioms SW.paired_of_gap
#print axioms SW.hmax_ge_33
#print axioms SW.hmax_ge_17
#print axioms SW.hmax_ge_2
#print axioms SW.strip_33_16
#print axioms SW.strip_17_8
#print axioms SW.strip_2
#print axioms SW.stripRows_proved
#print axioms SW.baseBand_of_screens
#print axioms SW.conj_below_13_4_sw
end
end FusibleNumber.TheoremC.HeightBridge
