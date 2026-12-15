module

public import Fusible.Earlier

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

private theorem two_limit : Limit 2 := by
  convert FusibleNumber.Theorem6.add_one_limit R2.one_fus using 1 <;> norm_num

private theorem run_end_le {v L : ℚ} (hv : IsFusible v) (hl : Limit L) (h : v < L) : Z v ≤ L := by
  by_contra! hz
  exact FusibleNumber.Theorem6.run_has_no_limit hv hl h hz

private abbrev fixedPart (a : ℚ) := Splits.sj (base a) (idx a + 1)

private theorem frame {a : ℚ} (a2 : 2 ≤ a) (a3 : a < 3) :
    IsFusible (fixedPart a) ∧ 1 ≤ fixedPart a ∧ fixedPart a < 2 ∧
    0 < T a - fixedPart a ∧ T a - fixedPart a < 1 ∧
    base a+1-gapOf (base a)/2^idx a ≤ T a ∧ T a < base a+1 ∧
    (fixedPart a + T a + 1)/2 = a := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have b1 : 1 ≤ base a := bs.2.2 1 R2.one_fus (by linarith)
  have b2 : base a < 2 := by linarith [bs.2.1]
  have iv := strip_spec a1
  let v := base a
  let n := idx a
  let H := gapOf v / (2 : ℚ)^n
  have eqc : fixedPart a = Z v - H := by
    change Splits.sj v (n+1) = _
    rw [Splits.sj_c, show hmax v+(n+1)=hmax v+1+n by omega, Splits.pw_add]
    rfl
  have hH : 0 < H := div_pos (gapOf_pos v) (by positivity)
  have hHm : H ≤ gapOf v := by
    have h := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simpa [H] using h
  have lo : edge v (S v) n ≤ a := iv.2.2.2.2.1
  have hi : a < edge v (S v) (n+1) := iv.2.2.2.2.2
  rw [edges] at lo hi
  change S v+1-H ≤ a at lo
  change a < S v+1-gapOf v/2^(n+1) at hi
  have half : gapOf v/2^(n+1) = H/2 := by dsimp only [H]; rw [pow_succ]; ring
  rw [half] at hi
  have gc : gapOf v ≤ 1/8 := by
    have h3 : 2 ≤ hmax v := by
      by_contra! h
      have vf : IsFusible v := bs.1
      have hh := FusibleNumber.low_height (fusH_hmax vf) (by omega)
      linarith
    calc
      gapOf v ≤ FusibleNumber.Theorem6.bit 3 := FusibleNumber.Theorem6.bit_le (by omega)
      _ = 1/8 := by norm_num
  have tr : T a = 2*a-1-fixedPart a := by
    rw [T_eq iv, FusibleNumber.Theorem6.partner_eq, eqc]
    change 2*a-1-(Z v-1/2^(hmax v+1+n)) = _
    rw [Splits.pw_add]
    rfl
  have zv2 := run_end_le bs.1 two_limit b2
  have eqc' : fixedPart a = v+2*gapOf v-H := eqc
  dsimp only [S] at lo hi
  refine ⟨(Splits.sj_fus bs.1 _).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [eqc', gapOf_pos v]
  · linarith
  all_goals rw [tr]; linarith [eqc', gapOf_pos v]

private theorem attaining {q a b : ℚ} (s : Split q a b) (qs : IsSucc q) (a0 : 0 < a) :
    max (hmax a) (hmax b)+1 = hmax q := by
  obtain ⟨ha, hb⟩ := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have hp := SE1.hmax_pos s.left a0
  have hm : max (hmax a) (hmax b)+1 ≤ hmax q := by omega
  by_contra h
  have gg := gFuse (Splits.gridF s.left (m := hmax q-2) (by omega))
    (Splits.gridF s.right (m := hmax q-2) (by omega))
  rw [s.value, show hmax q-2+1=hmax q-1 by omega] at gg
  exact RunLow32.not_succ_of_grid (q := hmax q-1) (by omega) gg qs

/-- The medial parent is below P by two positive grid differences. The only
smaller star call is at that parent, with base at least 1. -/
theorem medial_lower {P v a b L : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (ih : HeightIHFromOne P)
    (a2 : 2 < a) (b3 : b < 3) (bP : b < P) (legal : |T a - T b| < 1)
    (lL : Limit L) (L0 : 3/2 ≤ L) (la : L ≤ T a) (lb : L ≤ T b) :
    L+1 ≤ (T a + T b + 1)/2 := by
  have s := row.split
  have aP := row.ordered.trans_lt bP
  have b2 := a2.trans_le row.ordered
  have a3 := row.ordered.trans_lt b3
  have af := (ih a s.left aP).1 _ _ _ (strip_spec (by linarith : 1 ≤ a))
  have bf := (ih b s.right bP).1 _ _ _ (strip_spec (by linarith : 1 ≤ b))
  change IsFusible (T a) ∧ hmax a = hmax (T a)+1 at af
  change IsFusible (T b) ∧ hmax b = hmax (T b)+1 at bf
  obtain ⟨ca, ca1, ca2, da, da1, _, _, ae⟩ := frame a2.le a3
  obtain ⟨cb, cb1, cb2, db, db1, _, _, be⟩ := frame b2.le b3
  let C := (fixedPart a + fixedPart b + 1)/2
  let Q := (T a + T b + 1)/2
  have cf : IsFusible C := IsFusible.fuse _ _ ca cb (by rw [abs_lt]; constructor <;> linarith)
  have qf : IsFusible Q := IsFusible.fuse _ _ af.1 bf.1 legal
  have outer : |Q-C| < 1 := by rw [abs_lt]; dsimp only [Q,C]; constructor <;> linarith
  have eq : (Q+C+1)/2 = S P := by dsimp only [Q,C]; linarith [s.value]
  have qs : IsSucc Q := by
    by_contra ns
    exact (R2.limit_fuse_ns qf (by dsimp only [Q]; linarith) ns cf outer)
      (eq.symm ▸ (show IsSucc (S P) from ⟨P,row.pred.1,rfl⟩))
  have hP : hmax (S P) = hmax P+1 := hmax_succ row.pred.1
  have hB := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have near {t : ℚ} (ht : IsFusible t) (h1 : 1 ≤ t) (htT : IsFusible (T t))
      (h : hmax t ≤ hmax P) (hT : hmax (T t) ≤ hmax P) : 2*gapOf P ≤ t-T t := by
    rw [Splits.two_gap]
    linarith [gStep (Splits.gridF htT hT) (Splits.gridF ht h) (T_lt h1)]
  have ga := near s.left (by linarith) af.1 (by omega) (by have := af.2; omega)
  have gb := near s.right (by linarith) bf.1 (by omega) (by have := bf.2; omega)
  have qP : Q < P := by
    dsimp only [Q]
    have e : (a+b+1)/2 = P+gapOf P := s.value
    linarith [gapOf_pos P]
  have q2 : 2 ≤ Q := by dsimp only [Q]; linarith
  have iv := strip_spec (show 1 ≤ Q by linarith)
  have bs := base_spec (show 1 ≤ Q by linarith)
  have bv : 1 ≤ base Q := bs.2.2 1 R2.one_fus (by linarith)
  have sq : Split Q (T a) (T b) := ⟨af.1,bf.1,legal,rfl⟩
  have smaller := (ih Q qf qP).2.1 _ _ _ bv iv
  have LZ : L < Z (base Q) := by
    by_contra! bad
    rcases le_total (T a) (T b) with ab | ba
    · exact smaller _ _ sq ab (bad.trans la) (attaining sq qs (by linarith))
    · exact smaller _ _ sq.swap ba (bad.trans lb) (attaining sq.swap qs (by linarith))
  have Lb : L ≤ base Q := by
    by_contra! h
    exact (not_le_of_gt LZ) (run_end_le bs.1 lL h)
  change L+1 ≤ Q
  linarith [bs.2.1]

private theorem high_image {a : ℚ} (ha : 17/8 ≤ a) (a3 : a < 3) : 2 < T a := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have uF : IsFusible (9/8 : ℚ) := by
    have h : IsFusible (1+gapOf 1) := (succ_eq R2.one_fus).1
    rw [R2.gapOf_one, show (1:ℚ)+1/8=9/8 by norm_num] at h
    exact h
  have u := bs.2.2 (9/8) uF (by linarith)
  have d := (frame (by linarith : 2 ≤ a) a3).2.2.2.2.2.1
  have h3 : 3 ≤ hmax (base a) := by
    by_contra! h
    have t := fusH_hmax bs.1
    have p : 0 < hmax (base a) := SE1.hmax_pos bs.1 (by linarith)
    obtain ⟨l, r, i, j, hl, hr, _, e, hh⟩ := fusH_inv t (by linarith : base a ≠ 0)
    have hl' := FusibleNumber.low_height hl (by omega)
    have hr' := FusibleNumber.low_height hr (by omega)
    linarith
  have gg : gapOf (base a) ≤ 1/16 := (FusibleNumber.Theorem6.bit_le (show 4 ≤ hmax (base a)+1 by omega)).trans_eq (by norm_num)
  have hh := Splits.div_pow_le (A := gapOf (base a)) (gapOf_pos _).le (Nat.zero_le (idx a))
  simp at hh
  linarith

/-- Theorem 2(2) at N=2: both images lie above the limit 2. -/
theorem double_upper_ge_17_8 {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (ih : HeightIHFromOne P)
    (ha : 17/8 ≤ a) (hb : b < 3) (bP : b < P) (u3 : S P < 3) : False := by
  have a3 := row.ordered.trans_lt hb
  have la := high_image ha a3
  have lb := high_image (ha.trans row.ordered) hb
  have ta := T_lt (by linarith : 1 ≤ a)
  have tb := T_lt (by linarith [row.ordered] : 1 ≤ b)
  have ta3 := ta.trans a3
  have tb3 := tb.trans hb
  have h := medial_lower row ih (by linarith) hb bP (by rw [abs_lt]; constructor <;> linarith)
    two_limit (by norm_num) la.le lb.le
  linarith [row.split.value]

private theorem mid_image {a : ℚ} (lo : 67/32 ≤ a) (hi : a < 17/8) : 63/32 ≤ T a ∧ T a < 2 := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have b1 : 1 ≤ base a := bs.2.2 1 R2.one_fus (by linarith)
  have b_eq : base a = 1 := by
    rcases b1.lt_or_eq with h | h
    · exfalso
      apply (succ_eq R2.one_fus).2 _ bs.1
      refine ⟨h, ?_⟩
      change base a < 1+gapOf 1
      rw [R2.gapOf_one]
      linarith [bs.2.1]
    · exact h.symm
  have iv := strip_spec a1
  rw [b_eq] at iv
  have ni : 2 ≤ idx a := by
    by_contra! h
    have hle := (FusibleNumber.Theorem6.edge_strict 1).monotone (show idx a+1 ≤ 2 by omega)
    have e : FusibleNumber.Theorem6.edge 1 2 = 67/32 := by
      unfold FusibleNumber.Theorem6.edge FusibleNumber.Theorem6.S
      rw [R2.gapOf_one]; norm_num
    rw [e] at hle
    have ahi' : a < edge 1 (S 1) (idx a+1) := iv.2.2.2.2.2
    rw [edges] at ahi'
    have ahi : a < FusibleNumber.Theorem6.edge 1 (idx a+1) := ahi'
    linarith
  obtain ⟨_, _, _, _, _, lower, upper, _⟩ := frame (by linarith : 2 ≤ a) (by linarith : a < 3)
  rw [b_eq, R2.gapOf_one] at lower
  rw [b_eq] at upper
  have h := Splits.div_pow_le (A := (1:ℚ)/8) (by norm_num) ni
  norm_num at h
  constructor <;> linarith

private theorem sixty_three_limit : Limit (63/32) := by
  have v : FusibleNumber.Theorem6.Valid [5] := by
    norm_num [FusibleNumber.Theorem6.Valid, FusibleNumber.Theorem6.Digits, FusibleNumber.Theorem6.Ordered]
  have lim := (FusibleNumber.Theorem6.repaired_theorem6.1 _ v).2.mpr (by decide)
  convert lim using 1 <;> norm_num [FusibleNumber.Theorem6.Point, FusibleNumber.Theorem6.value]

/-- Theorem 2(3) at N=2: in the same base only the common lower image bound is used. -/
theorem double_upper_ge_67_32 {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (ih : HeightIHFromOne P)
    (ha : 67/32 ≤ a) (hb : b < 3) (bP : b < P) (u3 : S P < 3) : False := by
  by_cases a_hi : 17/8 ≤ a
  · exact double_upper_ge_17_8 row ih a_hi hb bP u3
  obtain ⟨la, ta2⟩ := mid_image ha (lt_of_not_ge a_hi)
  have lb : 63/32 ≤ T b := by
    by_cases h : 17/8 ≤ b
    · linarith [high_image h hb]
    · exact (mid_image (ha.trans row.ordered) (lt_of_not_ge h)).1
  have tbhi : T b < 3-3/32 := by
    have tb := T_lt (by linarith [row.ordered] : 1 ≤ b)
    linarith [row.split.value]
  have h := medial_lower row ih (by linarith) hb bP (by rw [abs_lt]; constructor <;> linarith)
    sixty_three_limit (by norm_num) la lb
  linarith

/-- The remaining double-upper rows after Theorem 2(2)–(3) and the boundary. -/
def DoubleUpperRemaining : Prop := ∀ P v a b n, PairedHigh P v a b n → 25/16 ≤ v → v < 2 →
  2 < a → a < 67/32 → b < 3 → b ≠ 23/8 → b < P → HeightIHFromOne P → False

theorem conj_below_3_final (star : StrictStarLowRows) (mixed : MixedDigitsRows) (upper : DoubleUpperRemaining)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 := by
  apply conj_below_3_reduced star mixed _ iv hq hlt
  intro P v a b n row vl v2 a2 b3 be bP ih
  by_cases ha : a < 67/32
  · exact upper P v a b n row vl v2 a2 ha b3 be bP ih
  · apply double_upper_ge_67_32 row ih (le_of_not_gt ha) b3 bP
    have s2 : S v ≤ 2 := by
      by_contra! h
      exact (succ_eq row.window.1).2 2 two_limit.1 ⟨v2, h⟩
    have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
    rw [edges] at hi
    linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]

/-- Catalog form: the numerator expression is the partner in the given window. -/
theorem conj_below_3_catalog (star : StrictStarLowRows) (mixed : MixedDigitsRows) (upper : DoubleUpperRemaining)
    {x y q : ℚ} {n : ℕ} (hx : IsFusible x) (hy : IsFusible y) (xy : x < y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (hq : IsFusible q) (hlt : q < 3)
    (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q - 1 - x - (2 - 1/2^n)*(y-x)) :=
  (conj_below_3_final star mixed upper ⟨hx, hy, xy, gap, iv⟩ hq hlt).1

#print axioms double_upper_ge_17_8
#print axioms double_upper_ge_67_32
#print axioms conj_below_3_final
#print axioms conj_below_3_catalog
end
end FusibleNumber.TheoremC.HeightBridge
