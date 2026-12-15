module

public import Fusible.Band

@[expose] public section

/-! # Lemma MD (medial descent), 

Lemma MD: if every fusible `t < M` is Good with
HighFromOne, and `u = a ~ b` with `17/8 ≤ a ≤ b < 3`, `b < M` and `m2 = T a ~ T b < M`, then
`h u ≥ max (h a) (h b) + 2`. Regrouping `u = (c a ~ c b) ~ (T a ~ T b)` (medial identity); the image
split of `m2` is HIGH by arithmetic (`base m2 < 2`, `= 2`, `> 2`); the only HIGH call is at `m2 < M`.

Then `LowRowsBand` splits into `LowRowsMD` (`a ≥ 17/8`, proved) and `LowRowsResidual`
(`a < 17/8`, which forces base `v < 33/16`), and `conj_below_13_4` is restated with the residual. -/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace MD

theorem run_end_le {v L : ℚ} (hv : IsFusible v) (hl : Limit L) (h : v < L) : Z v ≤ L := by
  by_contra! hz
  exact FusibleNumber.Theorem6.run_has_no_limit hv hl h hz

abbrev fixedPart (a : ℚ) := Splits.sj (base a) (idx a + 1)

/-- Medial.lean's private `frame`: `a = c(a) ~ T(a)` with `c(a)` in `[1,2)`. -/
theorem frame {a : ℚ} (a2 : 2 ≤ a) (a3 : a < 3) :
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
  have zv2 := run_end_le bs.1 Band.two_limit' b2
  have eqc' : fixedPart a = v+2*gapOf v-H := eqc
  dsimp only [S] at lo hi
  refine ⟨(Splits.sj_fus bs.1 _).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [eqc', gapOf_pos v]
  · linarith
  all_goals rw [tr]; linarith [eqc', gapOf_pos v]

/-- Step 2 of MD: `T a ≥ base a + 1 - m(base a) ≥ 9/8 + 1 - 1/16`. -/
theorem image_ge {a : ℚ} (ha : 17/8 ≤ a) (a3 : a < 3) : 33/16 ≤ T a := by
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
    obtain ⟨l, r, i, j, hl, hr, _, e, hh⟩ := fusH_inv t (by linarith : base a ≠ 0)
    have hl' := FusibleNumber.low_height hl (by omega)
    have hr' := FusibleNumber.low_height hr (by omega)
    linarith
  have gg : gapOf (base a) ≤ 1/16 :=
    (FusibleNumber.Theorem6.bit_le (show 4 ≤ hmax (base a)+1 by omega)).trans_eq (by norm_num)
  have hh := Splits.div_pow_le (A := gapOf (base a)) (gapOf_pos _).le (Nat.zero_le (idx a))
  simp at hh
  linarith

/-- `h(2) ≥ 4`: `3/2 = 1 ~ 1`, `2 = 3/2 ~ 3/2`, `h(1) = 2`. -/
theorem hmax_two_ge : 4 ≤ hmax (2 : ℚ) := by
  have h1 := R2.hmax_one_eq
  have f32 := Splits.fuse_lb R2.one_fus R2.one_fus (by norm_num) (show (3/2 : ℚ) = (1+1+1)/2 by norm_num)
  have f2 := Splits.fuse_lb f32.1 f32.1 (by norm_num) (show (2 : ℚ) = (3/2+3/2+1)/2 by norm_num)
  omega

/-- Step 4, base 2: `Z 2 ≤ 2 + 1/16`. -/
theorem z_two : Z (2 : ℚ) ≤ 33/16 := by
  have h := hmax_two_ge
  have g : gapOf (2 : ℚ) ≤ 1/32 :=
    (FusibleNumber.Theorem6.bit_le (show 5 ≤ hmax (2 : ℚ)+1 by omega)).trans_eq (by norm_num)
  dsimp only [Z]; linarith

/-- Step 4, base above 2: `x - 2 ≥ 2^-h(x) = 2 m(x)` (2 is on the grid of `x`), so `Z x ≤ 2x - 2`. -/
theorem z_le_of_gt_two {x : ℚ} (hx : IsFusible x) (h : 2 < x) : Z x ≤ 2*x - 2 := by
  have g1 := Splits.gridF hx (le_refl (hmax x))
  have g2 : EnxLimit.Grid (2 : ℚ) (hmax x) := ⟨2 * 2^(hmax x), by push_cast; field_simp⟩
  have st := gStep g2 g1 h
  have e := Splits.two_gap x
  dsimp only [Z]; linarith

/-- **Lemma MD, core.** IH below a bound `M` (Good and HighFromOne), `u = a ~ b`, `17/8 ≤ a ≤ b < 3`,
`b < M` and the image parent `T a ~ T b < M`. Then `h u ≥ max (h a) (h b) + 2`. -/
theorem md_core {M u a b : ℚ} (ih : ∀ t, IsFusible t → t < M → Good t ∧ HighFromOne t)
    (s : Split u a b) (ab : a ≤ b) (ha : 17/8 ≤ a) (hb : b < 3) (bM : b < M)
    (qM : (T a + T b + 1)/2 < M) : max (hmax a) (hmax b) + 2 ≤ hmax u := by
  have a3 := ab.trans_lt hb
  have aM := ab.trans_lt bM
  have af := (ih a s.left aM).1 _ _ _ (strip_spec (by linarith : (1:ℚ) ≤ a))
  have bf := (ih b s.right bM).1 _ _ _ (strip_spec (by linarith : (1:ℚ) ≤ b))
  change IsFusible (T a) ∧ hmax a = hmax (T a)+1 at af
  change IsFusible (T b) ∧ hmax b = hmax (T b)+1 at bf
  obtain ⟨ca, ca1, ca2, da, da1, _, _, ae⟩ := frame (by linarith) a3
  obtain ⟨cb, cb1, cb2, db, db1, _, _, be⟩ := frame (by linarith) hb
  have la := image_ge ha a3
  have lb := image_ge (ha.trans ab) hb
  have ta := T_lt (by linarith : (1:ℚ) ≤ a)
  have tb := T_lt (by linarith : (1:ℚ) ≤ b)
  let C := (fixedPart a + fixedPart b + 1)/2
  let Q := (T a + T b + 1)/2
  have legal : |T a - T b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have sq : Split Q (T a) (T b) := ⟨af.1, bf.1, legal, rfl⟩
  have qf : IsFusible Q := IsFusible.fuse _ _ af.1 bf.1 legal
  have cf : IsFusible C := IsFusible.fuse _ _ ca cb (by rw [abs_lt]; constructor <;> linarith)
  have outer : |Q - C| < 1 := by rw [abs_lt]; dsimp only [Q, C]; constructor <;> linarith
  -- medial identity: u = m2 ~ m1
  have eq : u = (Q + C + 1)/2 := by dsimp only [Q, C]; linarith [s.value]
  have hu := (Splits.fuse_lb qf cf outer eq).2.1
  have hq : hmax (T a)+1 ≤ hmax Q ∧ hmax (T b)+1 ≤ hmax Q := (Splits.fuse_lb af.1 bf.1 legal rfl).2
  have q2 : 2 ≤ Q := by dsimp only [Q]; linarith
  have q1 : (1:ℚ) ≤ Q := by linarith
  have iv := strip_spec q1
  have bs := base_spec q1
  have bv : 1 ≤ base Q := bs.2.2 1 R2.one_fus (by linarith)
  have smaller := (ih Q qf qM).2 _ _ _ bv iv
  -- the image split is HIGH, by arithmetic only
  have bq : base Q ≤ Q - 1 := bs.2.1
  have zhigh : ∀ x, x = T a ∨ x = T b → Z (base Q) ≤ x := by
    intro x hx
    have x33 : 33/16 ≤ x := by rcases hx with rfl | rfl <;> assumption
    have x2 : 2*Q - 4 < x := by rcases hx with rfl | rfl <;> dsimp only [Q] <;> linarith
    rcases lt_trichotomy (base Q) 2 with h | h | h
    · linarith [run_end_le bs.1 Band.two_limit' h]
    · rw [h]; linarith [z_two]
    · linarith [z_le_of_gt_two bs.1 h]
  have notAtt : max (hmax (T a)) (hmax (T b)) + 1 ≠ hmax Q := by
    rcases le_total (T a) (T b) with h | h
    · exact smaller _ _ sq h (zhigh _ (Or.inl rfl))
    · have := smaller _ _ sq.swap h (zhigh _ (Or.inr rfl))
      rwa [max_comm] at this
  have ea := af.2
  have eb := bf.2
  omega

/-- **Lemma MD**: under `HeightIH u`, a split `u = a ~ b` with `17/8 ≤ a ≤ b < 3`
does not attain; in fact `h u ≥ max (h a) (h b) + 2`. -/
theorem medial_descent {u a b : ℚ} (ih : HeightIH u) (s : Split u a b) (ab : a ≤ b)
    (ha : 17/8 ≤ a) (hb : b < 3) : max (hmax a) (hmax b) + 2 ≤ hmax u := by
  have val := s.value
  have vl := abs_lt.mp s.valid
  have ta := T_lt (by linarith : (1:ℚ) ≤ a)
  have tb := T_lt (by linarith : (1:ℚ) ≤ b)
  exact md_core (M := u)
    (fun t ht tl => ⟨(ih t ht tl).1, fun v y n v1 iv => (ih t ht tl).2.1 v y n (by linarith) iv⟩)
    s ab ha hb (by linarith) (by linarith)

theorem medial_descent_not_attaining {u a b : ℚ} (ih : HeightIH u) (s : Split u a b) (ab : a ≤ b)
    (ha : 17/8 ≤ a) (hb : b < 3) : max (hmax a) (hmax b) + 1 ≠ hmax u := by
  have := medial_descent ih s ab ha hb
  omega

/-- MD on a paired row: no paired HIGH row with `17/8 ≤ a`, `b < 3`, `b < P` (any base). -/
theorem paired_md {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (ih : HeightIHFromOne P)
    (ha : 17/8 ≤ a) (hb : b < 3) (bP : b < P) : False := by
  have s := row.split
  have ab := row.ordered
  have aP := ab.trans_lt bP
  have af := (ih a s.left aP).1 _ _ _ (strip_spec (by linarith : (1:ℚ) ≤ a))
  have bf := (ih b s.right bP).1 _ _ _ (strip_spec (by linarith : (1:ℚ) ≤ b))
  change IsFusible (T a) ∧ hmax a = hmax (T a)+1 at af
  change IsFusible (T b) ∧ hmax b = hmax (T b)+1 at bf
  have hP : hmax (S P) = hmax P+1 := hmax_succ row.pred.1
  have hB := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have near {t : ℚ} (ht : IsFusible t) (h1 : 1 ≤ t) (htT : IsFusible (T t))
      (h : hmax t ≤ hmax P) (hT : hmax (T t) ≤ hmax P) : 2*gapOf P ≤ t-T t := by
    rw [Splits.two_gap]
    linarith [gStep (Splits.gridF htT hT) (Splits.gridF ht h) (T_lt h1)]
  have ga := near s.left (by linarith) af.1 (by omega) (by have := af.2; omega)
  have gb := near s.right (by linarith) bf.1 (by omega) (by have := bf.2; omega)
  have qP : (T a + T b + 1)/2 < P := by
    have e : (a+b+1)/2 = P+gapOf P := s.value
    linarith [gapOf_pos P]
  have md := md_core (M := P) (fun t ht tl => ⟨(ih t ht tl).1, (ih t ht tl).2.1⟩) s ab ha hb bP qP
  -- S P is a successor, so the split attains
  have a0 : 0 < a := by linarith
  obtain ⟨h1, h2⟩ := hB
  have hp := SE1.hmax_pos s.left a0
  have gg := gFuse (Splits.gridF s.left (m := hmax (S P)-2) (by omega))
    (Splits.gridF s.right (m := hmax (S P)-2) (by omega))
  rw [s.value, show hmax (S P)-2+1=hmax (S P)-1 by omega] at gg
  exact RunLow32.not_succ_of_grid (q := hmax (S P)-1) (by omega) gg ⟨P, row.pred.1, rfl⟩

/-! ## Low rows on the band, split by MD -/

/-- Low rows with `a ≥ 17/8`: settled by MD. -/
def LowRowsMD : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 < v → v < 9/4 →
  v ≠ 33/16 → v ≠ 17/8 → 17/8 ≤ a → b < 3 → HeightIHFromOne P → False

/-- The residual low rows: `2 < a < 17/8` (`a > 2` is automatic); this forces the base `v < 33/16`. -/
def LowRowsResidual : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 < v → v < 33/16 →
  a < 17/8 → b < 3 → HeightIHFromOne P → False

theorem lowRowsMD_proved : LowRowsMD := by
  intro P v a b n row v2 v94 _ _ ha hb ih
  have bb := Band.band_bounds row v94
  exact paired_md row ih ha hb (by linarith [bb.2.1])

theorem lowRowsBand_of_residual (res : LowRowsResidual) : Band.LowRowsBand := by
  intro P v a b n row v2 v94 h33 h17 hb ih
  by_cases ha : 17/8 ≤ a
  · exact lowRowsMD_proved P v a b n row v2 v94 h33 h17 ha hb ih
  · have alt : a < 17/8 := lt_of_not_ge ha
    have vlt : v < 33/16 := by
      by_contra! hv
      have bb := Band.band_bounds row v94
      have val : (a+b+1)/2 = P + gapOf P := row.split.value
      linarith [bb.2.1, gapOf_pos P]
    exact res P v a b n row v2 vlt alt hb ih

/-- **7.1 below 13/4**, with the low rows reduced to the residual `a < 17/8`. -/
theorem conj_below_13_4_md (leaf : Band.StarLeafBand) (res : LowRowsResidual) (base : Band.BaseBand)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Band.conj_below_13_4 leaf (lowRowsBand_of_residual res) base iv hq hlt

end MD

#print axioms MD.hmax_two_ge
#print axioms MD.z_le_of_gt_two
#print axioms MD.md_core
#print axioms MD.medial_descent
#print axioms MD.medial_descent_not_attaining
#print axioms MD.paired_md
#print axioms MD.lowRowsMD_proved
#print axioms MD.lowRowsBand_of_residual
#print axioms MD.conj_below_13_4_md
end
end FusibleNumber.TheoremC.HeightBridge
