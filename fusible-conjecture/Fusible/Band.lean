module

public import Fusible.WDL
public import Fusible.StarFinal

@[expose] public section

/-! # The band [3, 13/4) 

1. `transport_ih`, `transport_table_ih`: LevelTwo's `transport` (LevelTwo.lean) at every level N,
   with the hypothesis `Z W + 1 < 21/8` replaced by `IH (Z W + 1)` (only the table form uses it;
   the walk itself needs only `N - 1 ≤ W`, `Z W < N`). The old lemmas are unchanged.
2. `joint_band`: 7.1 with heights below 3 (proved, `below3_inv`) plus `BandRows δ` gives the same
   invariant below `3 + δ`; `conj_band_of_rows`.
3. `BandRows (1/4)` from three premises: `StrictStarBand` (non-B bases, a < 3 ≤ b),
   `LowRowsBand` (non-B bases, b < 3), `BaseBand` (v ∈ {2, 33/16, 17/8}).
4. `StrictStarBand` from `StarLeafBand` (strict Def lead at the level-three leaves), and
   `StarLeafBand` from `StarDomBand` (strict lead on the full words) via `WDL.wdl` at N = 3. -/

namespace FusibleNumber.Theorem6
open TheoremC GapA2 Cell EnxLimit Splits
noncomputable section
namespace BandT

theorem step_limit_forward_ih {P q r : ℚ} (ih : IH P) (step : Interior q r) (hq : q < P)
    (h : Limit q) : Limit r := by
  have rf := (step.forward ih hq h.1).1
  cases step with
  | @step v q n hv vp hlo hhi =>
    refine ⟨rf,lim_of_leftLim rf ?_⟩
    intro ε hε
    obtain ⟨t,tf,tl,th⟩ := leftLim_of_lim h.1 h.2.1 h.2.2
      (min (ε/2) ((q : ℝ) - (edge v n : ℝ))) (lt_min (by positivity) (by exact_mod_cast sub_pos.mpr hlo))
    have tl' : (edge v n : ℝ) < t := by linarith [min_le_right (ε/2) ((q:ℝ)-(edge v n:ℝ))]
    have lt : t < q := by exact_mod_cast th
    have iv := iv_of_edges hv (by exact_mod_cast tl'.le) (lt.trans hhi)
    have eq : (partner v (S v) t n : ℝ) = 2*(t:ℝ)-1-((Z v - bit (hmax v + 1 + n) : ℚ):ℝ) := by
      exact_mod_cast (show partner v (S v) t n = _ by rw [partner_eq])
    have eq' : (partner v (S v) q n : ℝ) = 2*(q:ℝ)-1-((Z v - bit (hmax v + 1 + n) : ℚ):ℝ) := by
      exact_mod_cast (show partner v (S v) q n = _ by rw [partner_eq])
    exact ⟨_,(ih t tf (lt.trans hq) _ _ _ iv).1,by linarith [min_le_left (ε/2) ((q:ℝ)-(edge v n:ℝ))],by linarith⟩

theorem walk_limit_forward_ih {P q r : ℚ} {k : ℕ} (ih : IH P) (w : Walk k q r) (qhi : q < P)
    (h : Limit q) : Limit r := by
  induction w with
  | refl => exact h
  | snoc w st ihw => exact step_limit_forward_ih ih st (w.forward ih qhi h.1).2.2 (ihw qhi h)

/-- `walk_iff` (LevelTwo.lean) under `IH P` for any source below `P`. -/
theorem walk_iff_ih {P q u : ℚ} {k : ℕ} (ih : IH P) (w : Walk k q u) (hi : q < P) :
    (IsFusible q ↔ IsFusible u) ∧ (Limit q ↔ Limit u) :=
  ⟨⟨fun h => (w.forward ih hi h).1,w.inverse⟩,⟨walk_limit_forward_ih ih w hi,w.inverse_limit⟩⟩

theorem grid_nat (N k : ℕ) : Grid (N : ℚ) k := ⟨(N : ℤ) * 2^k, by push_cast; field_simp⟩

/-- LevelTwo's `transport` at level `N`: the run of `W` with `N - 1 ≤ W`, `Z W < N`. -/
theorem transport_ih {N : ℕ} {W : ℚ} (hW : Limit W) (lo : (N : ℚ) - 1 ≤ W) (up : Z W < N)
    {p : ℕ} {r : Word} (ord : Ordered (p::r)) (fine : hmax W < p) :
    let q := Z W+1-value (p::r)
    let s := p-hmax W
    let u := survivor s r
    (u = [] → Limit q) ∧ (u ≠ [] → Valid u ∧ value u < bit (hmax W) ∧ Walk s q (W+1-value u)) := by
  let D := hmax W
  let s := p-D
  let q := Z W+1-value (p::r)
  have ZD : Z W = W+bit D := by unfold Z; rw [Cell.two_gapOf]
  have gZ : Grid (Z W) D := by
    rw [ZD]
    exact gAdd (Splits.gridF hW.1 (le_refl _)) (gPow _ _ le_rfl)
  have zg : Grid ((N : ℚ)-Z W) D := gSub (grid_nat N D) gZ
  have zz : (N : ℚ) - 1 < Z W := by rw [ZD]; linarith [bit_pos D]
  obtain ⟨pr,opr,prv,prange⟩ := digits_of_grid D 0 ((N : ℚ)-Z W) (by simpa using zg) (by linarith)
    (by rw [show bit 0=(1:ℚ) by norm_num]; linarith)
  have last : endBit pr = D := by
    have prne : pr ≠ [] := by intro hn; subst pr; simp at prv; linarith
    have lle := (prange _ (endBit_mem prne)).2
    by_contra! hn
    have f : Grid (value pr) (D-1) := value_grid (fun i hi => by have := endBit_bound opr i hi; omega)
    obtain ⟨k,hk,hg⟩ := limit_grid W hW.1 (leftLim_of_lim hW.1 hW.2.1 hW.2.2)
    have near : Grid (bit D) (D-1) := by
      convert gSub (gSub (grid_nat N (D-1)) f) (gUp hg (show k ≤ D-1 by dsimp [D]; omega)) using 1
      linarith
    have lb := gStep (u := (0:ℚ)) ⟨0,by simp⟩ near (bit_pos D)
    have lt : bit D < bit (D-1) := bit_lt (by omega)
    linarith
  have comb : Digits (pr ++ p::r) := by
    refine ⟨List.pairwise_append.mpr ⟨opr,ord,?_⟩,?_⟩
    · intro i hi j hj
      have ile := (prange i hi).2
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have := (List.pairwise_cons.mp ord).1 j hj; omega
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact (prange i hi).1
      · rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := (List.pairwise_cons.mp ord).1 i hi; omega
  let cut : Cut N (pr ++ p::r) := {
    W, pre := pr, tail := p::r, runStart := hW, lower := lo,
    upper := up, split := rfl, prefixValue := prv,
    prefixGrid := fun i hi => by simpa using (prange i hi).2,
    last := last,
    tailFine := by
      intro i hi; rcases List.mem_cons.mp hi with rfl | hi
      · exact fine
      · exact fine.trans ((List.pairwise_cons.mp ord).1 _ hi),
    tailNonempty := by simp }
  have ep : Point N (pr ++ p::r) = q := by unfold Point q; rw [value_append,prv]; ring
  change (survivor s r = [] → Limit q) ∧ (_ → _)
  constructor
  · intro hu
    have hs : r.length ≤ s := by have := congrArg List.length hu; simp [survivor] at this; omega
    by_cases er : r = []
    · have f := (one_bit_on_run hW.1 (show hmax W ≤ p by omega)).1
      have l := add_one_limit f
      simpa [q,er,add_sub_right_comm] using l
    · obtain ⟨y,walk,_,lim⟩ := block_stops cut rfl ord er hs
      exact ep ▸ walk.inverse_limit lim
  · intro hu
    have hs : s < r.length := by have := List.length_pos_iff.mpr hu; simp [survivor] at this; omega
    have walk := block_exits cut rfl ord hs
    change Walk s (Point N (pr ++ p::r)) (W+1-value (survivor s r)) at walk
    have os := ordered_survivor ord (show s ≤ p by dsimp [s]; omega)
    have fi : ∀ i ∈ survivor s r, D < i := by
      intro i hi
      have h := os.2 i hi
      have e : p-s=D := by dsimp [s,D]; omega
      rwa [e] at h
    have oo := (List.pairwise_cons.mp os.1).2
    rw [ep] at walk
    exact ⟨⟨⟨oo,fun i hi => by have := fi i hi; omega⟩,hu⟩,value_lt oo fi,walk⟩

/-- LevelTwo's `transport_table` at level `N`, with `IH (Z W + 1)` in place of `Z W + 1 < 21/8`. -/
theorem transport_table_ih {N : ℕ} {W : ℚ} (hW : Limit W) (lo : (N : ℚ) - 1 ≤ W) (up : Z W < N)
    (ih : IH (Z W+1))
    {p : ℕ} {r : Word} (ord : Ordered (p::r)) (fine : hmax W < p) (next : Word → Option Word)
    (test : ∀ u, Valid u → value u < bit (hmax W) →
      (IsFusible (W+1-value u) ↔ leafPass 2 (next u)) ∧
      (Limit (W+1-value u) ↔ leafPass 1 (next u))) :
    let u := survivor (p-hmax W) r
    let q := Z W+1-value (p::r)
    let out := if u.isEmpty then none else next u
    (IsFusible q ↔ leafPass 2 out) ∧ (Limit q ↔ leafPass 1 out) := by
  let u := survivor (p-hmax W) r
  let q := Z W+1-value (p::r)
  have h := transport_ih hW lo up ord fine
  change (u = [] → Limit q) ∧ (u ≠ [] → _) at h
  change (IsFusible q ↔ leafPass 2 (if u.isEmpty then none else next u)) ∧
    (Limit q ↔ leafPass 1 (if u.isEmpty then none else next u))
  by_cases hu : u = []
  · have hl := h.1 hu
    rw [show u.isEmpty=true by simp [hu],if_pos rfl]
    exact ⟨⟨fun _ => trivial,fun _ => hl.1⟩,⟨fun _ => trivial,fun _ => hl⟩⟩
  · have ⟨vu,uv,walk⟩ := h.2 hu
    have iff := walk_iff_ih ih walk (by
      change q < _; unfold q; linarith [value_pos (show p::r ≠ [] by simp)])
    have tbl := test u vu uv
    rw [show u.isEmpty=false by simpa using hu]
    exact ⟨iff.1.trans tbl.1,iff.2.trans tbl.2⟩

end BandT

#print axioms BandT.walk_iff_ih
#print axioms BandT.transport_ih
#print axioms BandT.transport_table_ih
end
end FusibleNumber.Theorem6

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value Dom Def startBit level_one_all)
noncomputable section
namespace Band

theorem two_limit' : Limit 2 := by
  convert FusibleNumber.Theorem6.add_one_limit (FusibleNumber.Theorem6.integer_fusible 1) using 1 <;> norm_num

theorem three_limit : Limit 3 := by
  convert FusibleNumber.Theorem6.add_one_limit (FusibleNumber.Theorem6.integer_fusible 2) using 1 <;> norm_num

theorem five_quarters : IsFusible (5/4 : ℚ) := by
  have w : FusibleNumber.Theorem6.Valid [1,2] := by
    norm_num [FusibleNumber.Theorem6.Valid, FusibleNumber.Theorem6.Digits, FusibleNumber.Theorem6.Ordered] <;> simp
  have f := (FusibleNumber.Theorem6.repaired_theorem6.1 _ w).1.mpr (by decide)
  convert f using 1 <;> norm_num [FusibleNumber.Theorem6.Point, FusibleNumber.Theorem6.value]

theorem nine_quarters : IsFusible (9/4 : ℚ) := by
  convert (FusibleNumber.Theorem6.add_one_limit five_quarters).1 using 1 <;> norm_num

/-- LowRows' private `high_at_of_ge_two`. -/
theorem high_at_of_ge_two' {q : ℚ} (q2 : 2 ≤ q) (high : HighFromOne q) : HighAt q := by
  intro v y n vp iv
  have v1 : 1 ≤ v := by
    by_contra! h
    have y1 : y ≤ 1 := by
      by_contra! hy
      exact iv.2.2.2.1 1 R2.one_fus ⟨h, hy⟩
    have hi := iv.2.2.2.2.2
    linarith [div_pos (sub_pos.mpr iv.2.2.1) (show (0 : ℚ) < 2^(n+1) by positivity)]
  exact high v y n v1 iv

/-- LowRows' private `below_ceiling`. -/
theorem below_ceiling' {v P a b : ℚ} {n : ℕ} (hP : IsFusible P)
    (iv : InIv v (S v) (S P) n) (s : Split (S P) a b) (ha : Z v ≤ a) (hb : Z v ≤ b) :
    a < P ∧ b < P := by
  have hi : S P < edge v (S v) (n+1) := iv.2.2.2.2.2
  rw [edges] at hi
  have hp : v+1 ≤ P := by
    apply FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit iv.1) hP
    have lo : edge v (S v) n ≤ S P := iv.2.2.2.2.1
    rw [edges] at lo
    have h := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at h
    dsimp only [S] at lo
    linarith
  dsimp only [S, Z] at hi ha hb
  have he : (a+b+1)/2 = P + gapOf P := s.value
  constructor <;> linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]

/-- The double-upper rows (Medial.lean assembly, as a named statement). -/
theorem doubleUpperRows_proved : DoubleUpperRows := by
  intro P v a b n row vl v2 a2 b3 be bP ih
  by_cases ha : a < 67/32
  · exact DoubleUpperRemaining_proved P v a b n row vl v2 a2 ha b3 be bP ih
  · apply double_upper_ge_67_32 row ih (le_of_not_gt ha) b3 bP
    have s2 : S v ≤ 2 := by
      by_contra! h
      exact (succ_eq row.window.1).2 2 two_limit'.1 ⟨v2, h⟩
    have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
    rw [edges] at hi
    linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]

/-- **7.1 with heights below 3, no premise**, in the induction form the band step uses. -/
theorem below3_inv : ∀ s : {t : ℚ // IsFusible t}, s.val < 3 →
    Good s.val ∧ HighFromOne s.val ∧ EarlierAt s.val := by
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lt
    have ih : HeightIHFromOne s.val := fun t ht tl => rec ⟨t, ht⟩ tl (tl.trans lt)
    have gh : IH s.val := fun t ht tl => (ih t ht tl).1
    have high := lowHigh_of_rows Unconditional.strictStarLowRows_proved MixedDigitsRows_proved
      doubleUpperRows_proved s.property lt ih
    refine ⟨?_, high, earlierRun s.val s.property gh⟩
    by_cases cut : s.val < 21/8
    · exact fun _ _ _ i => UpperBands.conj_below_21_8 i s.property cut
    · have h2 : 2 ≤ s.val := by linarith
      exact good_of_bound s.property gh (bound4 s.property gh (le_of_not_gt cut) (high_at_of_ge_two' h2 high))

/-- **BandRows(2, δ)**: no paired HIGH row at a base in `[2, 2+δ)`. -/
def BandRows (δ : ℚ) : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 ≤ v → v < 2 + δ →
  HeightIHFromOne P → False

theorem base_ge_two {q v y : ℚ} {n : ℕ} (iv : InIv v y q n) (h3 : 3 ≤ q) : 2 ≤ v := by
  by_contra! v2
  have y2 : y ≤ 2 := by
    by_contra! hy
    exact iv.2.2.2.1 2 two_limit'.1 ⟨v2, hy⟩
  have hi : q < y + 1 - (y - v) / 2^(n+1) := iv.2.2.2.2.2
  have p : 0 < (y - v) / 2^(n+1) := div_pos (sub_pos.mpr iv.2.2.1) (by positivity)
  linarith

theorem base_add_one_le {q v y : ℚ} {n : ℕ} (iv : InIv v y q n) : v + 1 ≤ q := by
  have e : y + 1 - (y - v) / 2^n ≤ q := iv.2.2.2.2.1
  have h := Splits.div_pow_le (A := y-v) (sub_nonneg.mpr iv.2.2.1.le) (Nat.zero_le n)
  simp at h
  linarith

/-- **The band step** (`joint_below_3` with the cut at `3 + δ`): 7.1 with heights below 3 (proved)
plus `BandRows δ` gives Good, HighFromOne and EarlierAt below `3 + δ`. -/
theorem joint_band {δ : ℚ} (rows : BandRows δ) :
    ∀ s : {t : ℚ // IsFusible t}, s.val < 3 + δ → Good s.val ∧ HighFromOne s.val ∧ EarlierAt s.val := by
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lt
    by_cases s3 : s.val < 3
    · exact below3_inv s s3
    have h3 : 3 ≤ s.val := le_of_not_gt s3
    have ih : HeightIHFromOne s.val := fun t ht tl => rec ⟨t, ht⟩ tl (tl.trans lt)
    have gh : IH s.val := fun t ht tl => (ih t ht tl).1
    have high : HighFromOne s.val := by
      intro v y n v1 iv a b sp ab za tall
      have v2 := base_ge_two iv h3
      have vd : v < 2 + δ := by linarith [base_add_one_le iv]
      obtain ⟨P, A, B, hP, pq, ivP, sP, AB, hA⟩ :=
        paired_high_split s.property (by linarith) iv sp za (za.trans ab) tall
      exact rows P v A B n ⟨hP, ivP, sP, AB, hA⟩ v2 vd (fun t ht tl => ih t ht (tl.trans_le pq))
    refine ⟨?_, high, earlierRun s.val s.property gh⟩
    exact good_of_bound s.property gh
      (bound4 s.property gh (by linarith) (high_at_of_ge_two' (by linarith) high))

theorem conj_band_of_rows {δ : ℚ} (rows : BandRows δ) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (hq : IsFusible q) (hlt : q < 3 + δ) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  (joint_band rows ⟨q, hq⟩ hlt).1 x y n iv

/-! ## The three band premises -/

/-- Strict-star analogue: non-integer, non-transfinite base in `(2, 9/4)`, `a < 3 ≤ b`. -/
def StrictStarBand : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 < v → v < 9/4 →
  v ≠ 33/16 → v ≠ 17/8 → a < 3 → 3 ≤ b → HeightIHFromOne P → False

/-- Low rows: both operands in `(2, 3)` (`2 < a` holds since `a ≥ Z v > 2`), non-B base. -/
def LowRowsBand : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 < v → v < 9/4 →
  v ≠ 33/16 → v ≠ 17/8 → b < 3 → HeightIHFromOne P → False

/-- The integer and transfinite-rank bases, all row types. -/
def BaseBand : Prop := ∀ P v a b n, PairedHigh P v a b n → (v = 2 ∨ v = 33/16 ∨ v = 17/8) →
  HeightIHFromOne P → False

/-- Row arithmetic on the band: `S P < 13/4`, `v + 1 ≤ P`, and `a < 3` when `b ≥ 3`. -/
theorem band_bounds {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (v94 : v < 9/4) :
    S P < 13/4 ∧ v + 1 ≤ P ∧ (3 ≤ b → a < 3) := by
  have hv := row.window.1
  have sv : S v ≤ 9/4 := by
    by_contra! h
    exact (succ_eq hv).2 (9/4) nine_quarters ⟨v94, h⟩
  have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
  have lo : edge v (S v) n ≤ S P := row.window.2.2.2.2.1
  rw [edges] at hi lo
  have pd : 0 < gapOf v / 2^(n+1) := div_pos (gapOf_pos v) (by positivity)
  have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
  simp at divle
  have SPlt : S P < 13/4 := by linarith
  have svp : v + 1 ≤ S P := by dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit hv) row.pred.1 svp
  refine ⟨SPlt, vp, fun b3 => ?_⟩
  have sval := row.split.value
  linarith [row.ordered]

theorem bandRows_of_three (star : StrictStarBand) (low : LowRowsBand) (base : BaseBand) :
    BandRows (1/4) := by
  intro P v a b n row v2 vd ih
  by_cases hB : v = 2 ∨ v = 33/16 ∨ v = 17/8
  · exact base P v a b n row hB ih
  push Not at hB
  obtain ⟨h2, h33, h17⟩ := hB
  have v2' : 2 < v := lt_of_le_of_ne v2 (Ne.symm h2)
  have vd' : v < 9/4 := by norm_num at vd ⊢; linarith
  by_cases hb : b < 3
  · exact low P v a b n row v2' vd' h33 h17 hb ih
  · have b3 := le_of_not_gt hb
    exact star P v a b n row v2' vd' h33 h17 ((band_bounds row vd').2.2 b3) b3 ih

/-- **7.1 below 13/4 from the three band premises.** -/
theorem conj_below_13_4_of_three (star : StrictStarBand) (low : LowRowsBand) (base : BaseBand)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_band_of_rows (bandRows_of_three star low base) iv hq (by norm_num; linarith)

/-! ## Strict star on the band: the Star step that remains

`R` = partner of `S P`, `b = 2 S P - 1 - a`; both lie in `(3, 13/4)`, so they are level-three
points. Star.lean (below 3) compared b's and R's *table* words (relative to a table endpoint),
using the short level-one word of `a` (Star.lean) and the two base-run families of
`sf_runDecomp` (Star.lean). WDL replaces the tables but compares *full* words, where the
strict lead can vanish. The premise below keeps the lead at the leaves. -/

/-- The remaining strict-star step, at the level-three leaves. Operand `b` need not be fusible. -/
def StarLeafBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (X Y X' Y' : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid X → Valid Y → Point 3 X = partner v (S v) (S P) n → Point 3 Y = 2 * S P - 1 - a →
  FusibleNumber.Theorem6.WDL.Reach 3 X X' → FusibleNumber.Theorem6.WDL.Reach 3 Y Y' → Def X' < Def Y'

/-- The full-word form (the shape `wdl_nonfusible` takes). FALSE as stated. -/
def StarDomBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (X Y : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid X → Valid Y → Point 3 X = partner v (S v) (S P) n → Point 3 Y = 2 * S P - 1 - a →
  Dom Y X ∧ Def X < Def Y

/-- Words of the two level-three points, and the facts both reductions use. -/
theorem band_words {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (v2 : 2 < v) (v94 : v < 9/4)
    (b3 : 3 ≤ b) :
    (3 : ℚ) < P ∧ b < P ∧ IsSucc b ∧ ¬ Limit (partner v (S v) (S P) n) ∧
    (∃ X : Word, Valid X ∧ Point 3 X = partner v (S v) (S P) n) ∧
    (∃ Y : Word, Valid Y ∧ Point 3 Y = b) := by
  obtain ⟨SPlt, vp, -⟩ := band_bounds row v94
  have hv := row.window.1
  have sn : IsSucc (S P) := ⟨P, row.pred.1, rfl⟩
  have sval := row.split.value
  have bP := (below_ceiling' row.pred.1 row.window row.split row.high (row.high.trans row.ordered)).2
  have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
  have lo : edge v (S v) n ≤ S P := row.window.2.2.2.2.1
  rw [edges] at hi lo
  have g0 := gapOf_pos v
  have e2 : gapOf v / 2^(n+1) * 2 = gapOf v / 2^n := by rw [pow_succ]; field_simp
  have divle := Splits.div_pow_le (A := gapOf v) g0.le (Nat.zero_le n)
  simp at divle
  have pn : 0 < gapOf v / 2^n := div_pos g0 (by positivity)
  -- the partner R and the canonical child sj
  have Req : partner v (S v) (S P) n = 2 * S P - 1 - v - (2 - 1/2^n) * gapOf v := by
    simp only [partner, S]; ring
  have sjf := (Splits.sj_fus hv (n+1)).1
  have sje : Splits.sj v (n+1) = v + 2 * gapOf v - gapOf v / 2^n := by
    rw [Splits.sj_c]; unfold gapOf; rw [pow_add, pow_add]; field_simp; ring
  have Rsum : (partner v (S v) (S P) n + Splits.sj v (n+1) + 1)/2 = S P := by
    rw [Req, sje]; field_simp; ring
  have hd : (2 - 1/2^n) * gapOf v = 2 * gapOf v - gapOf v / 2^n := by ring
  have hSv : S v = v + gapOf v := rfl
  have Rlo : v + 1 - gapOf v / 2^n ≤ partner v (S v) (S P) n := by
    rw [Req, hd]; rw [hSv] at lo; linarith
  have Rhi : partner v (S v) (S P) n < v + 1 := by
    rw [Req, hd]; rw [hSv] at hi; linarith
  -- v - 2 ≥ 2 gap v (both on the grid of hmax v)
  have vstep := gStep (u := (2:ℚ)) (FusibleNumber.Theorem6.BandT.grid_nat 2 (hmax v))
    (Splits.gridF hv le_rfl) v2
  have tg : 2 * gapOf v = 1 / 2 ^ hmax v := Splits.two_gap v
  have R3 : 3 < partner v (S v) (S P) n := by linarith
  have R4 : partner v (S v) (S P) n < 4 := by linarith
  have P3 : (3 : ℚ) < P := by linarith
  -- R is not a limit: S P would not be a successor
  have nlR : ¬ Limit (partner v (S v) (S P) n) := by
    intro hR
    have valid : |partner v (S v) (S P) n - Splits.sj v (n+1)| < 1 := by
      rw [abs_lt, sje]; constructor <;> linarith
    exact R2.limit_fuse_ns hR.1 hR.2.1 hR.2.2 sjf valid (Rsum.symm ▸ sn)
  -- b is a successor, so b > 3
  have b0 : 0 < b := by linarith
  have bs : IsSucc b := by
    by_contra ns
    exact (R2.limit_fuse_ns row.split.right b0 ns row.split.left row.split.swap.valid)
      (row.split.swap.value.symm ▸ sn)
  have b3' : 3 < b := by
    rcases b3.lt_or_eq with h | h
    · exact h
    · exact (three_limit.2.2 (h ▸ bs)).elim
  have PS : P < S P := by dsimp only [S]; linarith [gapOf_pos P]
  refine ⟨P3, bP, bs, nlR, ?_, ?_⟩
  · -- X: the word of 4 - R
    let k := hmax (S P) + hmax (Splits.sj v (n+1))
    have SPf : IsFusible (S P) := (succ_eq row.pred.1).1
    have gSP := Splits.gridF SPf (m := k) (Nat.le_add_right _ _)
    have gsj := Splits.gridF sjf (m := k) (Nat.le_add_left _ _)
    have g : EnxLimit.Grid (4 - partner v (S v) (S P) n) (0 + k) := by
      have e : 4 - partner v (S v) (S P) n = 5 - (S P + S P) + Splits.sj v (n+1) := by linarith
      rw [e, zero_add]
      exact gAdd (gSub (FusibleNumber.Theorem6.BandT.grid_nat 5 k) (gAdd gSP gSP)) gsj
    obtain ⟨X, oX, xval, xmem⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 _ g (by linarith)
      (by rw [show FusibleNumber.Theorem6.bit 0 = (1:ℚ) by norm_num]; linarith)
    have xne : X ≠ [] := by intro h; rw [h] at xval; simp at xval; linarith
    refine ⟨X, ⟨⟨oX, fun i hi => (xmem i hi).1⟩, xne⟩, ?_⟩
    unfold FusibleNumber.Theorem6.Point; rw [xval]; push_cast; ring
  · -- Y: the word of 4 - b
    have g : EnxLimit.Grid (4 - b) (0 + hmax b) := by
      rw [zero_add]; exact gSub (FusibleNumber.Theorem6.BandT.grid_nat 4 _) (Splits.gridF row.split.right le_rfl)
    obtain ⟨Y, oY, yval, ymem⟩ := FusibleNumber.Theorem6.digits_of_grid (hmax b) 0 _ g (by linarith)
      (by rw [show FusibleNumber.Theorem6.bit 0 = (1:ℚ) by norm_num]; linarith)
    have yne : Y ≠ [] := by intro h; rw [h] at yval; simp at yval; linarith
    refine ⟨Y, ⟨⟨oY, fun i hi => (ymem i hi).1⟩, yne⟩, ?_⟩
    unfold FusibleNumber.Theorem6.Point; rw [yval]; push_cast; ring

/-- A non-limit point's level-three transcript reaches a leaf, and that leaf is not limit-accepted. -/
theorem leaf_of_nonlimit {X : Word} {x : ℚ} (hX : Valid X) (e : Point 3 X = x) (nl : ¬ Limit x) :
    ∃ X', FusibleNumber.Theorem6.WDL.Reach 3 X X' ∧ 1 < Def X' := by
  rcases FusibleNumber.Theorem6.WDL.transcript (N := 3) (by norm_num) hX with ⟨q, k, w, lq⟩ | ⟨X', hR⟩
  · exact (nl (e ▸ w.inverse_limit lq)).elim
  refine ⟨X', hR, ?_⟩
  by_contra hd
  obtain ⟨hl, k, w⟩ := hR.trace hX
  have hlen : X'.length ≤ startBit X' + 1 := by
    have : Def X' ≤ 1 := le_of_not_gt hd
    unfold Def at this; omega
  exact nl (e ▸ w.inverse_limit ((level_one_all X' hl).2.mpr hlen))

/-- **StrictStarBand from the leaf premise.** -/
theorem strictStarBand_of_leaf (leaf : StarLeafBand) : StrictStarBand := by
  intro P v a b n row v2 v94 h33 h17 a3 b3 ih
  have gP : IH P := fun t ht lt => (ih t ht lt).1
  obtain ⟨P3, bP, bs, nlR, ⟨X, hX, eX⟩, ⟨Y, hY, eY⟩⟩ := band_words row v2 v94 b3
  have beq : b = 2 * S P - 1 - a := by linarith [row.split.value]
  obtain ⟨X', hRX, dX⟩ := leaf_of_nonlimit hX eX nlR
  have nlb : ¬ Limit b := fun h => h.2.2 bs
  rcases FusibleNumber.Theorem6.WDL.transcript (N := 3) (by norm_num) hY with ⟨q, k, w, lq⟩ | ⟨Y', hRY⟩
  · exact nlb (eY ▸ w.inverse_limit lq)
  have gain := leaf P v a n X Y X' Y' row.pred row.window v2 v94 h33 h17 row.split.left row.high a3
    (beq ▸ b3) gP hX hY eX (eY.trans beq) hRX hRY
  -- b fusible: its leaf passes the level-one test, so Def Y' ≤ 2 < Def X' + 1
  obtain ⟨hl, k, w⟩ := hRY.trace hY
  have hf1 := (w.forward gP (eY ▸ bP) (eY ▸ row.split.right)).1
  have hb := (level_one_all Y' hl).1.mp hf1
  have : Def Y' ≤ 2 := by unfold Def; omega
  omega

/-- **WDL at level three closes the leaf premise from a full-word strict lead.** -/
theorem starLeaf_of_dom (dom : StarDomBand) : StarLeafBand := by
  intro P v a n X Y X' Y' hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY hRX hRY
  obtain ⟨d, g⟩ := dom P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  have svp : v + 1 ≤ S P := by
    have lo : edge v (S v) n ≤ S P := iv.2.2.2.2.1
    rw [edges] at lo
    have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at divle
    dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit iv.1) hP.1 svp
  have P3 : ((3 : ℕ) : ℚ) < P := by push_cast; linarith
  have w := FusibleNumber.Theorem6.WDL.wdl ih (N := 3) (by norm_num) P3 hX hY d hRY hRX
  linarith [w.2]

/-- **7.1 below 13/4 from the leaf premise and the two census-clean premises.** -/
theorem conj_below_13_4 (leaf : StarLeafBand) (low : LowRowsBand) (base : BaseBand)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_13_4_of_three (strictStarBand_of_leaf leaf) low base iv hq hlt

end Band

#print axioms Band.below3_inv
#print axioms Band.joint_band
#print axioms Band.conj_band_of_rows
#print axioms Band.bandRows_of_three
#print axioms Band.conj_below_13_4_of_three
#print axioms Band.band_words
#print axioms Band.strictStarBand_of_leaf
#print axioms Band.starLeaf_of_dom
#print axioms Band.conj_below_13_4
end
end FusibleNumber.TheoremC.HeightBridge
