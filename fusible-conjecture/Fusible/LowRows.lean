module

public import Fusible.Below3

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

theorem edges (v : ℚ) (n : ℕ) :
    edge v (S v) n = S v + 1 - gapOf v / 2^n := by
  unfold edge
  rw [show S v - v = gapOf v by ring]

private theorem succ_lt_limit {q L : ℚ} (hq : IsFusible q) (hL : Limit L) (hl : q < L) : S q < L := by
  rcases lt_trichotomy (S q) L with h | h | h
  · exact h
  · exact (hL.2.2 ⟨q, hq, h.symm⟩).elim
  · exact ((succ_eq hq).2 L hL.1 ⟨hl, h⟩).elim

theorem raised_iv {P v : ℚ} {n : ℕ} (hP : IsFusible P) (vp : 0 < v)
    (iv : InIv v (S v) P n) : InIv v (S v) (S P) n := by
  have p : 0 < gapOf P := gapOf_pos P
  have hi : S P < edge v (S v) (n+1) :=
    succ_lt_limit hP (by simpa only [edges, FusibleNumber.Theorem6.edge] using
      FusibleNumber.Theorem6.edge_limit iv.1 vp (n+1)) iv.2.2.2.2.2
  exact ⟨iv.1, iv.2.1, iv.2.2.1, iv.2.2.2.1, iv.2.2.2.2.1.trans (by dsimp only [S]; linarith), hi⟩

/-- Ordered HIGH split at the first successor, still in the original window. -/
theorem paired_high_split {v y q a b : ℚ} {n : ℕ} (hq : IsFusible q) (vp : 0 < v)
    (iv : InIv v y q n) (s : Split q a b) (ha : Z v ≤ a) (hb : Z v ≤ b)
    (tall : max (hmax a) (hmax b) + 1 = hmax q) :
    ∃ P A B, Limit P ∧ P ≤ q ∧ InIv v (S v) (S P) n ∧ Split (S P) A B ∧ A ≤ B ∧ Z v ≤ A := by
  obtain ⟨P, X, hP, hX, pq, ip, xlo, xh, glo, gf⟩ := pairedWitness hq vp iv s ha hb tall
  let j := hmax P - hmax X
  let f := Splits.sj X j
  let g := 2 * Z P - 1 - Z X
  have jh : hmax X + j = hmax P := by dsimp [j]; omega
  have eq : f = Z X - 2 * gapOf P := by
    dsimp only [f]; rw [Splits.sj_c, jh]
    simp only [Z, Splits.two_gap]
  have flo : Z v ≤ f := by
    apply xlo.trans
    dsimp only [f]; rw [Splits.sj_eq]
    linarith [Splits.div_pow_le (A := (1 : ℚ) / 2 ^ hmax X) (by positivity) (Nat.zero_le j)]
  have raised := raised_iv hP.1 vp ip
  have hi : S P < edge v (S v) (n+1) := raised.2.2.2.2.2
  rw [edges] at hi
  have ult : S P < Z v + 1 := by
    dsimp only [S, Z] at hi ⊢
    linarith [gapOf_pos v, div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have sum : (f+g+1)/2 = S P := by rw [eq]; dsimp only [g, S, Z]; ring
  have sp : Split (S P) f g := ⟨(Splits.sj_fus hX.1 j).1, gf, by rw [abs_lt]; constructor <;> linarith, sum⟩
  rcases le_total f g with fg | gf'
  · exact ⟨P, f, g, hP, pq, raised, sp, fg, flo⟩
  · exact ⟨P, g, f, hP, pq, raised, sp.swap, gf', glo⟩

private theorem below_ceiling {v P a b : ℚ} {n : ℕ} (hP : IsFusible P)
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

section Words
open FusibleNumber.Theorem6 (Word Valid Digits Ordered Point value Flat FlatStrict BlockStrict Cut
  bit point_bounds value_pos value_shift)

private theorem word_of {N : ℕ} {b : ℚ} (hb : IsFusible b)
    (lo : (N : ℚ) < b) (hi : b < (N : ℚ)+1) : ∃ w : Word, Valid w ∧ Point N w = b := by
  let k := hmax b
  have g₀ : EnxLimit.Grid ((N : ℚ)+1) k :=
    gAdd ⟨(N : ℤ) * 2^k, by push_cast; field_simp⟩ (gOne k)
  have g := gSub g₀ (Splits.gridF hb (show hmax b ≤ k from le_rfl))
  obtain ⟨w, ho, hv, hw⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 ((N : ℚ)+1-b)
    (by simpa using g) (by linarith) (by norm_num; linarith)
  have hw0 : w ≠ [] := by intro he; subst w; simp [value] at hv; linarith
  exact ⟨w, ⟨⟨ho, fun i hi => (hw i hi).1⟩, hw0⟩, by unfold Point; rw [hv]; ring⟩

private theorem shift_strict {w : Word} (hw : Valid w) :
    Valid (w.map (·+1)) ∧ FlatStrict w (w.map (·+1)) ∧ value (w.map (·+1)) = value w / 2 := by
  have hValid : Valid (w.map (·+1)) := by
    refine ⟨⟨List.pairwise_map.mpr (hw.1.1.imp (fun h => Nat.succ_lt_succ h)), ?_⟩, ?_⟩
    · intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega
    · simpa using hw.2
  have hStrict : FlatStrict w (w.map (·+1)) := by
    refine ⟨⟨by simp, ?_⟩, Or.inr ?_⟩
    · intro i hi
      have h : i < w.length := by simpa using hi
      simp [List.getElem?_map, List.getElem?_eq_getElem h]
    · cases w with
      | nil => exact (hw.2 rfl).elim
      | cons a r => simp
  have hv := value_shift (s := 1) (w := w.map (·+1)) (by
    intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega)
  rw [List.map_map] at hv
  have he : (fun x : ℕ => (x+1)-1) = id := by funext x; simp
  change value (w.map (fun x => (x+1)-1)) = _ at hv
  rw [he, List.map_id] at hv
  norm_num at hv
  exact ⟨hValid, hStrict, by linarith⟩

/-- Theorem 6 I2(2) at every integer level N ≥ 2: the integer-left fusion
shifts every bit one place right. Only Good below P and source b < P are used. -/
theorem integer_row_limit {P b : ℚ} {N : ℕ} (hN : 2 ≤ N) (hp : (N : ℚ) < P) (ih : IH P)
    (hb : IsFusible b) (lo : (N : ℚ) < b) (hi : b < (N : ℚ)+1) (hlt : b < P) :
    Limit (((N : ℚ)+b+1)/2) := by
  obtain ⟨w, hw, he⟩ := word_of hb lo hi
  obtain ⟨hv, hs, hvv⟩ := shift_strict hw
  have dom := (FusibleNumber.Theorem6.repaired_theorem6.2.2 P N hN hp ih).2.2.1
  have lim := (dom.1 w (w.map (·+1)) hw hv (he.symm ▸ hlt) (he.symm ▸ hb)).2 hs
  have h : Point N (w.map (·+1)) = ((N : ℚ)+b+1)/2 := by unfold Point at he ⊢; rw [hvv]; linarith
  exact h ▸ lim

/-- A digit row can use this value-level form of the repaired strict comparison.
The block branch requires strict dominance, not merely different words. -/
def StrictDigits (N : ℕ) (b u : ℚ) : Prop := ∃ x y : Word,
  Valid x ∧ Valid y ∧ Point N x = b ∧ Point N y = u ∧
    (FlatStrict x y ∨ (2 ≤ N ∧ ¬ IsFusible (b-1) ∧ ¬ IsFusible (u-1) ∧
      ∃ (c : Cut N x) (d : Cut N y), BlockStrict c d))

theorem strict_digits_limit {N : ℕ} {b u P : ℚ} (hN : 1 ≤ N) (ih : IH P) (hb : IsFusible b) (hlt : b < P)
    (cert : StrictDigits N b u) : Limit u := by
  obtain ⟨x, y, hx, hy, ex, ey, hs⟩ := cert
  have hp : (N : ℚ) < P := (point_bounds hx).1.trans (ex.symm ▸ hlt)
  by_cases h2 : 2 ≤ N
  · have dom := (FusibleNumber.Theorem6.repaired_theorem6.2.2 P N h2 hp ih).2.2.1
    rcases hs with hs | ⟨_, hb', hu', c, d, hd⟩
    · exact ey ▸ (dom.1 x y hx hy (ex.symm ▸ hlt) (ex.symm ▸ hb)).2 hs
    · exact ey ▸ (dom.2 x y hx hy (ex.symm ▸ hlt) (ex.symm ▸ hb)
        (by rwa [ex]) (by rwa [ey]) c d).2 hd
  have h1 : N = 1 := by omega
  subst N
  rcases hs with hs | ⟨bad, _⟩
  · cases x with
    | nil => exact (hx.2 rfl).elim
    | cons a xs =>
      cases y with
      | nil => exact (hy.2 rfl).elim
      | cons c ys =>
        exact ey ▸ (FusibleNumber.Theorem6.level_one_dominance hx.1 hy.1 hs.1).2.1 hs (ex.symm ▸ hb)
  · omega

def WalkDigits (b u : ℚ) : Prop := ∃ N i j b' u', 1 ≤ N ∧
  FusibleNumber.Theorem6.Walk i b b' ∧ FusibleNumber.Theorem6.Walk j u u' ∧ StrictDigits N b' u'

theorem walk_digits_limit {b u P : ℚ} (ih : IH P) (hb : IsFusible b) (hlt : b < P)
    (cert : WalkDigits b u) : Limit u := by
  obtain ⟨N, i, j, b', u', hN, wb, wu, hd⟩ := cert
  obtain ⟨bf, _, bl⟩ := wb.forward ih hlt hb
  exact wu.inverse_limit (strict_digits_limit hN ih bf bl hd)

end Words

/-- Inputs shared by the repaired below-2 rows at the first successor. -/
structure PairedHigh (P v a b : ℚ) (n : ℕ) : Prop where
  pred : Limit P
  window : InIv v (S v) (S P) n
  split : Split (S P) a b
  ordered : a ≤ b
  high : Z v ≤ a

/-- The argument rows only call smaller star at bases at least 1. -/
def HighFromOne (q : ℚ) : Prop := ∀ v y n, 1 ≤ v → InIv v y q n →
  ∀ a b, Split q a b → a ≤ b → Z v ≤ a → max (hmax a) (hmax b) + 1 ≠ hmax q

def HeightIHFromOne (q : ℚ) : Prop := ∀ t, IsFusible t → t < q → Good t ∧ HighFromOne t ∧ EarlierAt t

private theorem high_at_of_ge_two {q : ℚ} (q2 : 2 ≤ q) (high : HighFromOne q) : HighAt q := by
  intro v y n vp iv
  have v1 : 1 ≤ v := by
    by_contra! h
    have y1 : y ≤ 1 := by
      by_contra! hy
      exact iv.2.2.2.1 1 R2.one_fus ⟨h, hy⟩
    have hi := iv.2.2.2.2.2
    linarith [div_pos (sub_pos.mpr iv.2.2.1) (show (0 : ℚ) < 2^(n+1) by positivity)]
  exact high v y n v1 iv

/-- Smaller calls can recover the same canonical band without Lemma 7. -/
theorem band_of_attaining_from_one {q v y a b : ℚ} {n : ℕ} (hq : IsFusible q) (ih : IH q)
    (high : HighFromOne q) (early : EarlierAt q) (v1 : 1 ≤ v) (iv : InIv v y q n) (s : Split q a b)
    (ab : a ≤ b) (tall : max (hmax a) (hmax b) + 1 = hmax q) :
    Splits.sj v (n+1) ≤ a ∧ a < Z v := by
  have lo := iv.2.2.2.2.1
  have h := Splits.div_pow_le (A := y-v) (sub_nonneg.mpr iv.2.2.1.le) (Nat.zero_le n)
  simp at h
  exact band_of_attaining hq ih ⟨high_at_of_ge_two (by linarith) high, early⟩ v1 iv s ab tall

/-- Only the HIGH part of strict star is still needed at these bases. -/
def StrictStarLowRows : Prop := ∀ P v a b n, PairedHigh P v a b n →
  1 ≤ v → v < 25/16 → IH P → False

/-- Two mixed proof methods: the repaired digit rows produce a strict certificate,
whereas the separate A2-II medial row contradicts the split directly. -/
def MixedDigitsRows : Prop := ∀ P v a b n, PairedHigh P v a b n → 25/16 ≤ v → v < 2 →
  a < 2 → 2 < b → b < 3 → b < P → HeightIHFromOne P → (Limit (S P) ∨ WalkDigits b (S P))

/-- Double upper, apart from the limit boundary b=23/8. -/
def DoubleUpperRows : Prop := ∀ P v a b n, PairedHigh P v a b n → 25/16 ≤ v → v < 2 →
  2 < a → b < 3 → b ≠ 23/8 → b < P → HeightIHFromOne P → False

private theorem twenty_three_eighths_limit : Limit (23/8) := by
  have e : FusibleNumber.Theorem6.Point 1 [3] = 15/8 := by
    norm_num [FusibleNumber.Theorem6.Point, FusibleNumber.Theorem6.value]
  have v : FusibleNumber.Theorem6.Valid [3] := by
    norm_num [FusibleNumber.Theorem6.Valid, FusibleNumber.Theorem6.Digits, FusibleNumber.Theorem6.Ordered]
  have hf := e ▸ ((FusibleNumber.Theorem6.repaired_theorem6.1 _ v).1.mpr (by decide))
  convert FusibleNumber.Theorem6.add_one_limit hf using 1 <;> norm_num

/-- Arithmetic, the integer row, and the translated-limit boundary are discharged. -/
theorem lowHigh_of_rows (star : StrictStarLowRows) (mixed : MixedDigitsRows) (upper : DoubleUpperRows)
    {q : ℚ} (hq : IsFusible q) (hq3 : q < 3) (ih : HeightIHFromOne q) : HighFromOne q := by
  intro v y n v1 iv a b sp ab za tall
  have v2 := base_lt_two iv hq3
  obtain ⟨P, A, B, hP, pq, ivP, s, AB, hA⟩ := paired_high_split hq (by linarith) iv sp za (za.trans ab) tall
  have row : PairedHigh P v A B n := ⟨hP, ivP, s, AB, hA⟩
  have iP : HeightIHFromOne P := fun t ht lt => ih t ht (lt.trans_le pq)
  have gP : IH P := fun t ht lt => (iP t ht lt).1
  by_cases vs : v < 25/16
  · exact star P v A B n row v1 vs gP
  have klo : (41/16 : ℚ) ≤ S P := by
    have h : edge v (S v) n ≤ S P := ivP.2.2.2.2.1
    have hn := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at hn
    rw [edges] at h
    dsimp only [S] at h ⊢
    linarith
  have hi : S P < 3 := by
    have e : S P < edge v (S v) (n+1) := ivP.2.2.2.2.2
    have sv : S v ≤ 2 := by
      by_contra! hh
      exact (succ_eq ivP.1).2 2 (by exact_mod_cast FusibleNumber.Theorem6.integer_fusible 2) ⟨v2, hh⟩
    rw [edges] at e
    linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have sn : IsSucc (S P) := ⟨P, hP.1, rfl⟩
  have b2 : 2 < B := by linarith [s.value]
  have b3 : B < 3 := by
    by_contra! bad
    have val := abs_lt.mp s.valid
    linarith [s.value]
  have bP := (below_ceiling hP.1 ivP s hA (hA.trans AB)).2
  have P2 := b2.trans bP
  rcases lt_trichotomy A 2 with h | h | h
  · rcases mixed P v A B n row (le_of_not_gt vs) v2 h b2 b3 bP iP with lim | cert
    · exact lim.2.2 sn
    · exact (walk_digits_limit gP s.right bP cert).2.2 sn
  · have lim := integer_row_limit (N := 2) (by omega) (by exact_mod_cast P2) gP s.right
      (by exact_mod_cast b2) (by exact_mod_cast b3) bP
    have he : ((2 : ℚ) + B + 1)/2 = S P := by linarith [s.value]
    exact lim.2.2 (he.symm ▸ sn)
  · by_cases he : B = 23/8
    · have l : Limit B := he.symm ▸ twenty_three_eighths_limit
      exact (R2.limit_fuse_ns l.1 l.2.1 l.2.2 s.left s.swap.valid) (s.swap.value.symm ▸ sn)
    · exact upper P v A B n row (le_of_not_gt vs) v2 h b3 he bP iP

theorem conj_below_3_of_rows (early : EarlierRunBelow3) (star : StrictStarLowRows)
    (mixed : MixedDigitsRows) (upper : DoubleUpperRows)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 := by
  have key : ∀ s : {t : ℚ // IsFusible t}, s.val < 3 → Good s.val ∧ HighFromOne s.val ∧ EarlierAt s.val := by
    intro s
    induction s using wellFounded_lt.induction with
    | h s rec =>
      intro lt
      have ih : HeightIHFromOne s.val := fun t ht tl => rec ⟨t, ht⟩ tl (tl.trans lt)
      have gh : IH s.val := fun t ht tl => (ih t ht tl).1
      have high := lowHigh_of_rows star mixed upper s.property lt ih
      refine ⟨?_, high, early s.val s.property lt gh⟩
      by_cases cut : s.val < 21/8
      · exact fun _ _ _ i => UpperBands.conj_below_21_8 i s.property cut
      · have h2 : 2 ≤ s.val := by linarith
        exact good_of_bound s.property gh (bound4 s.property gh (le_of_not_gt cut) (high_at_of_ge_two h2 high))
  exact (key ⟨q, hq⟩ hlt).1 x y n iv

#print axioms integer_row_limit
#print axioms conj_below_3_of_rows
end
end FusibleNumber.TheoremC.HeightBridge
