module

public import Fusible.HeightBridge
public import Fusible.Transcript

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell
noncomputable section

/-- Local forms of the bridge inputs. Smaller parents must keep the entire height
invariant, even when their Good property comes directly from the old cutoff. -/
def EarlierRunBelow3 : Prop := ∀ q, IsFusible q → q < 3 → IH q → EarlierAt q

def LowHighBelow3 : Prop := ∀ q, IsFusible q → q < 3 → HeightIH q →
  ∀ v y n, 0 < v → v < 2 → InIv v y q n → ∀ a b, Split q a b → a ≤ b → Z v ≤ a →
    max (hmax a) (hmax b) + 1 ≠ hmax q

/-- A window at base at least 2 starts at or above 3. -/
theorem base_lt_two {q v y : ℚ} {n : ℕ} (iv : InIv v y q n) (lt : q < 3) : v < 2 := by
  have e := iv.2.2.2.2.1
  have h := Splits.div_pow_le (A := y-v) (sub_nonneg.mpr iv.2.2.1.le) (Nat.zero_le n)
  simp at h
  linarith

theorem joint_below_3 (early : EarlierRunBelow3) (low : LowHighBelow3)
    {q : ℚ} (hq : IsFusible q) (hlt : q < 3) : Good q ∧ HeightAt q := by
  suffices key : ∀ s : {t : ℚ // IsFusible t}, s.val < 3 → Good s.val ∧ HeightAt s.val from
    key ⟨q, hq⟩ hlt
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lt
    have ih : HeightIH s.val := fun t ht tl => rec ⟨t, ht⟩ tl (tl.trans lt)
    have gh : IH s.val := fun t ht tl => (ih t ht tl).1
    have high : HighAt s.val := by
      intro v y n vp iv
      exact low s.val s.property lt ih v y n vp (base_lt_two iv lt) iv
    refine ⟨?_, high, early s.val s.property lt gh⟩
    by_cases cut : s.val < 21/8
    · exact fun _ _ _ iv => UpperBands.conj_below_21_8 iv s.property cut
    · exact good_of_bound s.property gh (bound4 s.property gh (le_of_not_gt cut) high)

/-- Exact-window form of Conjecture 7.1 below 3, with height payment as well. -/
theorem conj_below_3 (early : EarlierRunBelow3) (low : LowHighBelow3)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  (joint_below_3 early low hq hlt).1 x y n iv

theorem conj_below_3_of_bridge (early : EarlierRunStep) (low : LowHighStep)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_3 (fun q hq _ => early q hq) (fun q hq _ => low q hq) iv hq hlt

private theorem thirteen_eighths : IsFusible (13/8 : ℚ) := by
  have w : FusibleNumber.Theorem6.Valid [2,3] := by
    norm_num [FusibleNumber.Theorem6.Valid, FusibleNumber.Theorem6.Digits, FusibleNumber.Theorem6.Ordered] <;> simp
  have f := (FusibleNumber.Theorem6.repaired_theorem6.1 _ w).1.mpr (by decide)
  convert f using 1 <;> norm_num [FusibleNumber.Theorem6.Point, FusibleNumber.Theorem6.value]

private theorem twenty_one_eighths : IsFusible (21/8 : ℚ) := by
  convert (FusibleNumber.Theorem6.add_one_limit thirteen_eighths).1 using 1 <;> norm_num

theorem cutoff_range : (21/8 : ℚ) < S (21/8) ∧ S (21/8) < 3 := by
  constructor
  · dsimp only [S]; linarith [gapOf_pos (21/8)]
  · by_contra! h
    have lim : Limit 3 := by
      convert FusibleNumber.Theorem6.add_one_limit (FusibleNumber.Theorem6.integer_fusible 2) using 1 <;> norm_num
    have := FusibleNumber.Theorem6.limit_le_pred lim twenty_one_eighths h
    norm_num at this

/-- Membership at the new endpoint uses the closed bottom, not an upper height bound. -/
theorem conj_below_succ_21_8 {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < S (21/8)) : IsFusible (partner x y q n) := by
  by_cases h : q < 21/8
  · exact (UpperBands.conj_below_21_8 iv hq h).1
  have hf := thirteen_eighths
  have f := twenty_one_eighths
  have hq' : q = 21/8 := by
    rcases (le_of_not_gt h).lt_or_eq with lt | eq
    · exact ((succ_eq f).2 q hq ⟨lt, hlt⟩).elim
    · exact eq.symm
  subst q
  have e : FusibleNumber.Theorem6.edge (13/8) 0 = 21/8 := by
    rw [FusibleNumber.Theorem6.edge_zero]; norm_num
  have new : InIv (13/8) (S (13/8)) (21/8) 0 :=
    FusibleNumber.Theorem6.iv_of_edges hf e.le (e ▸ FusibleNumber.Theorem6.edge_strict (13/8) (by decide : 0 < 1))
  rw [← T_eq iv, T_eq new]
  have ep : partner (13/8) (S (13/8)) (21/8) 0 = 13/8 + 1 - gapOf (13/8) := by
    unfold partner S; norm_num
  rw [ep]
  exact (fusH_window (fusH_hmax hf) (hmax (13/8) + 1)).isFusible

#print axioms conj_below_3
#print axioms conj_below_succ_21_8
end
end FusibleNumber.TheoremC.HeightBridge
