module

public import TangentAnchor

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
variable {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block} {A : Anchor}
    {X : Span}

/-- Per-cell exponential and precision. -/
structure Decay where
  factor : Span
  steps : ℕ
  scale : ℕ

def decayCheck (A : Anchor) (X : Span) (U : Decay) :=
  let arg := A.steep.mul (X.sub (Span.pt A.c))
  (Diff.plus arg).neg.expCheck U.factor U.steps U.scale

def yBox (B : Block) (A : Anchor) (X : Span) (U : Decay) :=
  (A.budget.mul U.factor).div (B.decPow (X.mul B.odds))

def yCheck (B : Block) (A : Anchor) (X : Span) (U : Decay) :=
  decayCheck A X U && !((Fr.nat B.l).le (X.mul B.odds).hi) &&
  (B.decPow (X.mul B.odds)).positive

variable {U : Decay}

lemma tau_mem (g : Anchored A P) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hl : v ≤ d) (ok : decayCheck A X U) :
    (A.budget.mul U.factor).Has (P.clock.τ v) := by
  have hc : A.c.val ≤ x := by
    have ht : Data.coord r a b v ≤ Data.coord r a b d :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right hl _) P.hb.le)
        P.rank_pos.le
    linarith [g.join]
  have hu := g.slope.mul (hx.sub (Span.point _) hc)
  rw [P.tangent_tau g.join he hl]
  exact g.budget.mul ((Diff.positive hu).neg.exp ok)

lemma y_mem (e : B.Fits P) (g : Anchored A P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hl : v ≤ d) (ok : B.yCheck A X U) :
    (B.yBox A X U).Has (y P.clock a v) := by
  simp only [yCheck,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Fr.vle,Fr.vnat,
    not_le] at ok
  rw [P.tangent_y he,neg_mul]
  exact (tau_mem g hx he hl ok.1.1).div (dec_mem e hb (hx.mul (odds_mem e hb)) ok.1.2) ok.2

def aBound (B : Block) (X Y : Span) :=
  let one := Fr.nat 1
  let H := one.sub ((B.t.lo.sub one).mul (Y.lo.sub one))
  if one.le Y.lo then one.lo ((H.mul (B.power X).hi).div Y.lo) else one

lemma a_bound {Y : Span} (e : B.Fits P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hy : Y.Has (y P.clock a v)) :
    P.A v ≤ (B.aBound X Y).val := by
  unfold aBound
  dsimp only
  split
  next h =>
    simp only [Fr.vle,Fr.vnat,Nat.cast_one] at h
    simp only [Fr.vlo,Fr.vnat,Nat.cast_one,Fr.vdiv,Fr.vmul,Fr.vsub]
    apply le_min (P.a_le hv)
    rw [P.A_eq hv he]
    have ht : max 0 (B.t.lo.val-1) ≤ a/b-1 := max_le (by linarith [P.lo])
      (sub_le_sub e.odds.1 le_rfl)
    have hY := max_le (by linarith [h,hy.1] : 0 ≤ y P.clock a v-1) (sub_le_sub hy.1 (le_refl 1))
    have ha := mul_le_mul ht hY (le_max_left _ _) (by linarith [P.lo])
    have hm := max_le_max (le_refl (0:ℝ)) (sub_le_sub_left ha 1)
    have hw := pow_mem e hb hx
    exact div_le_div₀ (mul_nonneg (le_max_left _ _) (B.power X).hi.nn)
      (mul_le_mul hm hw.2 hw.nn (le_max_left _ _)) (zero_lt_one.trans_le h) hy.1
  simpa using P.a_le hv

end AllColours.Bounded.Block
