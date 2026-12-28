module

public import TangentValue

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def factor (n : ℕ) := (Fr.nat n).div (Fr.nat (n-1))
def loss (B : Block) (A : Anchor) (X : Span) :=
  (((B.t.sub (Span.nat 1)).mul (B.power X)).mul (B.QL X)).mul (B.Mbox X A.steep)
def tangDen (B : Block) (A : Anchor) (X : Span) :=
  B.height.mul ((B.ranks.mul (B.QL X)).mul (B.Mbox X A.steep))
def tangCheck (B : Block) (A : Anchor) (X : Span) (U : Decay) (o : Offer) (c : Costs) :=
  let Y := B.yBox A X U
  let alpha := B.aBound X Y
  let n := B.t.hi.mul (Fr.nat (B.h-1))
  B.valid && B.yCheck A X U && (A.budget.mul U.factor).hi.le o.tau &&
  priceQ n o.tau o.root o.price &&
  (B.etaBox X).inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  (alpha.mul ((Fr.nat 1).sub c.lo)).le c.rem &&
  (((factor B.l).mul alpha).add c.cm).le
    (c.cp.add ((factor B.h).mul (B.loss A X).lo)) &&
  (B.TL X).positive && (B.tangDen A X).positive &&
  (B.tangDen A X).lo.inv.le c.B && B.height.positive &&
  ((alpha.mul o.price).mul (c.hi.div B.height.lo)).le c.late

variable {l h r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block} {A : Anchor}
    {X : Span}

lemma factor_le (hl : 1 < l) (hh : l ≤ h) : (factor h).val ≤ (factor l).val := by
  have ht : (1:ℝ) < l := by exact_mod_cast hl
  have hu : (l:ℝ) ≤ h := by exact_mod_cast hh
  simp only [factor,Fr.vdiv,Fr.vnat,Nat.cast_sub (by omega : 1 ≤ l),
    Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma tang_sign (e : B.Fits P) (g : Anchored A P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) (hz : P.z ≤ v)
    (ht : (B.TL X).positive) {alpha : Fr} (hA : P.A v ≤ alpha.val) :
    P.signed v/(↑(r-1:ℕ):ℝ) ≤ ((factor B.l).mul alpha).val -
      ((factor B.h).mul (B.loss A X).lo).val := by
  have hm := M_mem e hb hx he hv hl g.slope ht
  have ht' := (((e.odds.sub Span.one (by linarith [P.lo])).mul (pow_mem e hb hx)).mul
    (q_mem e hb hx he)).mul hm
  have h1 : 1 < B.l := by simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hb; exact hb.1
  have h2 := h1.trans_le e.rank.1
  rw [P.tangent_signed hv hl hz he,Fr.vmul,Fr.vmul,
    show (r:ℝ)*(P.A v - _)/(↑(r-1:ℕ):ℝ) =
      (factor r).val * (P.A v-(a/b-1)*scaled r x*Q r (Data.coord r a b v)*M r a b d v)
        by rw [factor,Fr.vdiv,Fr.vnat,Fr.vnat]; ring,
    mul_sub]
  exact sub_le_sub (mul_le_mul (factor_le h1 e.rank.1) hA (P.an hv) (Fr.nn _))
    (mul_le_mul (factor_le h2 e.rank.2) ht'.1 (Fr.nn _) (Fr.nn _))

lemma tang_pref (e : B.Fits P) (g : Anchored A P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d)
    (ht : (B.TL X).positive) (hn : (B.tangDen A X).positive) :
    P.pref v ≤ (B.tangDen A X).lo.inv.val := by
  have hm := M_mem e hb hx he hv hl g.slope ht
  have hh := (height_mem e hb (hl.trans P.da.le)).mul
    (((rank_mem e).mul (q_mem e hb hx he)).mul hm)
  rw [P.tangent_pref hv hl,Fr.vinv,← one_div]
  exact one_div_le_one_div_of_le (Span.positive_ok hn) hh.1

end AllColours.Bounded.Block
