module

public import LowMany
public import LowPriceCell
public import MiddleCertificate

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def low_flatCheck (B : Block) (X : Span) (o : Bid) (c : Costs) :=
  let z := B.etaBox X
  B.valid && B.height.positive && B.flatBid X o &&
  z.inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  ((Fr.nat 1).sub c.lo).le c.rem &&
  ((B.signedHi X).add c.cm).le c.cp &&
  (B.prefHi X).le c.B &&
  (o.price.mul (c.hi.div B.height.lo)).le c.late

theorem low_flat_sound {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w}
    {B : Block} {X : Span} {o : Bid} {c : Costs}
    (e : B.Fits P) (hx : X.Has x) (he : Data.coord r a b v = -x)
    (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) (ok : B.low_flatCheck X o c) :
    c.Covers P (least P.clock) v := by
  simp only [low_flatCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one,Fr.vadd,Fr.vmul,Fr.vdiv,
    Fr.vsub] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb,hh⟩,price⟩,hz⟩,ht⟩,hr⟩,hs⟩,hp⟩,hl⟩ := ok
  have ha : v ≤ a := by
    have h : Data.coord r a b v ≤ 0 := he.trans_le (neg_nonpos.mpr hx.nn)
    by_contra! g
    exact h.not_gt (mul_pos P.rank_pos (div_pos (sub_pos.mpr g) P.hb))
  have hz' : eta P.clock v ∈ Icc c.lo.val c.hi.val :=
    (eta_mem e hb hx he hv ha).widen (b := ⟨c.lo,c.hi⟩) hz
  refine ⟨hz'.1,hz'.2,ht,?_,?_,(pref_bound e hb hx he hv hd ha hh).trans hp,?_⟩
  · rw [P.A_one hv hd,(P.left ha).2,sub_zero,one_mul]
    exact (sub_le_sub_left hz'.1 _).trans ((le_max_right _ _).trans hr)
  · exact (signed_bound e hb hx he hv hd).trans (le_sub_iff_add_le.mpr hs)
  · rw [P.A_one hv hd,one_mul]
    have hh' := height_mem e hb ha
    exact (mul_le_mul (flatBid_ok e hb hx he hv hd price)
      (div_le_div₀ c.hi.nn hz'.2 (Span.positive_ok hh) hh'.1)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le) o.price.nn).trans hl

end AllColours.Bounded.Block

namespace AllColours.Bounded.Block
def low_tangCheck (B : Block) (A : Anchor) (X : Span) (U : Decay) (o : Bid) (c : Costs) :=
  let Y := B.yBox A X U
  let alpha := B.aBound X Y
  B.valid && B.yCheck A X U && B.tangBid A X U o &&
  (B.etaBox X).inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  (alpha.mul ((Fr.nat 1).sub c.lo)).le c.rem &&
  (((factor B.l).mul alpha).add c.cm).le
    (c.cp.add ((factor B.h).mul (B.loss A X).lo)) &&
  (B.TL X).positive && (B.tangDen A X).positive &&
  (B.tangDen A X).lo.inv.le c.B && B.height.positive &&
  ((alpha.mul o.price).mul (c.hi.div B.height.lo)).le c.late

end AllColours.Bounded.Block
open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

theorem low_tang_sound {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block}
    {A : Anchor} {X : Span} {U : Decay} {o : Bid} {c : Costs}
    (e : B.Fits P) (g : Anchored A P) (hx : X.Has x) (he : Data.coord r a b v = -x)
    (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) (hz : P.z ≤ v)
    (ok : B.low_tangCheck A X U o c) : c.Covers P (least P.clock) v := by
  simp only [low_tangCheck,Bool.and_eq_true,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb,hy⟩,hprice⟩,heta⟩,hone⟩,hr⟩,hs⟩,hT⟩,hden⟩,hp⟩,hh⟩,hlate⟩ := ok
  have ha := hl.trans P.da.le
  have hA := a_bound e hb hx he hv (y_mem e g hb hx he hl hy)
  have hη : eta P.clock v ∈ Icc c.lo.val c.hi.val :=
    (eta_mem e hb hx he hv ha).widen (b := ⟨c.lo,c.hi⟩) heta
  rw [Fr.vnat,Nat.cast_one] at hone
  have hp' := tangBid_ok e g hb hx he hv hl hy hprice
  refine ⟨hη.1,hη.2,hone,?_,?_,(tang_pref e g hb hx he hv hl hT hden).trans hp,?_⟩
  · rw [Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one] at hr
    rw [(P.left ha).2,sub_zero]
    exact (mul_le_mul hA ((sub_le_sub_left hη.1 1).trans (le_max_right _ _))
      (sub_nonneg.mpr (hη.2.trans hone)) (Fr.nn _)).trans hr
  · rw [Fr.vadd,Fr.vadd] at hs
    exact (tang_sign e g hb hx he hv hl hz hT hA).trans (by linarith only [hs])
  · rw [Fr.vmul,Fr.vmul,Fr.vdiv] at hlate
    exact (mul_le_mul (mul_le_mul hA hp' (least_nn _ hv) (Fr.nn _))
      (div_le_div₀ c.hi.nn hη.2 (Span.positive_ok hh) (height_mem e hb ha).1)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le)
      (mul_nonneg (Fr.nn _) o.price.nn)).trans hlate

end AllColours.Bounded.Block
open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def low_coverCheck (B : Block) (I : Piece) (o : Bid) (C : Right) :=
  let c := C.cost
  B.massCheck I && B.rampBid I o && B.height.positive &&
  (B.z I).inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  (((Fr.nat 1).sub c.lo).sub (B.dh I).lo).le c.rem &&
  (((factor B.l).div (B.rightD I).lo).add c.cm).le c.cp &&
  (B.pref I).hi.le c.B &&
  (o.price.mul (c.hi.div B.height.lo)).le c.late &&
  (B.dh I).hi.le C.dh && (Span.pt C.Hlo).positive &&
  (B.H I).inside ⟨C.Hlo,C.Hhi⟩ && (Span.pt C.qlo).positive &&
  (B.q I).inside ⟨C.qlo,C.qhi⟩ && o.price.le C.price

theorem low_cover_sound {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {I : Piece} {o : Bid} {C : Right}
    (e : B.Fits P) (u : OnPiece I P v) (ok : B.low_coverCheck I o C) :
    C.Covers P (least P.clock) v ∧ (B.rho I).Has (P.rho v) := by
  simp only [low_coverCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one,Fr.vadd,Fr.vmul,Fr.vdiv,
    Fr.vsub] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,ho⟩,ha⟩,hz⟩,ht⟩,hr⟩,hs⟩,hp⟩,hl⟩,hd⟩,hH⟩,HH⟩,hq⟩,qq⟩,op⟩ := ok
  obtain ⟨pf,rho⟩ := mass_mem e u hm
  simp only [massCheck,Bool.and_eq_true] at hm
  have h := hm.1.1.1.1
  have g := geometry e u h
  have price := rampBid_ok e u h ho
  have q := g.q
  rw [(P.coord_eq v).1] at q
  refine ⟨⟨?_,g.dh.2.trans hd,Span.positive_ok (a := Span.pt C.Hlo) hH,
    g.H.widen (b := ⟨C.Hlo,C.Hhi⟩) HH,Span.positive_ok (a := Span.pt C.qlo) hq,
    q.widen (b := ⟨C.qlo,C.qhi⟩) qq,price.trans op⟩,rho⟩
  simp only [rampCheck,Bool.and_eq_true] at h
  have hb := h.1.1.1.1.1.1
  have hv := u.pos
  have hda := P.da.le.trans u.start
  have z := g.z.widen (b := ⟨C.cost.lo,C.cost.hi⟩) hz
  refine ⟨z.1,z.2,ht,?_,?_,pf.2.trans hp,?_⟩
  · rw [P.A_one hv hda,one_mul]
    exact (sub_le_sub ((sub_le_sub_left z.1 _).trans (le_max_right _ _)) g.dh.1).trans
      ((le_max_right _ _).trans hr)
  · have h1 : 1 < B.l := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
    have hf := factor_le h1 e.rank.1
    rw [factor,Fr.vdiv,Fr.vnat,Fr.vnat] at hf
    rw [P.signed_canonical hv hda,div_right_comm]
    exact (div_le_div₀ (Fr.nn _) hf (Span.positive_ok h.1.2) g.D.1).trans
      (le_sub_iff_add_le.mpr hs)
  · rw [P.A_one hv hda,one_mul]
    have hh := height_lower e hb v
    exact (mul_le_mul price (div_le_div₀ C.cost.hi.nn z.2 (Span.positive_ok ha) hh)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le) o.price.nn).trans hl

end AllColours.Bounded.Block
