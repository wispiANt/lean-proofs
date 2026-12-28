module

public import LowPrice
public import RampPrice

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def leftOdds (B : Block) (X : Span) := (B.TL X).div (B.QL X)
def rightOdds (B : Block) (I : Piece) := (B.T I).div (B.q I)
def flatBid (B : Block) (X : Span) (o : Bid) :=
  B.odds.hi.le (Fr.nat 1) &&
  chordQ B.h (Fr.nat 0) X.lo B.odds.lo o.tau &&
  chordQ B.h (Fr.nat 0) X.lo B.odds.hi o.tau &&
  o.plan.check (B.h-1) o.tau o.price (B.leftOdds X)
def tangBid (B : Block) (A : Anchor) (X : Span) (U : Decay) (o : Bid) :=
  ((A.budget.mul U.factor).hi.lo (Fr.nat 1)).le o.tau &&
  o.plan.check (B.h-1) o.tau o.price (B.leftOdds X)
def rampBid (B : Block) (I : Piece) (o : Bid) :=
  B.odds.hi.le (Fr.nat 1) &&
  chordQ B.h I.s.lo (Fr.nat 0) B.odds.lo o.tau &&
  chordQ B.h I.s.lo (Fr.nat 0) B.odds.hi o.tau &&
  o.plan.check (B.h-1) o.tau o.price (B.rightOdds I)

variable {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block}
    {X : Span} {A : Anchor} {U : Decay} {I : Piece} {o : Bid}

lemma leftOdds_mem (e : B.Fits P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) :
    (B.leftOdds X).Has (v/(1-v)) := by
  have hq := q_mem e hb hx he
  rw [(P.coord_eq v).1] at hq
  have hh : (B.QL X).positive := by
    rw [pos_iff]
    simp only [QL,Span.add,Span.nat,Span.pt,Fr.vadd,Fr.vnat,Nat.cast_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Fr.nn _)
  rw [← div_div_div_cancel_right₀ P.hb.ne']
  exact (t_mem e hb hx he hv.1).div hq hh

lemma flatBid_ok (e : B.Fits P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v)
    (ok : B.flatBid X o) : least P.clock v ≤ o.price.val := by
  simp only [flatBid,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨hu,hl⟩,hr⟩,hp⟩ := ok
  let z := a-b*X.lo.val/r
  have hb' := P.hb
  have hh := P.rank_pos
  have hz : z ≤ a := sub_le_self _ (div_nonneg (mul_nonneg hb'.le X.lo.nn) hh.le)
  have hlv : v ≤ z := by
    rw [Data.coord,← mul_div_assoc,div_eq_iff hb'.ne'] at he
    unfold z
    rw [le_sub_comm,div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hx.1 hb'.le]
  have hc : Data.coord r a b z = (Fr.nat 0).val-X.lo.val := by
    simp only [Data.coord,z,Fr.vnat,Nat.cast_zero]
    field_simp
    ring
  have ht := hh.trans_le (Nat.cast_le.mpr e.rank.2)
  have hs : (Fr.nat 0).val-X.lo.val < B.h := by
    rw [Fr.vnat,Nat.cast_zero]
    linarith [X.lo.nn]
  have ho := odds_mem e hb
  obtain ⟨l1,l2⟩ := chordQ_ok ht hs (ho.1.trans (ho.2.trans hu)) hl
  obtain ⟨r1,r2⟩ := chordQ_ok ht hs hu hr
  have h := P.curve_cell e.rank.2 hv hd ⟨hv.1.trans_le hlv,hz.trans_lt P.ap.2⟩
    (.inl ⟨hlv,hz⟩) hc ho l1 r1 l2 r2
  exact Plan.sound (by have := P.rank; omega) (Nat.sub_le_sub_right e.rank.2 1)
    hv h (leftOdds_mem e hb hx he hv) hp

lemma tangBid_ok (e : B.Fits P) (g : Anchored A P) (hb : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d)
    (hy : B.yCheck A X U) (ok : B.tangBid A X U o) : least P.clock v ≤ o.price.val := by
  simp only [tangBid,Bool.and_eq_true,Fr.vle,Fr.vlo,Fr.vnat,Nat.cast_one] at ok
  simp only [yCheck,Bool.and_eq_true] at hy
  have ht := le_min (tau_mem g hx he hl hy.1.1).2 (P.clock.budget v hv).2
  exact Plan.sound (by have := P.rank; omega) (Nat.sub_le_sub_right e.rank.2 1)
    hv (ht.trans ok.1) (leftOdds_mem e hb hx he hv) ok.2

lemma rampBid_ok (e : B.Fits P) (u : OnPiece I P v) (h : B.rampCheck I)
    (ok : B.rampBid I o) : least P.clock v ≤ o.price.val := by
  have g := geometry e u h
  simp only [rampCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,_⟩,_⟩,hq⟩,_⟩,_⟩,_⟩ := h
  simp only [rampBid,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ok
  have hv := u.pos
  have hv1 := sub_pos.mpr hv.2
  have hr := P.rank_pos
  have hb' := P.hb
  have hl : I.s.lo.val ≤ Data.coord r a b v := u.coord.1
  let z := a+b*I.s.lo.val/r
  have ha : a ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg hb'.le I.s.lo.nn) hr.le)
  have hz : z ≤ v := by
    rw [Data.coord,← mul_div_assoc,le_div_iff₀ hb'] at hl
    unfold z
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hr]
    linarith
  have he : Data.coord r a b z = I.s.lo.val-(Fr.nat 0).val := by
    simp only [Data.coord,z,Fr.vnat,Nat.cast_zero]
    field_simp
    ring
  have hh := hr.trans_le (Nat.cast_le.mpr e.rank.2)
  have hs : I.s.lo.val-(Fr.nat 0).val < B.h := by
    have ht := (P.coord_eq v).1
    have hm : Data.coord r a b v < r := (div_lt_one hr).mp
      (by rw [Q] at ht; linarith [div_pos hv1 hb'])
    linarith [Fr.nn (Fr.nat 0),(Nat.cast_le.mpr e.rank.2 : (r:ℝ) ≤ B.h)]
  have ho := odds_mem e hb
  obtain ⟨l1,l2⟩ := chordQ_ok hh hs (ho.1.trans (ho.2.trans h1)) h2
  obtain ⟨r1,r2⟩ := chordQ_ok hh hs h1 h3
  have ht := P.curve_cell e.rank.2 hv (P.da.le.trans u.start)
    ⟨P.ha.trans_le ha,hz.trans_lt hv.2⟩ (.inr ⟨ha,hz⟩) he ho l1 r1 l2 r2
  have hq' := g.q
  rw [(P.coord_eq v).1] at hq'
  have hm := g.T.div hq' hq
  rw [div_div_div_cancel_right₀ hb'.ne'] at hm
  exact Plan.sound (by have := P.rank; omega) (Nat.sub_le_sub_right e.rank.2 1) hv ht hm h4

end AllColours.Bounded.Block
