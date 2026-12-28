module

public import FlatPriceBox

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def flatCheck (B : Block) (X : Span) (o : Offer) (c : Costs) :=
  let z := B.etaBox X
  B.valid && B.height.positive && B.leftCheck X.lo o &&
  z.inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  ((Fr.nat 1).sub c.lo).le c.rem &&
  ((B.signedHi X).add c.cm).le c.cp &&
  (B.prefHi X).le c.B &&
  (o.price.mul (c.hi.div B.height.lo)).le c.late

theorem flat_sound {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w}
    {B : Block} {X : Span} {o : Offer} {c : Costs}
    (e : B.Fits P) (hx : X.Has x) (he : Data.coord r a b v = -x)
    (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) (ok : B.flatCheck X o c) :
    c.Covers P (Large.price P.clock) v := by
  simp only [flatCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one,Fr.vadd,Fr.vmul,Fr.vdiv,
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
    exact (mul_le_mul (price_mem e hb hx he hv hd price)
      (div_le_div₀ c.hi.nn hz'.2 (Span.positive_ok hh) hh'.1)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le) o.price.nn).trans hl

end AllColours.Bounded.Block
