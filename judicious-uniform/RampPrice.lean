module

public import RampMass

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block} {I : Piece} {o : Offer}

def N (B : Block) (I : Piece) := (Fr.nat (B.h-1)).mul ((B.T I).hi.div (B.q I).lo)
def rightCheck (B : Block) (I : Piece) (o : Offer) :=
  B.odds.hi.le (Fr.nat 1) &&
  chordQ B.h I.s.lo (Fr.nat 0) B.odds.lo o.tau &&
  chordQ B.h I.s.lo (Fr.nat 0) B.odds.hi o.tau &&
  priceQ (B.N I) o.tau o.root o.price

theorem ramp_price (e : B.Fits P) (u : OnPiece I P v) (ok : B.rampCheck I)
    (price : B.rightCheck I o) : Large.price P.clock v ≤ o.price.val := by
  have g := geometry e u ok
  simp only [rampCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hb,_⟩,_⟩,hq⟩,_⟩,_⟩,_⟩ := ok
  simp only [rightCheck,Bool.and_eq_true] at price
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := price
  rw [Fr.vle,Fr.vnat,Nat.cast_one] at h1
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
  have hN : Entropy.scale (r-1) v ≤ (B.N I).val := by
    have hu : 1 ≤ v/(1-v) := (one_le_div hv1).mpr (by linarith [u.start,P.toSplit.floor])
    rw [Entropy.scale,max_eq_right hu,N,Fr.vmul,Fr.vdiv,Fr.vnat,
      show v/(1-v) = (v/b)/((1-v)/b) by field_simp]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le_sub_right e.rank.2 1))
      (div_le_div₀ (Fr.nn _) g.T.2 (Span.positive_ok hq) hq'.1)
      (div_nonneg g.T.nn hq'.nn) (by positivity)
  have hp : 0 < (B.N I).val := by
    apply lt_of_lt_of_le _ hN
    exact mul_pos (by exact_mod_cast (show 0 < r-1 by have := P.rank; omega))
      (zero_lt_one.trans_le (le_max_left _ _))
  exact priceQ_ok hv hN hp ht h4

end AllColours.Bounded.Block
