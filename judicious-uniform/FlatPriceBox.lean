module

public import FlatBlock

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
variable {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block} {X : Span}

structure Offer where
  tau : Fr
  root : Fr
  price : Fr

def leftCheck (B : Block) (u : Fr) (o : Offer) :=
  B.odds.hi.le (Fr.nat 1) &&
  chordQ B.h (Fr.nat 0) u B.odds.lo o.tau &&
  chordQ B.h (Fr.nat 0) u B.odds.hi o.tau &&
  priceQ (B.t.hi.mul (Fr.nat (B.h-1))) o.tau o.root o.price

lemma price_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v)
    {o : Offer} (price : B.leftCheck X.lo o) : Large.price P.clock v ≤ o.price.val := by
  simp only [leftCheck,Bool.and_eq_true] at price
  obtain ⟨⟨⟨hu,hl⟩,hr⟩,hp⟩ := price
  let z := a-b*X.lo.val/r
  have hb := P.hb
  have hh := P.rank_pos
  have hz : z ≤ a := sub_le_self _ (div_nonneg (mul_nonneg hb.le X.lo.nn) hh.le)
  have hlv : v ≤ z := by
    rw [Data.coord,← mul_div_assoc,div_eq_iff hb.ne'] at he
    unfold z
    rw [le_sub_comm,div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hx.1 hb.le]
  have hc : Data.coord r a b z = (Fr.nat 0).val-X.lo.val := by
    simp only [Data.coord,z,Fr.vnat,Nat.cast_zero]
    field_simp
    ring
  exact P.left_price e.odds.2 e.rank.2 hv ⟨hv.1.trans_le hlv,hz.trans_lt P.ap.2⟩ (hd.trans hlv) hlv hz
    hc (odds_mem e ok) (by simpa only [Fr.vle,Fr.vnat,Nat.cast_one] using hu)
    (t := o.tau) (z := o.root) (by simp only [Bool.and_eq_true,hl,hr,hp,and_self])

def signedHi (B : Block) (X : Span) :=
  ((Fr.nat B.l).div (Fr.nat (B.l-1))).div (B.denom X).lo

def prefHi (B : Block) (X : Span) :=
  (B.denom X).hi.div ((Fr.nat B.l).mul B.height.lo)

lemma den_pos (B : Block) (X : Span) : 0 < (B.denom X).lo.val := by
  have hn := ((B.t.sub (Span.nat 1)).mul (B.power X)).lo.nn
  simp only [denom,Span.add,Fr.vadd,Span.nat,Span.pt,Fr.vnat,Nat.cast_one]
  exact add_pos_of_pos_of_nonneg zero_lt_one hn

lemma signed_bound (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) :
    P.signed v/(↑(r-1:ℕ):ℝ) ≤ (B.signedHi X).val := by
  have hm := denom_mem e ok hx he
  have hr := e.rank.1
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hl := ok.1
  have hl' : (1:ℝ) < B.l := by exact_mod_cast hl
  have hr' : (B.l:ℝ) ≤ r := by exact_mod_cast hr
  rw [P.signed_canonical hv hd,div_right_comm,signedHi,Fr.vdiv,Fr.vdiv,Fr.vnat,Fr.vnat,
    Nat.cast_sub (by omega : 1 ≤ B.l),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have hp : 0 < (B.l:ℝ)-1 := by linarith
  apply div_le_div₀ (by positivity) _ (den_pos _ _) hm.1
  rw [div_le_div_iff₀ (by linarith : 0 < (r:ℝ)-1) hp]
  linarith

lemma pref_bound (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1)
    (hd : d ≤ v) (ha : v ≤ a) (hh : B.height.positive) :
    P.pref v ≤ (B.prefHi X).val := by
  have hm := denom_mem e ok hx he
  have hg := height_mem e ok ha
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hn : 0 < (B.l:ℝ) := by exact_mod_cast (show 0 < B.l by omega)
  rw [P.flat_pref hv hd ha,prefHi,Fr.vdiv,Fr.vmul,Fr.vnat]
  exact div_le_div₀ (Fr.nn _) hm.2 (mul_pos hn (Span.positive_ok hh))
    (mul_le_mul (Nat.cast_le.mpr e.rank.1) hg.1 B.height.lo.nn P.rank_pos.le)

end AllColours.Bounded.Block
