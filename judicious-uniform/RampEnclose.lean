module

public import RampPrice

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def coverCheck (B : Block) (I : Piece) (o : Offer) (C : Right) :=
  let c := C.cost
  B.massCheck I && B.rightCheck I o && B.probA.positive &&
  (B.z I).inside ⟨c.lo,c.hi⟩ && c.hi.le (Fr.nat 1) &&
  (((Fr.nat 1).sub c.lo).sub (B.dh I).lo).le c.rem &&
  (((factor B.l).div (B.rightD I).lo).add c.cm).le c.cp &&
  (B.pref I).hi.le c.B &&
  (o.price.mul (c.hi.div B.probA.lo)).le c.late &&
  (B.dh I).hi.le C.dh && (Span.pt C.Hlo).positive &&
  (B.H I).inside ⟨C.Hlo,C.Hhi⟩ && (Span.pt C.qlo).positive &&
  (B.q I).inside ⟨C.qlo,C.qhi⟩ && o.price.le C.price

theorem cover_sound {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {I : Piece} {o : Offer} {C : Right}
    (e : B.Fits P) (u : OnPiece I P v) (ok : B.coverCheck I o C) :
    C.Covers P (Large.price P.clock) v ∧ (B.rho I).Has (P.rho v) := by
  simp only [coverCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one,Fr.vadd,Fr.vmul,Fr.vdiv,
    Fr.vsub] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,ho⟩,ha⟩,hz⟩,ht⟩,hr⟩,hs⟩,hp⟩,hl⟩,hd⟩,hH⟩,HH⟩,hq⟩,qq⟩,op⟩ := ok
  obtain ⟨pf,rho⟩ := mass_mem e u hm
  simp only [massCheck,Bool.and_eq_true] at hm
  have h := hm.1.1.1.1
  have g := geometry e u h
  have price := ramp_price e u h ho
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
    have hh := (prob_mem e hb).1.trans (u.start.trans (P.clock.above v hv))
    exact (mul_le_mul price (div_le_div₀ C.cost.hi.nn z.2 (Span.positive_ok ha) hh)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le) o.price.nn).trans hl

end AllColours.Bounded.Block
