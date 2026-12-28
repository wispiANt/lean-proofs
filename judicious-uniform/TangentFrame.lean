module

public import TangentCoordinates

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
variable {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block} {X : Span}

def decPow (B : Block) (X : Span) : Span :=
  ⟨((Fr.nat 1).sub (X.hi.div (Fr.nat B.l))).pow B.l,
   ((Fr.nat 1).sub (X.lo.div (Fr.nat B.h))).pow B.h⟩

lemma dec_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (hh : X.hi.val < B.l) : (B.decPow X).Has (scaled r (-x)) := by
  have hl := e.rank.1
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hl' : 0 < B.l := by omega
  have hp : 0 < (B.l:ℝ) := by exact_mod_cast hl'
  have h0 := base_pos hp (by linarith : -(B.l:ℝ) < -X.hi.val)
  have ht : (B.l:ℝ) ≤ B.h := by exact_mod_cast hl.trans e.rank.2
  have hp' := base_pos (hp.trans_le ht) (by linarith [hx.1,hx.2] : -(B.h:ℝ) < -X.lo.val)
  have h1 := scaled_mono hl' hl (by linarith : -(B.l:ℝ) < -X.hi.val) (neg_le_neg hx.2)
  have h2 := scaled_mono (hl'.trans_le hl) e.rank.2
    (by linarith [hx.2,(Nat.cast_le.mpr hl : (B.l:ℝ) ≤ r)] : -(r:ℝ) < -x) (neg_le_neg hx.1)
  simp only [neg_div,← sub_eq_add_neg] at h0 hp'
  simp only [decPow,Span.Has,mem_Icc,Fr.vpow,Fr.vsub,Fr.vnat,Nat.cast_one,Fr.vdiv,
    max_eq_right h0.le,max_eq_right hp'.le]
  simpa only [scaled,neg_div,← sub_eq_add_neg] using And.intro h1 h2

def QL (B : Block) (X : Span) := (Span.nat 1).add (X.div B.ranks)
def TL (B : Block) (X : Span) := B.t.sub (X.div B.ranks)

lemma rank_pos (ok : B.valid) : B.ranks.positive := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [pos_iff]
  simp only [ranks,Fr.vnat]
  exact_mod_cast (show 0 < B.l by omega)

lemma q_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (hc : Data.coord r a b v = -x) : (B.QL X).Has (Q r (Data.coord r a b v)) := by
  rw [Q,hc,neg_div,sub_neg_eq_add]
  exact Span.one.add (hx.div (rank_mem e) (rank_pos ok))

lemma t_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (hc : Data.coord r a b v = -x) (hv : 0 < v) : (B.TL X).Has (v/b) := by
  have he := (P.coord_eq v).2
  rw [hc,neg_div,← sub_eq_add_neg] at he
  rw [← he]
  exact e.odds.sub (hx.div (rank_mem e) (rank_pos ok)) (by linarith [div_pos hv P.hb])

def steepBox (B : Block) (c : Fr) :=
  let u := Span.pt c
  ((Span.nat 1).div (B.TL u)).sub ((Span.nat 1).div ((B.QL u).mul (B.denom u)))

def steepCheck (B : Block) (c : Fr) :=
  (B.TL (Span.pt c)).positive && ((B.QL (Span.pt c)).mul (B.denom (Span.pt c))).positive

lemma steep_mem {c : Fr} (e : B.Fits P) (ok : B.valid) (hc : Data.coord r a b d = -c.val)
    (hs : B.steepCheck c) : (B.steepBox c).Has (steep r a b d) := by
  simp only [steepCheck,Bool.and_eq_true] at hs
  rw [P.steep_eq]
  have hh := P.steep_nn
  rw [P.steep_eq] at hh
  exact (Span.one.div (t_mem e ok (Span.point _) hc P.dp) hs.1).sub
    (Span.one.div ((q_mem e ok (Span.point _) hc).mul (denom_mem e ok (Span.point _) hc)) hs.2)
    (sub_nonneg.mp hh)

def Mbox (B : Block) (X S : Span) := ((Span.nat 1).div (B.TL X)).sub S

lemma M_mem {S : Span} (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d)
    (hs : S.Has (steep r a b d)) (ht : (B.TL X).positive) :
    (B.Mbox X S).Has (M r a b d v) := by
  have hh : 0 < M r a b d v := by
    have hq : 0 < Q r (Data.coord r a b v) := (div_pos (sub_pos.mpr hv.2) P.hb).trans_eq
      (P.coord_eq v).1.symm
    exact pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hv.2) (P.sp hv)).trans_eq
      (P.tangent_speed hv hl)) (mul_pos P.rank_pos hq).le
  exact (Span.one.div (t_mem e ok hx he hv.1) ht).sub hs (sub_nonneg.mp hh.le)

end AllColours.Bounded.Block
