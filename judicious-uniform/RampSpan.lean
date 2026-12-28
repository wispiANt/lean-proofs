module

public import TiltSpan

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

structure Piece where
  s : Span
  ramp : Bool

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block} {I : Piece}

structure OnPiece (I : Piece) (P : Data r a b d w) (v : ℝ) : Prop where
  pos : v ∈ Ioo (0:ℝ) 1
  start : a ≤ v
  coord : I.s.Has (Data.coord r a b v)
  branch : if I.ramp then v ≤ a+w else a+w ≤ v

def dh (B : Block) (I : Piece) :=
  if I.ramp then I.s.div (Span.pt B.e) else Span.nat 1

def gap (B : Block) (I : Piece) :=
  let u := (Span.pt B.e).sub I.s
  if I.ramp then (u.mul u).div (((Span.nat 2).mul (Span.pt B.e)).mul B.ranks)
  else Span.nat 0

def q (B : Block) (I : Piece) := (Span.nat 1).sub (I.s.div B.ranks)
def T (B : Block) (I : Piece) := B.t.add (I.s.div B.ranks)
def W (B : Block) (I : Piece) := B.decPow I.s
def rightD (B : Block) (I : Piece) :=
  (Span.nat 1).add ((B.t.sub (Span.nat 1)).mul (B.W I))
def H (B : Block) (I : Piece) := tiltRange B.t (B.W I)
def Y (B : Block) (I : Piece) := yRange B.t (B.W I)
def relative (B : Block) (I : Piece) :=
  (Span.nat 1).add ((B.gap I).div (B.T I))
def theta (B : Block) (I : Piece) := (B.dh I).div (B.relative I)
def z (B : Block) (I : Piece) := (B.gap I).div (B.q I)

def rampCheck (B : Block) (I : Piece) :=
  B.valid && (Span.pt B.e).positive && !((Fr.nat B.l).le I.s.hi) &&
  (B.q I).positive && (B.T I).positive && (B.rightD I).positive && (B.relative I).positive

structure Geometry (B : Block) (I : Piece) (P : Data r a b d w) (v : ℝ) : Prop where
  dh : (B.dh I).Has (slope a w v)
  gap : (B.gap I).Has ((P.clock.h v-v)/b)
  q : (B.q I).Has (Q r (Data.coord r a b v))
  T : (B.T I).Has (v/b)
  W : (B.W I).Has (Q r (Data.coord r a b v)^r)
  D : (B.rightD I).Has (AllColours.D r (a/b) (Data.coord r a b v))
  H : (B.H I).Has (Large.tilt0 r a b v)
  Y : (B.Y I).Has (y P.clock a v)
  rel : (B.relative I).Has (P.clock.h v/v)
  theta : (B.theta I).Has (slope a w v/(P.clock.h v/v))
  z : (B.z I).Has (eta P.clock v)

lemma gap_mem (e : B.Fits P) (u : OnPiece I P v) (hb : B.valid) (he : (Span.pt B.e).positive) :
    (B.dh I).Has (slope a w v) ∧ (B.gap I).Has ((P.clock.h v-v)/b) := by
  have h := u.branch
  have hv := u.coord
  unfold dh gap
  dsimp only
  split
  next hi =>
    rw [ite_eq_left hi] at h
    have hy := P.ramp_gap e.width (rfl : Data.coord r a b v = _) u.start h
    rw [hy.1,hy.2,sq]
    have he' : Data.coord r a b v ≤ B.e.val := by
      rw [Data.coord,← mul_div_assoc,div_le_iff₀ P.hb]
      rw [e.width] at h
      have hh := (le_div_iff₀ P.rank_pos).mp (show v-a ≤ b*B.e.val/r by linarith)
      linarith
    have hu := (Span.point B.e).sub hv he'
    refine ⟨hv.div (Span.point _) he,(hu.mul hu).div
      ((Span.two.mul (Span.point _)).mul (rank_mem e)) ?_⟩
    rw [pos_iff]
    have hm := Span.positive_ok (rank_pos hb)
    have ht := Span.positive_ok he
    change 0 < ((Fr.nat 2).mul B.e |>.mul B.ranks.lo).val
    change 0 < B.e.val at ht
    rw [Fr.vmul,Fr.vmul,Fr.vnat]
    positivity
  next hi =>
    rw [ite_eq_right hi] at h
    rw [(P.right h).2,show P.clock.h v = v from (P.right h).1,sub_self,zero_div]
    exact ⟨Span.one,Span.zero⟩

theorem geometry (e : B.Fits P) (u : OnPiece I P v) (ok : B.rampCheck I) :
    Geometry B I P v := by
  simp only [rampCheck,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Fr.vle,Fr.vnat,
    not_le] at ok
  obtain ⟨⟨⟨⟨⟨⟨hb,he⟩,hl⟩,hq⟩,ht⟩,_⟩,hr⟩ := ok
  obtain ⟨hs,hg⟩ := gap_mem e u hb he
  have hx := u.coord.div (rank_mem e) (rank_pos hb)
  have hv := u.pos
  have hp := sub_pos.mpr hv.2
  have hh := P.hb
  have hQ : (B.q I).Has (Q r (Data.coord r a b v)) := by
    have h : 0 < Q r (Data.coord r a b v) := (div_pos hp hh).trans_eq (P.coord_eq v).1.symm
    exact Span.one.sub hx (sub_nonneg.mp h.le)
  have hT : (B.T I).Has (v/b) := (P.coord_eq v).2 ▸ e.odds.add hx
  have hW : (B.W I).Has (Q r (Data.coord r a b v)^r) := by
    simpa only [scaled,neg_div,← sub_eq_add_neg,Q,W] using dec_mem e hb u.coord hl
  have hD := Span.one.add ((e.odds.sub Span.one (by linarith [P.lo])).mul hW)
  have h1 : Q r (Data.coord r a b v)^r ≤ 1 :=
    pow_le_one₀ hQ.nn (sub_le_self _ hx.nn)
  have hi := sharp_mem e.odds hW (by linarith [P.lo]) h1
  have hH : (B.H I).Has (Large.tilt0 r a b v) := by
    rw [P.tilt_eq hv]
    exact hi.1
  have hR : (B.relative I).Has (P.clock.h v/v) := by
    rw [P.relative hv]
    exact Span.one.add (hg.div hT ht)
  refine ⟨hs,hg,hQ,hT,hW,hD,hH,?_,hR,hs.div hR hr,?_⟩
  · rw [P.canonical_y hv u.start,P.tilt_eq hv]; exact hi.2
  · rw [(P.coord_eq v).1] at hQ
    have he' := hg.div hQ hq
    rwa [div_div_div_cancel_right₀ hh.ne'] at he'

end AllColours.Bounded.Block
