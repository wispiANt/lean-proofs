module

public import FlatCoordinates

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded

structure Block where
  l : ℕ
  h : ℕ
  t : Span
  e : Fr

namespace Block
variable {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block} {X : Span}

structure Fits (B : Block) (P : Data r a b d w) : Prop where
  rank : B.l ≤ r ∧ r ≤ B.h
  odds : B.t.Has (a/b)
  width : w = b*B.e.val/r

def ranks (B : Block) : Span := ⟨Fr.nat B.l,Fr.nat B.h⟩
def odds (B : Block) := (Span.nat 1).div B.t

def etaBox (B : Block) (X : Span) :=
  (((Span.pt B.e).div (Span.nat 2)).add X).div (B.ranks.add X)

def power (B : Block) (X : Span) : Span :=
  ⟨((Fr.nat 1).add (X.lo.div (Fr.nat B.l))).pow B.l,
   ((Fr.nat 1).add (X.hi.div (Fr.nat B.h))).pow B.h⟩

def denom (B : Block) (X : Span) :=
  (Span.nat 1).add ((B.t.sub (Span.nat 1)).mul (B.power X))

def height (B : Block) :=
  let one := Span.nat 1
  (one.div (one.add B.odds)).add
    ((Span.pt B.e).div (((one.add B.t).mul B.ranks).mul (Span.nat 2)))

def valid (B : Block) := decide (1 < B.l) && B.t.positive

lemma rank_mem (e : B.Fits P) : B.ranks.Has r := by
  simpa only [ranks,Span.Has,Fr.vnat,mem_Icc,Nat.cast_le] using
    (show (B.l:ℝ) ≤ r ∧ (r:ℝ) ≤ B.h from ⟨by exact_mod_cast e.rank.1,by exact_mod_cast e.rank.2⟩)

lemma pow_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x) :
    (B.power X).Has (scaled r x) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [power,Span.Has,mem_Icc,Fr.vpow,Fr.vadd,Fr.vdiv,Fr.vnat,Nat.cast_one]
  have hl : 0 < B.l := by omega
  have hr : 0 < r := by have := P.rank; omega
  exact ⟨scaled_mono hl e.rank.1 (by linarith [X.lo.nn,Nat.cast_pos (α := ℝ) |>.mpr hl]) hx.1,
    scaled_mono hr e.rank.2 (by linarith [P.rank_pos,hx.nn]) hx.2⟩

lemma denom_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) :
    (B.denom X).Has (D r (a/b) (Data.coord r a b v)) := by
  rw [Data.d_flat he]
  exact Span.one.add ((e.odds.sub Span.one (by linarith [P.lo])).mul (pow_mem e ok hx))

lemma pos_iff (Z : Span) : Z.positive ↔ 0 < Z.lo.val := by
  rw [Span.positive,Bool.not_eq_true',← Bool.not_eq_true,Fr.vle,Fr.vnat,Nat.cast_zero,not_le]

lemma eta_mem (e : B.Fits P) (ok : B.valid) (hx : X.Has x)
    (he : Data.coord r a b v = -x) (hv : v ∈ Ioo (0:ℝ) 1) (ha : v ≤ a) :
    (B.etaBox X).Has (eta P.clock v) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hn : 0 < (B.l:ℝ) := by exact_mod_cast (show 0 < B.l by omega)
  rw [P.flat_eta e.width hv he ha]
  exact (((Span.point _).div Span.two (by decide)).add hx).div ((rank_mem e).add hx)
    ((pos_iff _).mpr (by simp only [Span.add,ranks,Fr.vadd,Fr.vnat]; linarith [X.lo.nn]))

lemma odds_mem (e : B.Fits P) (ok : B.valid) : B.odds.Has (b/a) := by
  simp only [valid,Bool.and_eq_true] at ok
  simpa only [odds,one_div,inv_div] using Span.one.div e.odds ok.2

lemma height_mem (e : B.Fits P) (ok : B.valid) (ha : v ≤ a) :
    B.height.Has (P.clock.h v) := by
  have h0 := odds_mem e ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hn : 0 < (B.l:ℝ) := by exact_mod_cast (show 0 < B.l by omega)
  have ha' := P.ha
  have hb := P.hb
  have hr := P.rank_pos
  have he : a = 1/(1+b/a) := by
    rw [eq_div_iff (by positivity)]; field_simp; linarith [P.sum]
  have hw : w/2 = B.e.val/((1+a/b)*r*2) := by
    rw [e.width,show 1+a/b = 1/b by field_simp; linarith [P.sum]]
    field_simp
  rw [show P.clock.h v = a+w/2 from (P.left ha).1,hw]
  apply Span.Has.add
  · rw [he]
    apply Span.one.div (Span.one.add h0)
    rw [pos_iff]
    simp only [Span.add,Fr.vadd,Span.nat,Span.pt,Fr.vnat,Nat.cast_one]
    linarith [B.odds.lo.nn]
  · apply (Span.point B.e).div (((Span.one.add e.odds).mul (rank_mem e)).mul Span.two)
    rw [pos_iff]
    have := B.t.lo.nn
    simp only [Span.mul,Span.add,Fr.vmul,Fr.vadd,ranks,Span.nat,Span.pt,Fr.vnat,Nat.cast_one]
    positivity

end Block
end AllColours.Bounded
