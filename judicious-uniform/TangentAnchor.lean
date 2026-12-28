module

public import TangentFrame

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

structure Anchor where
  c : Fr
  steep : Span
  budget : Span

variable {r : ℕ} {a b d w : ℝ} {P : Data r a b d w} {B : Block} {A : Anchor}

def anchorDen (B : Block) (c : Fr) :=
  let one := Span.nat 1
  one.sub (B.odds.mul (one.sub (one.div (B.power (Span.pt c)))))

def anchorCheck (B : Block) (A : Anchor) :=
  let C := Span.pt A.c
  let U := C.mul B.odds
  B.valid && B.steepCheck A.c && (B.steepBox A.c).inside A.steep &&
  !( (Fr.nat B.l).le U.hi) && (B.power C).positive &&
  (B.anchorDen A.c).positive &&
  A.budget.lo.le ((B.decPow U).div (B.anchorDen A.c)).lo &&
  B.odds.hi.le (Fr.nat 1) &&
  chordQ B.h (Fr.nat 0) A.c B.odds.lo A.budget.hi &&
  chordQ B.h (Fr.nat 0) A.c B.odds.hi A.budget.hi

structure Anchored (A : Anchor) (P : Data r a b d w) : Prop where
  join : Data.coord r a b d = -A.c.val
  slope : A.steep.Has (steep r a b d)
  budget : A.budget.Has (Large.tau0 r a b d)

theorem anchor_ok (e : B.Fits P) (hc : Data.coord r a b d = -A.c.val) (ok : B.anchorCheck A) :
    Anchored A P := by
  simp only [anchorCheck,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    Fr.vle,not_le,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb,hs⟩,hs'⟩,hu⟩,hp⟩,hd⟩,hlo⟩,hu'⟩,hl⟩,hr⟩ := ok
  refine ⟨hc,(steep_mem e hb hc hs).widen hs',?_⟩
  have hod := odds_mem e hb
  have h0 := div_pos P.hb P.ha
  have h1 : b/a < 1 := (div_lt_one P.ha).mpr (by linarith [P.hb,(le_div_iff₀ P.hb).mp P.lo])
  constructor
  · have hW := pow_mem e hb (Span.point A.c)
    have hu0 : 1 ≤ scaled r A.c.val :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg A.c.nn P.rank_pos.le))
    have hW0 := zero_lt_one.trans_le hu0
    have hy := Span.one.sub (Span.one.div hW hp) (div_le_self zero_le_one hu0)
    have hD := Span.one.sub (hod.mul hy) (show b/a*(1-1/scaled r A.c.val) ≤ 1 by
      apply (mul_le_of_le_one_right h0.le (sub_le_self _ (by positivity))).trans h1.le)
    have he := (dec_mem e hb ((Span.point A.c).mul hod) hu).div hD hd
    rw [P.curve_eq P.di.2,hc,curve,neg_mul,neg_neg,
      show 1-b/a+b/a/scaled r A.c.val = 1-b/a*(1-1/scaled r A.c.val) by ring]
    exact hlo.trans he.1
  · have hhr := P.rank_pos.trans_le (Nat.cast_le.mpr e.rank.2)
    have hh : (Fr.nat 0).val-A.c.val < B.h := by
      rw [Fr.vnat,Nat.cast_zero]; linarith [A.c.nn]
    have hh' : Data.coord r a b d = (Fr.nat 0).val-A.c.val := by simpa using hc
    obtain ⟨h2,h3⟩ := chordQ_ok hhr hh (hod.1.trans (hod.2.trans hu')) hl
    obtain ⟨h4,h5⟩ := chordQ_ok hhr hh hu' hr
    have he := P.curve_cell e.rank.2 P.di le_rfl P.di (.inl ⟨le_rfl,P.da.le⟩)
      hh' hod h2 h4 h3 h5
    exact (show P.clock.τ d = Large.tau0 r a b d from ite_eq_right (lt_irrefl d)).symm.trans_le he

end AllColours.Bounded.Block
