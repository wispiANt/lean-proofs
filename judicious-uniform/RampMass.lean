module

public import RampSpan

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def probA (B : Block) := (Span.nat 1).div ((Span.nat 1).add B.odds)
def trials (B : Block) : Span := ⟨Fr.nat (B.l-1),Fr.nat (B.h-1)⟩
def xi (B : Block) : Span := ⟨B.probA.lo.pow B.h,B.probA.hi.pow B.l⟩
def weightBox (B : Block) (I : Piece) := B.xi.div (B.Y I)
def correction (B : Block) (I : Piece) :=
  let one := Span.nat 1
  let gap := one.sub ((B.W I).mul (B.q I))
  ((((B.ranks.mul (B.t.sub one)).mul gap).add ((Span.nat 2).mul I.s))).div
    ((B.q I).mul (B.rightD I))
def mstar (B : Block) (I : Piece) :=
  let one := Span.nat 1
  let j := B.theta I
  ((one.add (B.correction I)).add (B.trials.mul (one.sub j))).add
    ((B.trials.mul j).mul (B.weightBox I))
def prefDen (B : Block) (I : Piece) :=
  ((B.q I).mul (B.mstar I)).mul (B.relative I)
def pref (B : Block) (I : Piece) := ((Span.nat 1).add B.t).div (B.prefDen I)
def heightRatio (B : Block) (I : Piece) :=
  (Span.nat 1).add (((I.s.div B.ranks).add (B.gap I)).div B.t)
def ratioPow (B : Block) (I : Piece) : Span :=
  ⟨(B.heightRatio I).lo.pow (B.l-1),(B.heightRatio I).hi.pow (B.h-1)⟩
def rho (B : Block) (I : Piece) :=
  (((B.ratioPow I).mul (B.Y I)).mul (B.mstar I)).div (B.ranks.mul (B.T I))
def massCheck (B : Block) (I : Piece) :=
  B.rampCheck I && (B.Y I).positive && ((B.q I).mul (B.rightD I)).positive &&
  (B.prefDen I).positive && (B.ranks.mul (B.T I)).positive

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block} {I : Piece}

lemma prob_mem (e : B.Fits P) (ok : B.valid) : B.probA.Has a := by
  have ha := P.ha
  have hb := P.hb
  have he : a = 1/(1+b/a) := by
    rw [eq_div_iff (by positivity)]; field_simp; linarith [P.sum]
  rw [he]
  apply Span.one.div (Span.one.add (odds_mem e ok))
  rw [pos_iff]
  simp only [Span.add,Fr.vadd,Span.nat,Span.pt,Fr.vnat,Nat.cast_one]
  linarith [B.odds.lo.nn]

lemma trials_mem (e : B.Fits P) : B.trials.Has (↑(r-1:ℕ):ℝ) := by
  simp only [trials,Span.Has,mem_Icc,Fr.vnat,Nat.cast_le]
  exact ⟨Nat.sub_le_sub_right e.rank.1 1,Nat.sub_le_sub_right e.rank.2 1⟩

lemma xi_mem (e : B.Fits P) (ok : B.valid) : B.xi.Has (a^r) := by
  have h := prob_mem e ok
  simp only [xi,Span.Has,mem_Icc,Fr.vpow]
  exact ⟨(pow_le_pow_left₀ B.probA.lo.nn h.1 _).trans
    (pow_le_pow_of_le_one P.ha.le P.ap.2.le e.rank.2),
    (pow_le_pow_of_le_one P.ha.le P.ap.2.le e.rank.1).trans
      (pow_le_pow_left₀ P.ha.le h.2 _)⟩

lemma m_mem (e : B.Fits P) (u : OnPiece I P v) (ok : B.massCheck I) :
    (B.mstar I).Has (P.mstar v) := by
  simp only [massCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hr,hy⟩,hd⟩,_⟩,_⟩ := ok
  have g := geometry e u hr
  have hb : B.valid := by simp only [rampCheck,Bool.and_eq_true] at hr; exact hr.1.1.1.1.1.1
  have hw : (B.weightBox I).Has (weight r a b d v) := by
    rw [P.right_weight u.pos u.start,← P.canonical_y u.pos u.start]
    exact (xi_mem e hb).div g.Y hy
  have hn := trials_mem e
  have hu : Q r (Data.coord r a b v) ≤ 1 := sub_le_self _ (div_nonneg u.coord.nn P.rank_pos.le)
  have h1 := (Span.one.sub (g.W.mul g.q)
    ((mul_le_of_le_one_right g.W.nn hu).trans (pow_le_one₀ g.q.nn hu)))
  have ht := ((rank_mem e).mul (e.odds.sub Span.one (by linarith [P.lo]))).mul h1
  have hc := (ht.add (Span.two.mul u.coord)).div (g.q.mul g.D) hd
  have h2 : slope a w v/(P.clock.h v/v) ≤ 1 :=
    div_le_one_of_le₀ ((P.sn v).2.trans ((one_le_div u.pos.1).mpr (P.above v))) g.rel.nn
  rw [P.right_mstar u.pos u.start]
  exact ((Span.one.add hc).add (hn.mul (Span.one.sub g.theta h2))).add ((hn.mul g.theta).mul hw)

lemma ratio_mem (e : B.Fits P) (u : OnPiece I P v) (hb : B.valid) (g : Geometry B I P v) :
    (B.ratioPow I).Has ((P.clock.h v/a)^(r-1)) := by
  have ht : B.t.positive := by simp only [valid,Bool.and_eq_true] at hb; exact hb.2
  have ha := P.ha
  have hr := P.rank_pos
  have hh := P.hb
  have he : (B.heightRatio I).Has (P.clock.h v/a) := by
    have h := Span.one.add (((u.coord.div (rank_mem e) (rank_pos hb)).add g.gap).div e.odds ht)
    rwa [show 1+(Data.coord r a b v/r+(P.clock.h v-v)/b)/(a/b) = P.clock.h v/a by
      unfold Data.coord; field_simp; ring] at h
  have h1 : 1 ≤ P.clock.h v/a := (one_le_div ha).mpr (u.start.trans (P.above v))
  simp only [ratioPow,Span.Has,mem_Icc,Fr.vpow]
  exact ⟨(pow_le_pow_left₀ (Fr.nn _) he.1 _).trans
    (pow_le_pow_right₀ h1 (Nat.sub_le_sub_right e.rank.1 1)),
    (pow_le_pow_right₀ h1 (Nat.sub_le_sub_right e.rank.2 1)).trans
      (pow_le_pow_left₀ he.nn he.2 _)⟩

theorem mass_mem (e : B.Fits P) (u : OnPiece I P v) (ok : B.massCheck I) :
    (B.pref I).Has (P.pref v) ∧ (B.rho I).Has (P.rho v) := by
  have hm := m_mem e u ok
  simp only [massCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hr,_⟩,_⟩,hd⟩,hp⟩ := ok
  have g := geometry e u hr
  have hb : B.valid := by simp only [rampCheck,Bool.and_eq_true] at hr; exact hr.1.1.1.1.1.1
  rw [P.pref_eq u.pos,P.right_rho u.pos u.start,← P.canonical_y u.pos u.start]
  exact ⟨(Span.one.add e.odds).div ((g.q.mul hm).mul g.rel) hd,
    (((ratio_mem e u hb g).mul g.Y).mul hm).div ((rank_mem e).mul g.T) hp⟩

end AllColours.Bounded.Block
