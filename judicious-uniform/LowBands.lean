module

public import LowMesh

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded.Block

structure LowLeftCell where
  offer : Bid
  cap : Costs
  start : Fr

structure LowWing where
  anchor : Anchor
  stop : Fr
  decay : Decay
  flat : Tree LowLeftCell
  tangent : Tree (LowLeftCell × Decay)

variable (B : Block) (W : LowWing)
def low_stopCheck :=
  let Y := B.yBox W.anchor (Span.pt W.stop) W.decay
  B.valid && W.anchor.c.le W.stop && B.yCheck W.anchor (Span.pt W.stop) W.decay &&
  B.t.hi.le ((B.t.lo.sub (nat 1)).mul Y.lo)

def low_wingCheck :=
  B.anchorCheck W.anchor && B.low_stopCheck W &&
  W.flat.all (fun x y c => c.start.le x && B.low_flatCheck ⟨x,y⟩ c.offer c.cap) (nat 0) W.anchor.c &&
  W.tangent.all (fun x y c => c.1.start.le x && B.low_tangCheck W.anchor ⟨x,y⟩ c.2 c.1.offer c.1.cap)
    W.anchor.c W.stop

def LowWing.cells := W.flat.items ++ W.tangent.items.map Prod.fst
def LowWing.costs := W.cells.map LowLeftCell.cap

variable {B W} {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w}

lemma low_stop_ok (e : B.Fits P) (g : Anchored W.anchor P) (ok : B.low_stopCheck W)
    (hz : P.z ≤ v) : -Data.coord r a b v ≤ W.stop.val := by
  simp only [low_stopCheck,Bool.and_eq_true,vle,vmul,vsub,vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨hb,hs⟩,hy⟩,ht⟩ := ok
  let z := a-b*W.stop.val/r
  have he : Data.coord r a b z = -W.stop.val := by
    have := P.hb
    have := P.rank_pos
    unfold Data.coord z
    field_simp
    ring
  have hl : z ≤ d := P.increasing.le_iff_le.mp (by rw [he,g.join]; exact neg_le_neg hs)
  suffices z ≤ P.z by linarith only [he,P.increasing.monotone (this.trans hz)]
  rcases le_or_gt z 0 with h|h
  · exact h.trans P.zi.1.le
  have hm := y_mem e g hb (Span.point _) he hl hy
  have hn : 0 ≤ a/b-1 := by linarith [P.lo]
  exact P.cut_lower ⟨h,(hl.trans_lt P.da).trans P.ap.2⟩
    (e.odds.2.trans (ht.trans (mul_le_mul
      (max_le hn (sub_le_sub_right e.odds.1 _)) hm.1 (Fr.nn _) hn)))

lemma low_wing_ok (e : B.Fits P) (hc : Data.coord r a b d = -W.anchor.c.val)
    (ok : B.low_wingCheck W) (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (ha : v ≤ a) :
    ∃ c ∈ W.cells, c.start.val ≤ -Data.coord r a b v ∧ c.cap.Covers P (least P.clock) v := by
  simp only [low_wingCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h,hz'⟩,hf⟩,ht⟩ := ok
  have g := anchor_ok e hc h
  have he := P.increasing.monotone ha
  have he' : Data.coord r a b a = 0 := by simp [Data.coord]
  let x := -Data.coord r a b v
  rcases le_total d v with hl|hl
  · have hx : x ∈ Icc (nat 0).val W.anchor.c.val := by
      rw [vnat,Nat.cast_zero]
      unfold x
      constructor <;> linarith [P.increasing.monotone hl]
    obtain ⟨c,hc',i,j,hij,hs⟩ := Tree.pick hf hx
    simp only [Bool.and_eq_true,vle] at hij
    exact ⟨c,List.mem_append_left _ hc',hij.1.trans hs.1,
      low_flat_sound e (show (⟨i,j⟩ : Span).Has x from hs) (neg_neg _).symm hv hl hij.2⟩
  · have hx : x ∈ Icc W.anchor.c.val W.stop.val :=
      ⟨by unfold x; linarith [P.increasing.monotone hl],low_stop_ok e g hz' hz⟩
    obtain ⟨c,hc',i,j,hij,hs⟩ := Tree.pick ht hx
    simp only [Bool.and_eq_true,vle] at hij
    exact ⟨c.1,List.mem_append_right _ (List.mem_map_of_mem hc'),hij.1.trans hs.1,
      low_tang_sound e g (show (⟨i,j⟩ : Span).Has x from hs) (neg_neg _).symm hv hl hz hij.2⟩

end AllColours.Bounded.Block
open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded.Block

variable (B : Block) (W : LowWing) (T : Tree LowTile) (G : Grid) (prec : ℕ)

def low_firstCheck :=
  W.cells.all fun z =>
    let c := z.cap
    (c.ord (B.l-1) (B.h-1) 0 prec).le ((nat (G.o 0)).div (nat G.q)) &&
    (B.lateBound c ((nat 1).add (z.start.div (nat B.h)))).le ((nat (G.late 0)).div (nat G.q))

def low_bands : Bands := ⟨B.l-1,B.h-1,prec,W.costs,T.items.map LowTile.cap⟩

variable {B W T G prec} {r : ℕ} {a b d w : ℝ} {P : Data r a b d w}
    (e : B.Fits P) (hc : Data.coord r a b d = -W.anchor.c.val) (ok : B.low_wingCheck W)
include e hc ok

lemma low_first_ok (h1 : 1 < B.l) (h : B.low_firstCheck W G prec) : LowFirstBox P G := by
  intro v hv ha
  rcases lt_or_ge v P.z with hz|hz
  · have he := P.early_left (least P.clock) hz 1 0 v
    rw [P.single _ (by have := P.rank; omega : 0 < r-1)] at he
    simp only [Data.transfer,(P.left ha).2,mul_zero,zero_mul,add_zero] at he
    rw [he,P.late_left _ hz]
    unfold Grid.table
    constructor <;> positivity
  obtain ⟨c,hm,hs,hc'⟩ := low_wing_ok e hc ok hv hz ha
  simp only [low_firstCheck,List.all_eq_true,Bool.and_eq_true,vle,vdiv,vnat] at h
  have hh : (r:ℝ) ≤ B.h := Nat.cast_le.mpr e.rank.2
  have hn := P.rank_pos.trans_le hh
  let q := (nat 1).add (c.start.div (nat B.h))
  have hq : q.val ≤ (1-v)/b := by
    rw [← (P.coord_eq v).1,Q,sub_eq_add_neg,← neg_div]
    simp only [q,vadd,vdiv,vnat,Nat.cast_one]
    exact add_le_add le_rfl (div_le_div₀ (c.start.nn.trans hs) hs P.rank_pos hh)
  have hpos : 0 < q.val := by
    simp only [q,vadd,vdiv,vnat,Nat.cast_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg c.start.nn hn.le)
  exact ⟨(Costs.ordinary hc' hv (by omega : 0 < B.l-1)
    (Nat.sub_le_sub_right e.rank.1 1) (Nat.sub_le_sub_right e.rank.2 1) prec).trans (h c hm).1,
    (late_bound_for e hv hc' hpos hq).trans (h c hm).2⟩

lemma low_bands_ok (h : T.all B.low_tileCheck (nat 0) B.e) (prec : ℕ) :
    (B.low_bands W T prec).Covers P (least P.clock) := by
  refine ⟨⟨Nat.sub_le_sub_right e.rank.1 1,Nat.sub_le_sub_right e.rank.2 1⟩,
    ?_,?_⟩
  · intro v hv hz ha
    obtain ⟨c,hm,_,hcov⟩ := low_wing_ok e hc ok hv hz ha
    exact ⟨_,List.mem_map_of_mem hm,hcov⟩
  intro v ha p hv hp
  have h0 : (nat 0).val ≤ Data.coord r a b v := by
    simpa [Data.coord] using P.increasing.monotone ha.le
  have he : Data.coord r a b p ≤ B.e.val :=
    (P.increasing.monotone (show p ≤ P.point B.e by rw [Data.point,← e.width]; exact hp.le)).trans_eq
      (P.at_point _)
  obtain ⟨xs,c,ys,eq,⟨i,j,hc',hs⟩,z,hz,k,l,hz',ht⟩ :=
    Tree.ordered h h0 (P.increasing.monotone hv) he
  have hv' := P.ha.trans ha
  have hp' := hp.trans P.endpt
  refine ⟨xs.map LowTile.cap,c.cap,ys.map LowTile.cap,?_,
    (low_tile_ok e hc' ⟨hv',hv.trans_lt hp'⟩ hs).1,
    z.cap,List.mem_map_of_mem hz,(low_tile_ok e hz' ⟨hv'.trans_le hv,hp'⟩ ht).1⟩
  simp [low_bands,eq]

end AllColours.Bounded.Block
