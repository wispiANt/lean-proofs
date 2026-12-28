module

public import CellLeft

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded.Block

variable (B : Block) (W : Wing) (T : Tree Tile) (G : Grid) (prec : ℕ)

def firstCheck :=
  W.cells.all fun z =>
    let c := z.cap
    (c.ord (B.l-1) (B.h-1) 0 prec).le ((nat (G.o 0)).div (nat G.q)) &&
    (B.lateBound c ((nat 1).add (z.start.div (nat B.h)))).le ((nat (G.late 0)).div (nat G.q))

def bands : Bands := ⟨B.l-1,B.h-1,prec,W.costs,T.items.map Tile.cap⟩

variable {B W T G prec} {r : ℕ} {a b d w : ℝ} {P : Data r a b d w}
    (e : B.Fits P) (hc : Data.coord r a b d = -W.anchor.c.val) (ok : B.wingCheck W)
include e hc ok

lemma first_ok (h1 : 1 < B.l) (h : B.firstCheck W G prec) : FirstBox P G := by
  intro v hv ha
  rcases lt_or_ge v P.z with hz|hz
  · have he := P.early_left (Large.price P.clock) hz 1 0 v
    rw [P.single _ (by have := P.rank; omega : 0 < r-1)] at he
    simp only [Data.transfer,(P.left ha).2,mul_zero,zero_mul,add_zero] at he
    rw [he,P.late_left _ hz]
    unfold Grid.table
    constructor <;> positivity
  obtain ⟨c,hm,hs,hc'⟩ := wing_ok e hc ok hv hz ha
  simp only [firstCheck,List.all_eq_true,Bool.and_eq_true,vle,vdiv,vnat] at h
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
    (late_bound e hv hc' hpos hq).trans (h c hm).2⟩

lemma bands_ok (h : T.all B.tileCheck (nat 0) B.e) (prec : ℕ) :
    (B.bands W T prec).Covers P (Large.price P.clock) := by
  refine ⟨⟨Nat.sub_le_sub_right e.rank.1 1,Nat.sub_le_sub_right e.rank.2 1⟩,
    ?_,?_⟩
  · intro v hv hz ha
    obtain ⟨c,hm,_,hcov⟩ := wing_ok e hc ok hv hz ha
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
  refine ⟨xs.map Tile.cap,c.cap,ys.map Tile.cap,?_,
    (tile_ok e hc' ⟨hv',hv.trans_lt hp'⟩ hs).1,
    z.cap,List.mem_map_of_mem hz,(tile_ok e hz' ⟨hv'.trans_le hv,hp'⟩ ht).1⟩
  simp [bands,eq]

end AllColours.Bounded.Block
