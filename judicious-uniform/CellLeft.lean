module

public import CellAssembly

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded.Block

structure LeftCell where
  offer : Offer
  cap : Costs
  start : Fr

structure Wing where
  anchor : Anchor
  stop : Fr
  decay : Decay
  flat : Tree LeftCell
  tangent : Tree (LeftCell × Decay)

variable (B : Block) (W : Wing)
def stopCheck :=
  let Y := B.yBox W.anchor (Span.pt W.stop) W.decay
  B.valid && W.anchor.c.le W.stop && B.yCheck W.anchor (Span.pt W.stop) W.decay &&
  B.t.hi.le ((B.t.lo.sub (nat 1)).mul Y.lo)

def wingCheck :=
  B.anchorCheck W.anchor && B.stopCheck W &&
  W.flat.all (fun x y c => c.start.le x && B.flatCheck ⟨x,y⟩ c.offer c.cap) (nat 0) W.anchor.c &&
  W.tangent.all (fun x y c => c.1.start.le x && B.tangCheck W.anchor ⟨x,y⟩ c.2 c.1.offer c.1.cap)
    W.anchor.c W.stop

def Wing.cells := W.flat.items ++ W.tangent.items.map Prod.fst
def Wing.costs := W.cells.map LeftCell.cap

variable {B W} {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w}

lemma stop_ok (e : B.Fits P) (g : Anchored W.anchor P) (ok : B.stopCheck W)
    (hz : P.z ≤ v) : -Data.coord r a b v ≤ W.stop.val := by
  simp only [stopCheck,Bool.and_eq_true,vle,vmul,vsub,vnat,Nat.cast_one] at ok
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

lemma wing_ok (e : B.Fits P) (hc : Data.coord r a b d = -W.anchor.c.val)
    (ok : B.wingCheck W) (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (ha : v ≤ a) :
    ∃ c ∈ W.cells, c.start.val ≤ -Data.coord r a b v ∧ c.cap.Covers P (Large.price P.clock) v := by
  simp only [wingCheck,Bool.and_eq_true] at ok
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
      flat_sound e (show (⟨i,j⟩ : Span).Has x from hs) (neg_neg _).symm hv hl hij.2⟩
  · have hx : x ∈ Icc W.anchor.c.val W.stop.val :=
      ⟨by unfold x; linarith [P.increasing.monotone hl],stop_ok e g hz' hz⟩
    obtain ⟨c,hc',i,j,hij,hs⟩ := Tree.pick ht hx
    simp only [Bool.and_eq_true,vle] at hij
    exact ⟨c.1,List.mem_append_right _ (List.mem_map_of_mem hc'),hij.1.trans hs.1,
      tang_sound e g (show (⟨i,j⟩ : Span).Has x from hs) (neg_neg _).symm hv hl hz hij.2⟩

end AllColours.Bounded.Block
