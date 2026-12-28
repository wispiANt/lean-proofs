module

public import CellAxis

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

structure Parcel where
  tile : Tile
  mass : Span

def parcelCheck (B : Block) (extra : Right → Bool) (x y : Fr) (c : Parcel) :=
  let den := B.rho ⟨⟨x,y⟩,c.tile.ramp⟩
  B.tileCheck x y c.tile && extra c.tile.cap &&
    ((Span.pt (y.sub x)).mul den).inside c.mass

def weight : Tree Parcel → Span
  | .leaf c => c.mass
  | .fork _ l r => (weight l).add (weight r)

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {x y : Fr} {t : Tree Parcel} {extra : Right → Bool}

theorem group_ok (e : B.Fits P) (ok : t.all (B.parcelCheck extra) x y)
    (hy : P.point y < 1) {lo hi : ℝ} (hl : lo ≤ (weight t).lo.val) (hu : (weight t).hi.val ≤ hi) :
    P.Group (P.point x) (P.point y) lo hi := by
  induction t generalizing x y lo hi with
  | leaf c =>
    simp only [Tree.all,parcelCheck,Bool.and_eq_true,Fr.vle] at ok
    obtain ⟨hxy,⟨ht,_⟩,hm⟩ := ok
    have he : (y.sub x).val = y.val-x.val := by rw [Fr.vsub,max_eq_right (sub_nonneg.mpr hxy)]
    simp only [Span.inside,Bool.and_eq_true,Fr.vle,Span.mul,Span.pt,Fr.vmul,he] at hm
    refine .box (fun v hv => (tile_ok e ht
      ⟨(P.ha.trans_le (P.point_start x)).trans_le hv.1,hv.2.trans_lt hy⟩
      (P.between.mp hv)).2) ?_ ?_
    · rw [P.at_point,P.at_point]; exact hl.trans hm.1
    · rw [P.at_point,P.at_point]; exact hm.2.trans hu
  | fork z l r il ir =>
    simp only [Tree.all,Bool.and_eq_true,Fr.vle] at ok
    have hz := P.point_le ok.1.1.2
    refine .split ⟨P.point_le ok.1.1.1,hz⟩
      (il ok.1.2 (hz.trans_lt hy) le_rfl le_rfl) (ir ok.2 hy le_rfl le_rfl) ?_ ?_
    · simpa only [weight,Span.add,Fr.vadd] using hl
    · simpa only [weight,Span.add,Fr.vadd] using hu

lemma parcel_ok (e : B.Fits P) (ok : t.all (B.parcelCheck extra) x y)
    (hv : v ∈ Ioo (0:ℝ) 1) (hx : v ∈ Icc (P.point x) (P.point y)) :
    ∃ c : Right, c.Covers P (Large.price P.clock) v ∧ extra c := by
  obtain ⟨c,_,i,j,h,hs⟩ := Tree.pick ok (P.between.mp hx)
  simp only [parcelCheck,Bool.and_eq_true] at h
  exact ⟨_,(tile_ok e h.1.1 hv hs).1,h.1.2⟩
end AllColours.Bounded.Block
