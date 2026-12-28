module

public import LowEnclose

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
structure LowTile where
  ramp : Bool
  offer : Bid
  cap : Right

def low_tileCheck (B : Block) (x y : Fr) (c : LowTile) :=
  (if c.ramp then y.le B.e else B.e.le x) &&
  B.low_coverCheck ⟨⟨x,y⟩,c.ramp⟩ c.offer c.cap

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {x y : Fr} {c : LowTile}

lemma low_tile_ok (e : B.Fits P) (ok : B.low_tileCheck x y c)
    (hv : v ∈ Ioo (0:ℝ) 1) (hs : Data.coord r a b v ∈ Icc x.val y.val) :
    c.cap.Covers P (least P.clock) v ∧
    (B.rho ⟨⟨x,y⟩,c.ramp⟩).Has (P.rho v) := by
  obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp ok
  have hu := P.between.mpr hs
  apply low_cover_sound e _ hc
  refine ⟨hv,(P.point_start x).trans hu.1,hs,?_⟩
  have he : a+w = P.point B.e := by rw [Data.point,e.width]
  change if c.ramp then v ≤ a+w else a+w ≤ v
  rw [he]
  split <;> rename_i hh <;> simp [hh] at h
  · exact hu.2.trans (P.point_le h)
  · exact (P.point_le h).trans hu.1

end AllColours.Bounded.Block
open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

structure LowParcel where
  tile : LowTile
  mass : Span

def low_parcelCheck (B : Block) (extra : Right → Bool) (x y : Fr) (c : LowParcel) :=
  let den := B.rho ⟨⟨x,y⟩,c.tile.ramp⟩
  B.low_tileCheck x y c.tile && extra c.tile.cap &&
    ((Span.pt (y.sub x)).mul den).inside c.mass

def low_weight : Tree LowParcel → Span
  | .leaf c => c.mass
  | .fork _ l r => (low_weight l).add (low_weight r)

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {x y : Fr} {t : Tree LowParcel} {extra : Right → Bool}

theorem low_group_ok (e : B.Fits P) (ok : t.all (B.low_parcelCheck extra) x y)
    (hy : P.point y < 1) {lo hi : ℝ} (hl : lo ≤ (low_weight t).lo.val) (hu : (low_weight t).hi.val ≤ hi) :
    P.Group (P.point x) (P.point y) lo hi := by
  induction t generalizing x y lo hi with
  | leaf c =>
    simp only [Tree.all,low_parcelCheck,Bool.and_eq_true,Fr.vle] at ok
    obtain ⟨hxy,⟨ht,_⟩,hm⟩ := ok
    have he : (y.sub x).val = y.val-x.val := by rw [Fr.vsub,max_eq_right (sub_nonneg.mpr hxy)]
    simp only [Span.inside,Bool.and_eq_true,Fr.vle,Span.mul,Span.pt,Fr.vmul,he] at hm
    refine .box (fun v hv => (low_tile_ok e ht
      ⟨(P.ha.trans_le (P.point_start x)).trans_le hv.1,hv.2.trans_lt hy⟩
      (P.between.mp hv)).2) ?_ ?_
    · rw [P.at_point,P.at_point]; exact hl.trans hm.1
    · rw [P.at_point,P.at_point]; exact hm.2.trans hu
  | fork z l r il ir =>
    simp only [Tree.all,Bool.and_eq_true,Fr.vle] at ok
    have hz := P.point_le ok.1.1.2
    refine .split ⟨P.point_le ok.1.1.1,hz⟩
      (il ok.1.2 (hz.trans_lt hy) le_rfl le_rfl) (ir ok.2 hy le_rfl le_rfl) ?_ ?_
    · simpa only [low_weight,Span.add,Fr.vadd] using hl
    · simpa only [low_weight,Span.add,Fr.vadd] using hu

lemma low_parcel_ok (e : B.Fits P) (ok : t.all (B.low_parcelCheck extra) x y)
    (hv : v ∈ Ioo (0:ℝ) 1) (hx : v ∈ Icc (P.point x) (P.point y)) :
    ∃ c : Right, c.Covers P (least P.clock) v ∧ extra c := by
  obtain ⟨c,_,i,j,h,hs⟩ := Tree.pick ok (P.between.mp hx)
  simp only [low_parcelCheck,Bool.and_eq_true] at h
  exact ⟨_,(low_tile_ok e h.1.1 hv hs).1,h.1.2⟩
end AllColours.Bounded.Block
open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded.Block

structure LowLayout where
  s : ℕ → Fr
  pieces : ℕ → Tree LowParcel
  prec : ℕ

variable (B : Block) (G : Grid) (f : ℕ) (L : LowLayout)

def low_fitCost (i : ℕ) (c : Right) :=
  (c.cost.ord (B.l-1) (B.h-1) 0 L.prec).le ((nat (G.o i)).div (nat G.q)) &&
  (c.x (B.l-1) (B.h-1) 0 L.prec).le ((nat (G.x i)).div (nat f)) &&
  (c.multV 0).le ((nat (G.terminal i)).div (nat f)) &&
  (B.lateBound c.cost c.qlo).le ((nat (G.late i)).div (nat G.q))

def low_checkAt (i : ℕ) :=
  let t := L.pieces i
  (L.s i).le (L.s (i+1)) &&
  t.all (B.low_parcelCheck (B.low_fitCost G f L i)) (L.s i) (L.s (i+1)) &&
  (low_weight t).inside ⟨(nat (G.lo i)).div (nat G.mass),(nat (G.hi i)).div (nat G.mass)⟩

def low_layoutCheck :=
  let z := L.s (G.n-1)
  decide (3 ≤ G.n) && decide (1 < B.l) && (L.s 1).le (nat 0) &&
  B.e.le z && ((nat 5).div (nat 2)).le z && !( (nat B.l).le z) &&
  (B.t.hi.mul ((nat 1).sub (z.div (nat B.h)))).le ((nat (G.terminal (G.n-1))).div (nat f)) &&
  (List.range (G.n-2)).all fun i => B.low_checkAt G f L (i+1)

structure LowAligned : Prop where
  size : 3 ≤ G.n
  rank : 1 < B.l
  start : (L.s 1).val = 0
  width : B.e.val ≤ (L.s (G.n-1)).val
  finish : 5/2 ≤ (L.s (G.n-1)).val
  top : (L.s (G.n-1)).val < B.l
  terminal : B.t.hi.val * (1-(L.s (G.n-1)).val/B.h) ≤ (G.terminal (G.n-1):ℝ)/f
  step : ∀ i, 0 < i → i < G.n-1 → (L.s i).val ≤ (L.s (i+1)).val
  cells : ∀ i, 0 < i → i < G.n-1 →
    (L.pieces i).all (B.low_parcelCheck (B.low_fitCost G f L i)) (L.s i) (L.s (i+1))
  mass : ∀ i, 0 < i → i < G.n-1 →
    G.table.lo i ≤ (low_weight (L.pieces i)).lo.val ∧ (low_weight (L.pieces i)).hi.val ≤ G.table.hi i

variable {B G f L}
lemma low_align (ok : B.low_layoutCheck G f L) : B.LowAligned G f L := by
  simp only [low_layoutCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,
    List.all_eq_true,List.mem_range,vle,vnat,Nat.cast_zero,vmul,vsub,Nat.cast_one,vdiv,
    Nat.cast_ofNat,not_le] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,hr⟩,hz⟩,hw⟩,he⟩,ht⟩,hv⟩,h⟩ := ok
  simp only [low_checkAt,Bool.and_eq_true,Span.inside,vle,vdiv,vnat] at h
  refine ⟨hn,hr,le_antisymm hz (Fr.nn _),hw,he,ht,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) B.t.hi.nn).trans hv,?_,?_,?_⟩
  all_goals
    rintro (_|i) hi hu
    · omega
    specialize h i (by omega)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

end AllColours.Bounded.Block
