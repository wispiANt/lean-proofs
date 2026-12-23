module
public import FourHoles.Sharp.Bridge
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {p : Drawing n} {D E X Y : Finset Point} {z : Point} {s : ℝ}

theorem makeRay (eq : D ∪ E = p.R ∪ p.B) (sib : Siblings D E) (sz : 2 ≤ E.card)
    (hz : z ∈ E) (lo : Bottom p) (sub : X ⊆ D) (size : X.Nonempty)
    (con : Consecutive D X) (arc : Arc D X z) (cl : LowerClosed (p.R ∪ p.B) X)
    (ne : s ≠ 0) (dom : (X : Set Point) ⊆ (lateral z s).domain) :
    ∃ a b : Drawing X.card, Ray p a b D X z s ∧ Bottom b := by
  have isl : Island (p.R ∪ p.B) D := by rw [←eq]; exact splitIsland sib.ba sz
  obtain ⟨a,u⟩ := piece p (islandSlice p isl sub con size)
  have h : (↑(a.R ∪ a.B : Finset Point) : Set Point) ⊆ (lateral z s).domain :=
    fun q hq => dom ((u.cov q).mpr ((a.cover q).mp hq))
  obtain ⟨b,g⟩ := warp ne h
  exact ⟨a,b,⟨u,g,sub,arc,fun _ i _ j k => sib.ab _ i _ j k z (subset_convexHull ℝ _ hz)⟩,
    g.bottom (u.bottom cl lo)⟩

structure Cut (p : Drawing n) (D E X Y : Finset Point) (x y : Point) : Prop where
  dx : X ⊆ D
  ey : Y ⊆ E
  xmem : x ∈ X
  ymem : y ∈ Y
  ord : Before Y X
  dcon : Consecutive D X
  econ : Consecutive E Y
  darc : Arc D X y
  earc : Arc E Y x
  cl : LowerClosed (p.R ∪ p.B) (Y ∪ X)
  size : 22 ≤ X.card + 10
  charge : Y.card < 22 → ∀ q ∈ X, (∀ r ∈ X, q 0 ≤ r 0) → ∀ t ∈ X, q 0 < t 0 → Turn q t y

theorem cutContradiction (cert : CornerExclusion) (lo : Bottom p) (eq : D ∪ E = p.R ∪ p.B)
    (sib : Siblings D E) (ds : 22 ≤ D.card) (es : 22 ≤ E.card)
    (blue : ∀ z ∈ E, Profile D p.R z False) (red : ∀ z ∈ D, Profile E p.R z True)
    {x y : Point} (cut : Cut p D E X Y x y) : False := by
  have hx := cut.dx cut.xmem
  have hy := cut.ey cut.ymem
  have cx : LowerClosed (p.R ∪ p.B) X := by
    intro u a v b q c l r t
    have g := cut.cl _ (Finset.mem_union_right _ a) _ (Finset.mem_union_right _ b) q c l r t
    exact (Finset.mem_union.mp g).resolve_left (fun k => lt_asymm l (cut.ord _ k _ a))
  have cy : LowerClosed (p.R ∪ p.B) Y := by
    intro u a v b q c l r t
    have g := cut.cl _ (Finset.mem_union_left _ a) _ (Finset.mem_union_left _ b) q c l r t
    exact (Finset.mem_union.mp g).resolve_right (fun k => lt_asymm r (cut.ord _ b _ k))
  have ax : (X : Set Point) ⊆ (lateral y 1).domain := by
    intro q hq
    change 0 < 1 * (q 0-y 0)
    rw [one_mul,sub_pos]
    exact cut.ord _ cut.ymem q hq
  have ay : (Y : Set Point) ⊆ (lateral x (-1)).domain := by
    intro q hq
    change 0 < -1 * (q 0-x 0)
    rw [neg_one_mul,neg_pos,sub_neg]
    exact cut.ord _ hq x cut.xmem
  obtain ⟨a,d,g,bd⟩ := makeRay eq sib (by omega) hy lo cut.dx ⟨x,cut.xmem⟩
    cut.dcon cut.darc cx one_ne_zero ax
  obtain ⟨b,e,h,be⟩ := makeRay ((Finset.union_comm _ _).trans eq) sib.symm (by omega) hx lo
    cut.ey ⟨y,cut.ymem⟩ cut.econ cut.earc cy (neg_ne_zero.mpr one_ne_zero) ay
  obtain ⟨c⟩ := Warp.cross g h sib hx hy cut.ord cut.cl
  apply afterTrim d e cert bd (g.first rfl (blue _ hy)) be (h.corner rfl (red _ hx))
    (mixedOfCross d e p lo c) cut.size
  intro small i hi ne
  have hn : 0 < X.card := Nat.zero_lt_of_lt hi
  have least : ∀ r ∈ X, a.p 0 0 ≤ r 0 := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := (g.u.cov r).mp hr
    rcases Nat.eq_zero_or_pos j with u|u
    · rw [u]
    exact (a.sorted u hj).le
  rw [g.w.height 0 i hn hi,one_mul]
  exact cut.charge small _ (g.u.mem hn) least _ (g.u.mem hi) (a.sorted (Nat.pos_of_ne_zero ne) hi)
end FourHoles.CornerGeometry
