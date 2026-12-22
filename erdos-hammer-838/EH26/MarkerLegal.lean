module

public import EH26.MarkerDrawing

/-! From the rational drawing to all seven Game.LegalPlay clauses,
including both mixed directions and all real points in the bands. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry Erdos838.Extraction.Plane

namespace Drawing

variable {R : Drawing} {a : Copy} {x y t : Nat} (h : R.Support a) (u : R.Clear a)

include h u in
theorem incoming (xy : x < y) (hy : a.leaves y) (sep : a.Separates t x y) :
    ∀ b ∈ (lift (R.cell a t x)).vertices, (R.interval y).inside b (embed (R.point y)) := by
  have hx : a.leaves x := Nat.le_trans (Nat.le_of_lt xy) hy
  have own := h.own y hy t (Nat.lt_trans sep.1 sep.2)
  exact lift_left (R.openGap y) (fun v hv => horizontal h u xy hy sep v _ hv own)
    ((u.ends _ _ xy hy _ sep).1.incoming (h.own x hx t sep.1) (h.edge _ _ xy hy).2)

include h u in
theorem outgoing (xy : x < y) (hy : a.leaves y) (sep : a.Separates t x y) :
    ∀ b ∈ (lift (R.cell a t y)).vertices, (R.interval x).inside (embed (R.point x)) b := by
  have hx : a.leaves x := Nat.le_trans (Nat.le_of_lt xy) hy
  have own := h.own x hx t sep.1
  exact lift_right (R.openGap x) (fun v hv => horizontal h u xy hy sep _ v own hv)
    ((u.ends _ _ xy hy _ sep).2.outgoing (h.own y hy t (Nat.lt_trans sep.1 sep.2))
      (h.edge _ _ xy hy).1)

include h u in
theorem legal (hx : a.leaves x) :
    LegalPlay a.code a.tree x R.offers (embed (R.point x)) (R.interval x) := by
  apply (checks_iff hx).mp
  constructor
  · intro t _ l r lr hr pl lt b hb d hd
    obtain ⟨p,hp,rfl⟩ := corner hb
    obtain ⟨q,hq,rfl⟩ := corner hd
    exact left (horizontal h u lr hr (t:=t) ⟨pl,lt⟩ p q hp hq)
  · intro t _ l b r lb br hr pl lt gt
    exact turns h u lb br hr (.three (t:=t) ⟨pl,lt⟩ ⟨Nat.lt_trans pl lt,gt⟩)
  · intro s t st _ l b r lb br hr pl lt eq _ pb gt
    exact turns h u lb br hr (.left st ⟨pl,lt⟩ eq ⟨pb,gt⟩)
  · intro s t st _ l b r lb br hr pb gt eq _ pl lt
    exact turns h u lb br hr (.right st ⟨pb,gt⟩ eq ⟨pl,lt⟩)
  · intro t pos
    exact inside_lift (h.own _ hx _ pos)
  · intro t _ y yx py lt
    exact incoming h u yx hx (t:=t) ⟨py,lt⟩
  · intro t px y xy hy lt
    exact outgoing h u xy hy (t:=t) ⟨px,lt⟩

end Drawing

end EH26.Geo.Words.Game.Marker
