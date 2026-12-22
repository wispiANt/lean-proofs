module

public import EH26.MarkerCells

/-! Tests on end-of-slot observations. These conditions are stated
without any reference to the chronological question numbers. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker.Cells
open RealPlane Erdos838.Geometry

variable {k : Nat} {H : Schedule k} (F : Cells) (B : Blocks H)

structure Labels : Prop where
  left : ∀ x y, x < y → y ≤ B.last → (F.point x).x < (F.point y).x
  edge : ∀ x y, x < y → y ≤ B.last →
    (F.band x).contains (slope (F.point x) (F.point y)) ∧
    (F.band y).contains (slope (F.point x) (F.point y))
  sign : ∀ x y z, x < y → y < z → z ≤ B.last →
    Turns (dir (B.sign x y z)) (slope (F.point x) (F.point y)) (slope (F.point y) (F.point z))
  own : ∀ x ≤ B.last, ∀ s < H.slots, (F.marker B s x).region (F.point x)
  nested : ∀ x ≤ B.last, ∀ s t, s < t → t < H.slots →
    ∀ p, corners (F.marker B t x) p → (F.marker B s x).region p

structure Clear : Prop where
  vertical : ∀ x y, x < y → y ≤ B.last → ∀ t, B.Fork t x y →
    ClearPair (F.marker B t x) (F.marker B t y)
  lines : ∀ x y z, x < y → y < z → z ≤ B.last → ∀ i j l, B.Triple x y z i j l →
    ClearTriple (F.marker B i x) (F.marker B j y) (F.marker B l z)
  ends : ∀ x y, x < y → y ≤ B.last → ∀ t, B.Fork t x y →
    ClearBand (F.marker B t x) (F.point y) (F.band y) ∧
    ClearBand (F.marker B t y) (F.point x) (F.band x)

variable {F B}

theorem Labels.support (h : F.Labels B) : (F.draw H).Support B.copy := by
  refine ⟨h.left,h.edge,?_,?_,?_⟩
  · intro x y z xy yz hz
    have e : B.copy.code.sign x y z = B.sign x y z :=
      if_pos (show x < y ∧ y < z ∧ z ≤ B.last from ⟨xy,yz,hz⟩)
    rw [e]
    exact h.sign _ _ _ xy yz hz
  · intro x hx t p
    have pos : 0 < B.answers t x := p
    rw [F.read pos]
    exact h.own _ hx _ (Blocks.reached.mp pos).1
  · intro x hx s t st p q
    have ps : 0 < B.answers s x := p
    have pt : 0 < B.answers t x := q
    rw [F.read ps,F.read pt]
    exact h.nested _ hx _ _ (Blocks.later st ps pt) (Blocks.reached.mp pt).1

theorem Clear.drawing (h : F.Clear B) : (F.draw H).Clear B.copy := by
  have both (x y t : Nat) (sep : B.copy.Separates t x y) :
      0 < B.answers t x ∧ 0 < B.answers t y := ⟨sep.1,Nat.lt_trans sep.1 sep.2⟩
  constructor
  · intro x y xy hy t sep
    obtain ⟨p,q⟩ := both _ _ _ sep
    rw [F.read p,F.read q]
    exact h.vertical x y xy hy _ (Blocks.fork sep)
  · intro x y z xy yz hz i j l c
    have pos : 0 < B.answers i x ∧ 0 < B.answers j y ∧ 0 < B.answers l z := by
      cases c with
      | three a b => exact ⟨a.1,both _ _ _ b⟩
      | left _ a _ b => exact ⟨a.1,both _ _ _ b⟩
      | right _ a _ b => exact ⟨b.1,(both _ _ _ b).2,(both _ _ _ a).2⟩
    rw [F.read pos.1,F.read pos.2.1,F.read pos.2.2]
    exact h.lines x y z xy yz hz _ _ _ (Blocks.triple c)
  · intro x y xy hy t sep
    obtain ⟨p,q⟩ := both _ _ _ sep
    rw [F.read p,F.read q]
    exact h.ends x y xy hy _ (Blocks.fork sep)

end EH26.Geo.Words.Game.Marker.Cells
