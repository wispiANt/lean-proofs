module

public import EH26.MarkerRegister

/-! Read every offer from an end-of-slot observation of the
retained branch. Translate chronological comparisons back into
pairs and triples of separated slot branches. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry

variable {k : Nat} {H : Schedule k}

namespace Blocks
variable (B : Blocks H)

def Fork (s x y : Nat) :=
  s < H.slots ∧ B.block s x = B.block s y ∧ B.block (s+1) x ≠ B.block (s+1) y

inductive Triple (x y z : Nat) : Nat → Nat → Nat → Prop
  | three {t} : B.Fork t x y → B.Fork t y z → Triple x y z t t t
  | left {s t} : s < t → B.Fork s x y → B.block (s+1) y = B.block (s+1) z →
      B.Fork t y z → Triple x y z s t t
  | right {s t} : s < t → B.Fork s y z → B.block (s+1) x = B.block (s+1) y →
      B.Fork t x y → Triple x y z t t s

variable {B} {x y z i j l s t : Nat}

theorem fork (sep : B.copy.Separates t x y) : B.Fork (H.clock.slot t) x y := by
  have px : 0 < B.answers t x := sep.1
  have py : 0 < B.answers t y := Nat.lt_trans sep.1 sep.2
  have lt : B.answers t x < B.answers t y := sep.2
  rw [value px,value py] at lt
  exact ⟨(reached.mp px).1,(reached.mp px).2.1.symm.trans (reached.mp py).2.1,
    Nat.ne_of_lt (Nat.lt_of_succ_lt_succ lt)⟩

theorem later (lt : s < t) (p : 0 < B.answers s x) (q : 0 < B.answers t x) :
    H.clock.slot s < H.clock.slot t :=
  Nat.lt_of_le_of_ne (H.clock.mono _ _ (Nat.le_of_lt lt) (timed q))
    (fun eq => Nat.ne_of_gt p (flat lt eq q))

theorem triple (c : Compared B.copy x y z i j l) :
    B.Triple x y z (H.clock.slot i) (H.clock.slot j) (H.clock.slot l) := by
  cases c with
  | three a b => exact .three (fork a) (fork b)
  | left st a e b =>
    have lt := later (B:=B) (x:=y) st (Nat.lt_trans a.1 a.2) b.1
    have p : 0 < B.answers i y := Nat.lt_trans a.1 a.2
    change B.answers i y = B.answers i z at e
    have q : 0 < B.answers i z := e ▸ p
    rw [value p,value q] at e
    have eq := Nat.succ.inj e
    exact .left lt (fork a) eq (fork b)
  | right st a e b =>
    have lt := later (B:=B) (x:=y) st a.1 (Nat.lt_trans b.1 b.2)
    have p : 0 < B.answers l y := a.1
    change B.answers l x = B.answers l y at e
    have q : 0 < B.answers l x := e.symm ▸ p
    rw [value q,value p] at e
    exact .right lt (fork a) (Nat.succ.inj e) (fork b)

end Blocks

/-- One marker per end branch, and one representative point and
group interval per leaf. -/
structure Cells where
  point : Nat → Point
  band : Nat → Band
  gap : ∀ x, (band x).lo < (band x).hi
  obs : Nat → Nat → Face

namespace Cells
variable (F : Cells) (B : Blocks H)

def marker (s x : Nat) := F.obs s (B.block (s+1) x)

def draw (H : Schedule k) : Drawing :=
  ⟨F.point,F.band,F.gap,fun t i => F.obs (H.clock.slot t) (i-1)⟩

variable {B} {x y t : Nat}

theorem read (p : 0 < B.answers t x) :
    (F.draw H).cell B.copy t x = F.marker B (H.clock.slot t) x := by
  change F.obs _ (B.answers t x - 1) = _
  rw [Blocks.value p,Nat.add_sub_cancel]
  rfl

end Cells

end EH26.Geo.Words.Game.Marker
