module

public import RainbowP5.Raw

@[expose] public section
attribute [local instance] RainbowP5.fourNonzero RainbowP5.labelsNonzero
namespace RainbowP5
namespace Incidence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def turn (c : Color) (x : Label) : Label :=
  ⟨image (relabel c) x, Nat.lt_succ_of_le Nat.and_le_right⟩

def other (c i : Color) : Color :=
  if i = 0 then c else if i ≤ c then ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else i

def M (c : Color) (x y : Label) := bit adj (64*(turn c x).val + (turn c y).val)
def A (x : Label) := bit pal x
def B (x : Label) := if x = 52 then 1 else 0
def S (x : Label) := 1 - bit core x
def outside (x : Label) := 1 - A x
def w (x : Label) := outside x - B x

def idx (i : Color) : Label := if i = 1 then 2 else if i = 2 then 7 else 23
def a (i : Color) (x : Label) := if x = idx i then 1 else 0
def near (i : Color) (x : Label) :=
  if idx i < x ∧ x.val ≤ (idx i).val+3 then 1 else 0
def V (x : Label) := near 1 x + near 2 x + near 3 x
def u (i : Color) (x : Label) := if i = 1 then S x * A x - V x else 0
def v (i : Color) (x : Label) :=
  let j := if M 0 x 2 = 0 then 1 else if M 0 x 7 = 0 then 2 else 3
  if i = j then V x else 0
def m (i : Color) (x : Label) := w x * (1 - M i x 52)
def z (i : Color) (x : Label) :=
  a i x + near i x + u i x + (if x.val+1 = (idx i).val then 1 else 0)

theorem unary : ∀ x : Label,
    A x + outside x = 1 ∧ outside x = B x + w x ∧
    S x = w x + u 1 x + u 2 x + u 3 x + v 1 x + v 2 x + v 3 x ∧
    w x ≤ m 1 x + m 2 x + m 3 x ∧
    z 1 x + z 2 x + z 3 x ≤ A x + w x ∧
    (∀ i : Color, i ≠ 0 → a i x ≤ z i x ∧ z i x ≤ a i x + S x) := by
  decide +kernel

def lost (x y : Label) := a 1 x*v 1 y + a 2 x*v 2 y + a 3 x*v 3 y

theorem primary : ∀ x y : Label,
    M 0 x y + lost x y + lost y x ≤ A x * A y := by decide +kernel

def secondaryBound (i : Color) (x y : Label) : Bool :=
  Nat.ble (M i x y + B x*m i y + B y*m i x + a i x*u i y + a i y*u i x)
    (outside x*outside y + z i x*z i y + S x*S y)

theorem secondary : ∀ (i : Color), i ≠ 0 → ∀ x y, secondaryBound i x y := by
  decide +kernel

def equivariant (c : Color) (x y : Label) : Bool :=
  decide (∀ i : Color, M (other c i) x y = M i (turn c x) (turn c y))

theorem cov0 : ∀ x y, equivariant 0 x y := by decide +kernel
theorem cov1 : ∀ x y, equivariant 1 x y := by decide +kernel
theorem cov2 : ∀ x y, equivariant 2 x y := by decide +kernel
theorem cov3 : ∀ x y, equivariant 3 x y := by decide +kernel

end Incidence
end RainbowP5
