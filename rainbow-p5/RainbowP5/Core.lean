module

public import RainbowP5.Incidence

@[expose] public section
namespace RainbowP5.Incidence
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def group (x : Label) : Color :=
  if x = 2 then 1 else if x = 7 then 2 else if x = 23 then 3 else 0

theorem group_eq : ∀ (i : Color), i ≠ 0 → ∀ x : Label,
    (if group x = i then 1 else 0) = a i x := by decide +kernel

theorem primaryCore : ∀ x y, A x * A y ≤ M 0 x y + S x + S y := by decide +kernel

theorem otherCore : ∀ i : Color, i ≠ 0 → ∀ x y,
    a i x*a i y + B x*B y ≤ M i x y := by decide +kernel

def figurePair (c i j : Color) : Bool :=
  if c = 0 then i != 0 && j != 0 else (i == c && j == c) || (i == 0 && j == 0)

theorem coreExact : ∀ (c : Color) (x y : Label), S x = 0 → S y = 0 →
    M c x y = (figurePair c (group x) (group y)).toNat := by decide +kernel

theorem permutes : ∀ c i j, other c i = other c j → i = j := by decide +kernel
theorem onto : ∀ c j, ∃ i, other c i = j := by decide +kernel

end RainbowP5.Incidence
