module

public import DebSokal.OrderFour.Lift

/-!
# The forward sign problem on consecutive rows

Start with a product of linear factors with positive constant terms and apply three
forward updates at equally spaced offsets. The local assertion requires strict positivity
on every increasing column quadruple within the resulting support.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four

def nextF (n : ℕ) (y : ℝ) (f : Three.Vec) : Three.Vec :=
  f + Three.T n f + y • Three.S f

/-- Local test before monic normalization. The first update has
coefficient n+1+y on x, and this coefficient increases by 1+t per update. -/
def LocalForward : Prop :=
  ∀ (l : List ℝ), (∀ a ∈ l, 0 < a) → ∀ y t : ℝ, 0 ≤ y → 0 ≤ t →
    let n := l.length
    let f := Three.seed l
    let g := nextF n y f
    let h := nextF (n+1) (y+t) g
    let w := nextF (n+2) (y+2*t) h
    Strong n (det f g h w)

end DebSokal.Four
