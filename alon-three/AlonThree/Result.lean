module

public import AlonThree.Order
public import AlonThree.FrameRisk
public import AlonThree.ScaleRule

@[expose] public section

namespace AlonThree.Plan
open Finset

/-- Invariant for a recursive call with requested order n and height y.
The actual order is determined by the frame, including all latent sites. -/
structure Result {c : ℝ} {v : ℕ} (a : Stage c v) (p q : ℝ) (y n z : ℕ) where
  X : Type
  P : Type
  [fx : Fintype X]
  [fp : Fintype P]
  [dx : DecidableEq X]
  [dp : DecidableEq P]
  F : Frame X P a.V
  col : X → Fin 3
  k : ℕ
  proper : ∀ ⦃x y⦄, F.exterior.Adj x y → col x ≠ col y
  contact : ∀ x u w, F.contact x u w → col x ≠ a.A.color w
  balanced : Descent.Balanced col
  cap : F.Cap a.s k
  fits : Fits c v y n (Fintype.card (Frame.Site X P a.V)) k
  few : Fintype.card X * 2^((v+1)/2) ≤ Fintype.card (Frame.Site X P a.V)
  many : Fintype.card (Frame.Site X P a.V) ≤ Fintype.card X * 2^(2*v)
  trial : MixedTrial X P p q
  bad : Finset trial.Ω
  small : (∑ i ∈ bad, trial.w i) ≤ Real.exp (-(Fintype.card (Frame.Site X P a.V) : ℝ) / 2^z)
  success : ∀ i ∉ bad, F.Success a.s a.L k (trial.sites i) (trial.slots i)

attribute [instance] Result.fx Result.fp Result.dx Result.dp

end AlonThree.Plan
