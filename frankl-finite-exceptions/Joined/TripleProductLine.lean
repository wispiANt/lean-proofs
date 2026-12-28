module

public import Joined.TripleGaussianLine

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def tripleProductWeight (p h : ℝ≥0) (C : ℝ) (u v : ℝ × ℝ) (x y : ℝ) :=
  C * Real.exp (-((p : ℝ)*(x*u.1+y*v.1)^2 + (h : ℝ)*(x*u.2+y*v.2)^2) / (↑(2:ℕ) : ℝ))

theorem triple_product_line (p h : ℝ≥0) (C : ℝ) (hC : 0 ≤ C) (u v : ℝ × ℝ) (w : ℝ) :
    let r := (u.1-v.1)/2
    let s := (u.2-v.2)/2
    let L := 2*(r^2*(p:ℝ)+s^2*(h:ℝ))
    let M := C*(1+L)
    let f (t : ℝ) := tripleProductWeight p h C u v ((w+t)/2) ((w-t)/2)
    (∀ t, HasDerivAt f (deriv f t) t) ∧ (∀ t, |deriv f t| ≤ M) ∧
      LipschitzWith M.toNNReal (deriv f) := by
  intro r s L M f
  let x := w*(u.1+v.1)/2
  let y := w*(u.2+v.2)/2
  have e : f = fun t => C * Real.exp (-((p : ℝ)*(x+t*r)^2 + (h : ℝ)*(y+t*s)^2)/2) := by
    funext t
    dsimp [f,tripleProductWeight,x,y,r,s]
    push_cast
    congr 2
    ring
  rw [e]
  obtain ⟨h₁,h₂,h₃⟩ := triple_gaussian_line p h r s C hC x y
  exact ⟨h₁,h₂,h₃.weaken (Real.toNNReal_mono (show C*L ≤ M by unfold M; nlinarith))⟩

end Window.Pairs
