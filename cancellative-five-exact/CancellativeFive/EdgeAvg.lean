module

public import CancellativeFive.Weighted

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type*} [DecidableEq V]

noncomputable def avgE (H : Finset (Finset V)) (x : V → ℝ) (f : Finset V → ℝ) :=
  (∑ E ∈ H, (∏ i ∈ E, x i) * f E) / poly H x

end CancellativeFive.Weighted
