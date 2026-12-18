module
public import Krivine.MixTail

@[expose] public section

noncomputable section
namespace Krivine

theorem uniform_saving {x y : ℝ} {c : PowerSeries ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hc : Inverts x y c) : Saving x y c :=
  Mix.saving hx hy hc (even_zero hc)
    (fun _ hn hn' => Cert.finite_bound hc hx hy hn (by omega))
    (long_budget hx hy hc)

theorem interior_proof : Interior := by
  intro x y hx hy _ c hc
  exact ⟨at_one hx hy hc, uniform_saving hx hy hc⟩
end Krivine
