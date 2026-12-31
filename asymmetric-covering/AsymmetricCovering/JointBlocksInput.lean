module
public import AsymmetricCovering.JointBlocksStep
public import AsymmetricCovering.StreamBoth

/-! The remaining frozen count at a single finite tower. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Labeling
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096

def FixedTables : Prop :=
  ∀ (F I K : Type) [Field F] [Field I] [Field K] [DecidableEq I]
      [Fintype F] [Fintype Fˣ] [Fintype I] [Fintype Iˣ] [Fintype K]
      (T : Tower F I K) (β ξ C : ℝ) (s₀ s₁ : ℕ) (W W₀ : Finset K),
    let m := Fintype.card I
    let M := Fintype.card K
    let Q := Fintype.card F
    let p := markRate m
    let ρ := 1 - reserveRate m β
    4 ≤ Q → 3 ≤ m → 0 < β → β < 1/4 → 0 < ξ → 0 < C → 0 < s₀ → 0 < s₁ →
    p ∈ Set.Ioo (0:ℝ) 1 → ρ ∈ Set.Ioo (0:ℝ) 1 →
    W₀ ⊆ W → W₀.Nonempty → W.Nonempty →
    W.card = ⌊ρ*M⌋₊ →
    W₀.card = ⌊ρ*(1-p)^(Fintype.card Fˣ - 1)*M⌋₊ →
    Stream.Uniform F I K W W₀ s₀ s₁ p β ρ ξ C →
    T.short_uniform (contracted m M β) β (errorTerm Q m M β ξ) C

end
end AsymmetricCovering.Geometry.Tower
