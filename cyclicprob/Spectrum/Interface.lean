module
public import Spectrum.Statement
public import CyclicProbability.Basic

@[expose] public section
namespace Spectrum
open CyclicProbability Filter Topology

def Fractions (k : ℕ) (x : ℚ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (l.map fun n : ℕ => (1 : ℚ) / n).sum = x

def factor (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℚ))

noncomputable def weight {A : Type} [Group A] [Fintype A] (d K : ℕ) (t : A) : ℚ :=
  (∑ a : A, (dedekindPsi (d * orderOf (t * a ^ K)) : ℚ)) /
    ((d : ℚ) * (Fintype.card A : ℚ)^2)

def LocalBound : Prop :=
  ∀ {A : Type} [Group A] [Fintype A] [IsCyclic A] (d K : ℕ) (t : A),
    0 < d → (∃ y : A, y ^ K = t ^ d) →
    Fractions d (weight d K t) ∧
      ∃ a : A, (Fintype.card A : ℚ) * weight d K t ≤
        (orderOf (t * a ^ K) : ℚ) * factor d

def Budget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ x ∈ values, ε ≤ x →
    ∃ q : ℚ, Fractions k q ∧ (q : ℝ) = x

/-- A family containing products of k independently varying decreasing sequences. -/
def Rich : ℕ → Set ℝ → Prop
  | 0, S => ∃ x ∈ S, 0 < x
  | k+1, S => ∃ (f : ℕ → ℝ) (b : ℝ), 0 < b ∧ StrictAnti f ∧
      Tendsto f atTop (𝓝 b) ∧ Rich k {x | ∀ i, f i * x ∈ S}

end Spectrum
