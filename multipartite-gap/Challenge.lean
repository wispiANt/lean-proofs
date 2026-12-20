module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Gap
structure Graph (k r : ℕ) where
  V : Type
  [finite : Finite V]
  part : V → Fin k
  onto : Function.Surjective part
  color : V → V → Fin r
  symm : ∀ x y, color x y = color y x
attribute [instance] Graph.finite

namespace Graph
variable {k r : ℕ} (G : Graph k r)

def Adj (c : Fin r) (x y : G.V) := G.part x ≠ G.part y ∧ G.color x y = c

def Reach (c : Fin r) := Relation.ReflTransGen (G.Adj c)

def Spanning := ∀ x c, ∃ y, G.Adj c x y

def Covers (S : Finset (Fin r × G.V)) :=
  ∀ y, ∃ p ∈ S, G.Reach p.1 p.2 y

noncomputable def cost : ℕ := sInf {n | ∃ S, G.Covers S ∧ S.card = n}
end Graph

noncomputable def worst (span : Bool) (k r : ℕ) : ℕ :=
  sSup {n | ∃ G : Graph k r, (span = true → G.Spanning) ∧ G.cost = n}
end Gap

open Filter
namespace Gap

def Lower : Prop := ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Real.exp (c*r) →
    ∃ G : Graph k r, G.Spanning ∧ (2-ε)*r ≤ (G.cost : ℝ)

def Upper : Prop := ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → Real.exp (c*r) ≤ (k : ℝ) →
    ∀ G : Graph k r, (G.cost : ℝ) ≤ (2-ε)*r

def Universal : Prop := ∀ k r : ℕ, 2 ≤ k → 2 ≤ r →
  ∀ G : Graph k r, G.cost ≤ 2*r-1

def NearTwo (s : Bool) (k : ℕ → ℕ) :=
  Tendsto (fun r => (worst s (k r) r : ℝ) / r) atTop (nhds 2)

def Transition : Prop := ∀ s (k : ℕ → ℕ), (∀ r, 2 ≤ k r) →
  (NearTwo s k ↔ Tendsto (fun r => Real.log (k r) / r) atTop (nhds 0))

def Diagonals : Prop := ∀ s, NearTwo s id ∧ NearTwo s (fun r => r+1)

def Shifted : Prop := ∀ᶠ r : ℕ in atTop,
  (∃ G : Graph r (r-1), G.Spanning ∧ r-1 < G.cost) ∧
  (∃ G : Graph (r-1) (r-1), G.Spanning ∧ r-1 < G.cost)

def Exact (k b : ℕ) : Prop :=
  (∀ G : Graph k 4, G.cost ≤ b) ∧ ∃ G : Graph k 4, G.cost = b

def ThreeParts : Prop := Exact 3 5
def FourRow : Prop := Exact 2 6 ∧ ThreeParts ∧ ∀ k, 4 ≤ k → Exact k 4
end Gap

namespace Gap.Answer

theorem spanningLower : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Real.exp (c*r) →
    ∃ G : Graph k r, G.Spanning ∧ (2-ε)*r ≤ (G.cost : ℝ) :=
  sorry

theorem exponentialUpper : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → Real.exp (c*r) ≤ (k : ℝ) →
    ∀ G : Graph k r, (G.cost : ℝ) ≤ (2-ε)*r :=
  sorry

theorem endpointCover : ∀ k r : ℕ, 2 ≤ k → 2 ≤ r →
  ∀ G : Graph k r, G.cost ≤ 2*r-1 :=
  sorry

theorem sharpTransition : ∀ s (k : ℕ → ℕ), (∀ r, 2 ≤ k r) →
  (NearTwo s k ↔ Tendsto (fun r => Real.log (k r) / r) atTop (nhds 0)) :=
  sorry

theorem bothDiagonals : ∀ s, NearTwo s id ∧ NearTwo s (fun r => r+1) :=
  sorry

theorem shiftedNegations : ∀ᶠ r : ℕ in atTop,
  (∃ G : Graph r (r-1), G.Spanning ∧ r-1 < G.cost) ∧
  (∃ G : Graph (r-1) (r-1), G.Spanning ∧ r-1 < G.cost) :=
  sorry

theorem threeParts : Exact 3 5 :=
  sorry

theorem fourColors : Exact 2 6 ∧ ThreeParts ∧ ∀ k, 4 ≤ k → Exact k 4 :=
  sorry
end Gap.Answer
