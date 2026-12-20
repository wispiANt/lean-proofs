module
public import Multipartite.Graph
@[expose] public section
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
