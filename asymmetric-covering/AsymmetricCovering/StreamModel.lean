module
public import AsymmetricCovering.StreamLift
set_option synthInstance.maxSize 4096

/-! Seed for a single coloring rule. The external outcome is kept
separate so the internal seed can be reused at other tables. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [DecidableEq I] [Fintype I]
  [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]

abbrev E₀ (I : Type) [DecidableEq I] [Fintype I] (W₀ : Finset K) :=
  Web.Edge (First.Pt I K) W₀ (Web.pad (First.Pt I K) W₀ (Fintype.card K))

abbrev E₁ (I U : Type) [Field I] [Fintype I] [DecidableEq I] [Fintype Iˣ] [Fintype U]
    (W : Finset K) :=
  Web.Edge (Point I K U) (Choice I W) (Web.pad (Point I K U) (Choice I W) (capSize I K))

abbrev Seed (I U : Type) [Field I] [Fintype I] [DecidableEq I] [Fintype Iˣ] [Fintype U]
    (W W₀ : Finset K) (s₀ s₁ : ℕ) :=
  Internal (First.Draw I K) (E₀ I W₀) (E₁ I U W)
    (s₀ * Fintype.card (First.Pt I K)) (s₁ * Fintype.card (Point I K U))

abbrev Model (I U Ω : Type) [Field I] [Fintype I] [DecidableEq I] [Fintype Iˣ] [Fintype U]
    (W W₀ : Finset K) (s₀ s₁ : ℕ) := Seed I U W W₀ s₀ s₁ × Ω

variable (T : Tower F I K) {W W₀ : Finset K} {s₀ s₁ : ℕ}

def firstMiss (x : Seed I U W W₀ s₀ s₁) :=
  (First.offers T.frame W₀ x.1).unmatched (First.live T.frame W₀ x.1)
    (fun _ => ()) (List.ofFn x.2.1)

def secondOffers (x : Seed I U W W₀ s₀ s₁) :=
  T.secondOffers (seed W (realize x.1 (fun _ => (∅ : Set (Fˣ × U))))) U (capSize I K)

def secondMiss (x : Seed I U W W₀ s₀ s₁) (B : Exclusions F I K U) :=
  (secondOffers T x).unmatched (T.liveSet (seed W (realize x.1 B)) B)
    B (List.ofFn x.2.2)

def request (x : Seed I U W W₀ s₀ s₁) (v : Nodes F I K U (Choice I W)) :=
  (secondOffers T x).queries (List.ofFn x.2.2) {v}

theorem stable (x : Seed I U W W₀ s₀ s₁) (v : Nodes F I K U (Choice I W))
    (B B' : Exclusions F I K U) (h : ∀ b ∈ request T x v, B b = B' b) :
    (secondOffers T x).run B (List.ofFn x.2.2) v =
      (secondOffers T x).run B' (List.ofFn x.2.2) v :=
  (secondOffers T x).simultaneous (List.ofFn x.2.2) {v} B B' h v (mem_singleton_self _)

def pmf (p ρ : ℝ) (q : Ω → ℝ) (z : Model I U Ω W W₀ s₀ s₁) :=
  joint (First.law (fun _ => trial p) (trial (1-ρ))) q z

structure Facts (W W₀ : Finset K) (s₀ s₁ : ℕ) (p ρ ξ Q : ℝ)
    (q : Ω → ℝ) (g : Ω → Exclusions F I K U) : Prop where
  nonneg : ∀ z : Model I U Ω W W₀ s₀ s₁, 0 ≤ pmf p ρ q z
  total : (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z) = 1
  first : (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * firstMiss T z.1) ≤
    ξ * Fintype.card (First.Pt I K)
  second : (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * secondMiss T z.1 (g z.2)) ≤
    ξ * Fintype.card (Point I K U)
  queries : ∀ v, (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * (request T z.1 v).card) ≤ Q
  pair : ∀ (i j : I) (a b : Space I K), (i,a) ≠ (j,b) →
    (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z *
      if First.marks z.1.1 i a ∧ First.marks z.1.1 j b then (1:ℝ) else 0) = p^2

end
end AsymmetricCovering.Stream
