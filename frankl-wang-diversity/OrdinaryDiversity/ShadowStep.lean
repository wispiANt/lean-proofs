module

public import OrdinaryDiversity.OnePoint

@[expose] public section

open Finset
namespace FranklWang.ShadowStep
variable {ι : Type} {s : Finset ι} {h a : ι → ℝ}
variable {m p u M σ e₁ e₂ ik x b y B δ H r V Z c : ℝ}

def energy (e₁ e₂ x : ℝ) := e₁*x^2 + e₂*x*(1-x)

noncomputable def coeff (b δ p u : ℝ) := u*b/(p*(b+(1-u)*δ))

noncomputable def mass (m p u x y B : ℝ) :=
  m*(B-x)*u/p*y/(y+(1-u)*(B-x))

def Test (m p u M σ e₁ e₂ x y B H r : ℝ) : Prop :=
  let V := mass m p u x y B
  ∀ (j : ℕ) (c Z : ℝ), V/r ≤ c → H+(y-x)/p+V/m ≤ Z →
    energy e₁ e₂ x + σ*V^2/m ≤ M*(B-x)*y/(y+(B-x)) +
      σ*min (2*V*(H+(y-x)/p+V/m)/(1+r)) (psi j c Z)

/-- m is the size of the ground set, M = mW and ik is the reciprocal
projection factor scaled by σ. -/
structure Params (m p u M σ e₁ e₂ ik : ℝ) : Prop where
  hm : 0 < m
  hp : 0 < p
  hu : 0 < u
  hu' : u < 1
  hM : 0 ≤ M
  hσ : 0 < σ
  he₁ : 0 ≤ e₁
  he₂ : 0 ≤ e₂
  hik : 0 < ik
  rel : (m-1)*(M/m)*p^2/(u*(1-u)) = σ/ik

/-- Input (1) and projection of the component orthogonal to the next indicator.
R and T are squared norms before and after removal of that component. -/
structure Input (s : Finset ι) (h a : ι → ℝ) (m p u M σ e₁ e₂ b δ R T : ℝ) : Prop where
  hs : (s.card : ℝ) = m
  hb : b ≤ 1/2
  hd : 0 ≤ δ
  ha : ∀ i ∈ s, 0 ≤ a i
  ha0 : ∑ i ∈ s, a i = m*δ
  hh0 : ∑ i ∈ s, h i = 0
  spec : energy e₁ e₂ b ≤ M*(δ-R) + σ*∑ i ∈ s, (h i)^2
  orth : R = δ^2/(b+δ) + T
  proj : (m-1)*(M/m)/(u*(1-u)) *
    (∑ i ∈ s, (u*a i-p*h i-δ/(b+δ)*u*(b-p*h i+a i))^2) ≤ M*T

variable {R T : ℝ}
