module
public import Multipartite.ConstructionNumeric
@[expose] public section
namespace Gap.Construction
open Real Filter
structure Block where
  m : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  a : ℕ
  T : ℕ
  t : ℕ
  n : ℕ
  g : ℕ
  c : ℕ
  s : ℕ
  N : ℕ
  L : ℕ
  e : ℝ
  z : ℝ
  q : ℝ
  p : ℝ
  u : ℝ
  v : ℝ
  R : ℝ
  τ : ℝ
  η : ℝ
  h : ℝ
  primeQ : Q.Prime
  primeT : T.Prime
  hB : 0 < B
  hn : 0 < n
  hc : 0 < c
  slack : t+L < T
  hN : 0 < N
  hm : m ≤ P
  he : 0 < e
  he' : e < 1/2
  hq : 1 ≤ e*Q
  floor : (P : ℝ) = (2-e)*m
  hcut : e*m/2 ≤ c
  hmark : (s : ℝ) ≤ 3*e*m/4
  hsize : (g : ℝ) ≤ (2-4*e)*m*Q
  hz : 0 ≤ z
  dirs : 2 * exp ((P : ℝ) / (Q-1 : ℕ) * (exp z - 1) - z*(e*m/4)) < 1
  hq' : 0 ≤ q
  rare : exp ((2*m : ℝ) / Q * (exp q - 1) - q*(e*m/2)) ≤ p
  avoid : 1 < N * e^P
  sparse : (2:ℝ)^(P*(Q*Q)) * ((2 * 2^P * (N:ℝ)) * p)^L < 1
  hu : 0 ≤ u
  hu' : u ≤ 1
  hv : 0 ≤ v
  mean : ((m * Q : ℕ) : ℝ) / B ≤ (1-u)*t
  lossW : ((m * Q : ℕ) : ℝ) * (4*a / (B : ℝ)) * (exp v-1) - v*(e*m*Q) ≤ -R
  lossM : (s : ℝ) * (4*a / (B : ℝ)) * (exp v-1) - v*(s-(c : ℝ)) ≤ -R
  overload : (2 * 2^P * (N:ℝ)) * 2^B * exp (-(u^2*((t:ℝ)*a))/2) < 1
  deletion : (2 * 2^P * (N:ℝ))^2 * 2^B * exp (-R) < 1
  hτ : 0 < τ
  hη : 0 ≤ η
  hη' : η ≤ 1
  hτ' : τ ≤ T
  hh : h + τ + L ≤ T
  hh' : 0 ≤ h
  hg : 0 < g
  meanB : ∀ j : ℕ, h < j → t * (((j : ℝ)+L)/τ) ≤ (1-η)*j
  ratio : ((n : ℝ) / τ) / g < 1
  round : (2 * 2^P * (N:ℝ)) * 2^B * (((T : ℝ)+1) * exp (-(η^2*h)/2))^a < 1

def Block.colors (b : Block) := b.B*b.T^2+b.P*b.Q*3
end Gap.Construction
