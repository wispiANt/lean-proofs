module

public import Joined.Tree.CapRisk
public import Joined.Tree.LeafMoment
public import Joined.Tree.PoolEstimate
public import Joined.Tree.UniformGreedyCaps

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Parameters of the clipped completed-group experiment on a given
split. The ground-set parameters stay fixed over all node sizes. -/
structure CompletedOrderData (m N n : ℕ) where
  inside : Fin m ↪ Fin n
  outside : Fin N ↪ Fin n
  family : Family n
  K : ℕ
  g : ℕ
  L : ℕ
  M : ℕ
  J : ℕ
  q : ℕ

/-- A cap law is a private coin choosing one of two adjacent ranks. -/
structure AdjacentRankCap where
  cutoff : ℕ
  weight : ℝ
  normalized : weight ∈ Set.Icc (0 : ℝ) 1

variable {m N n : ℕ}

abbrev OrderPair (m N : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)

def CompletedOrderData.lo (A : CompletedOrderData m N n) (b : ℕ) : ℤ := -(b : ℤ)*A.M
def CompletedOrderData.hi (A : CompletedOrderData m N n) (b : ℕ) : ℤ := (b : ℤ)*A.L
def CompletedOrderData.mid (A : CompletedOrderData m N n) (b : ℕ) : ℤ := -(b : ℤ)*A.L

def CompletedOrderData.test (A : CompletedOrderData m N n) (b : ℕ) : Row n → Prop :=
  upperRankRepair A.family (univ.map A.inside) b (A.K+A.g) (A.K+A.L) (A.J*b/A.q)

def CompletedOrderData.pool (A : CompletedOrderData m N n) (b : ℕ)
    (π : OrderPair m N) (z : ℤ) : Row n :=
  chainPool (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
    (b*A.K) (b*A.g) z

noncomputable def CompletedOrderData.cutoff (A : CompletedOrderData m N n) (b : ℕ)
    (π : OrderPair m N) : ℤ :=
  lastPassing (A.lo b) (A.hi b) (fun z => A.test b (A.pool b π z))

noncomputable def CompletedOrderData.encodedCutoff (A : CompletedOrderData m N n) (b : ℕ)
    (π : OrderPair m N) : ℕ := encodeCutoff (A.lo b) (A.cutoff b π)

noncomputable def CompletedOrderData.encodedMean (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact (1-cap.weight)*(𝔼 π, ((min (A.encodedCutoff b π) (cap.cutoff+1) : ℕ) : ℝ)) +
    cap.weight*(𝔼 π, ((min (A.encodedCutoff b π) (cap.cutoff+2) : ℕ) : ℝ))

noncomputable def CompletedOrderData.signedMean (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) : ℝ := A.encodedMean b cap + (A.lo b : ℝ)-1

noncomputable def CompletedOrderData.cappedVariance (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (p : ℝ) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact (1-cap.weight)*(𝔼 π, |(min (A.encodedCutoff b π) (cap.cutoff+1) : ℕ)-A.encodedMean b cap|^p) +
    cap.weight*(𝔼 π, |(min (A.encodedCutoff b π) (cap.cutoff+2) : ℕ)-A.encodedMean b cap|^p)

noncomputable def CompletedOrderData.risk (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (c h : ℝ) : ℝ :=
  A.cappedVariance b cap ((2 : ℕ) : ℝ) + c*(Real.rpow (A.cappedVariance b cap h) (1/h))^2

noncomputable def CompletedOrderData.failure (A : CompletedOrderData m N n) (b : ℕ) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact 𝔼 π, @ite ℝ (¬A.test b (A.pool b π (A.mid b))) (Classical.propDecidable _) 1 0

abbrev GreedyOrderPair (m N : ℕ) := (Bool × Bool) × OrderPair m N

noncomputable def CompletedOrderData.greedy (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (x : GreedyOrderPair m N) : ℤ :=
  let c := greedyRankCutoffs (x.2.1.toEmbedding.trans A.inside) (x.2.2.toEmbedding.trans A.outside)
    (a*A.K) (a*A.g) (b*A.K) (b*A.g)
    (A.lo a) (A.hi a) (A.lo a+cap₁.cutoff+(if x.1.1 then 1 else 0))
    (A.lo b) (A.hi b) (A.lo b+cap₂.cutoff+(if x.1.2 then 1 else 0))
    (A.test a) (A.test b)
  c.1+c.2

noncomputable def pairedCapWeight (θ η : ℝ) (x : GreedyOrderPair m N) : ℝ :=
  (capCoinWeight θ x.1.1*capCoinWeight η x.1.2)/(Fintype.card (OrderPair m N) : ℝ)

/-- The completed-node mean and power moments do not depend on the
two private child coins. -/
theorem completedNode_cap_independence (A : CompletedOrderData m N n) (b : ℕ)
    (cap cap₁ cap₂ : AdjacentRankCap) (p : ℝ) :
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let w := pairedCapWeight cap₁.weight cap₂.weight
    let X (x : GreedyOrderPair m N) := A.encodedCutoff b x.2
    let mean := (1-cap.weight)*(∑ x ∈ S, w x*(min (X x) (cap.cutoff+1) : ℕ)) +
      cap.weight*(∑ x ∈ S, w x*(min (X x) (cap.cutoff+2) : ℕ))
    mean = A.encodedMean b cap ∧
      cappedCenteredPower S w X cap.cutoff cap.weight p mean = A.cappedVariance b cap p := by
  intro S w X mean
  have hmarg (F : OrderPair m N → ℝ) : (∑ x ∈ S, w x*F x.2) = 𝔼 π, F π :=
    greedy_cap_order_marginal m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized F
  have he : mean = A.encodedMean b cap := by
    dsimp only [mean,CompletedOrderData.encodedMean]
    rw [hmarg (fun π => (min (A.encodedCutoff b π) (cap.cutoff+1) : ℕ)),
      hmarg (fun π => (min (A.encodedCutoff b π) (cap.cutoff+2) : ℕ))]
  refine ⟨he,?_⟩
  rw [he]
  unfold cappedCenteredPower CompletedOrderData.cappedVariance
  rw [hmarg (fun π => |(min (A.encodedCutoff b π) (cap.cutoff+1) : ℕ)-A.encodedMean b cap|^p),
    hmarg (fun π => |(min (A.encodedCutoff b π) (cap.cutoff+2) : ℕ)-A.encodedMean b cap|^p)]

end WindowTree
