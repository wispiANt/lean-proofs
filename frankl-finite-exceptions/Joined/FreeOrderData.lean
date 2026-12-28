module

public import Joined.Tree.BlockNesting
public import Joined.Tree.CapCoins
public import Joined.Tree.CompletedCapProducts
public import Joined.Tree.CompletedNodeLaw
public import Joined.Tree.CompletedRankMarginal
public import Joined.Tree.MergerLaw
public import Joined.Tree.OrderedClippedMergerMean
public import Joined.Tree.UniformGreedyCaps

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise
namespace WindowTree
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
structure ArtificialOrder (m N n : ℕ) where
  inside : Fin m ↪ Fin n
  outside : Fin N ↪ Fin n
  test : ℕ → Row n → Prop
  K : ℕ
  g : ℕ
  L : ℕ
  M : ℕ


variable {m N n : ℕ}

def ArtificialOrder.lo (A : ArtificialOrder m N n) (b : ℕ) : ℤ := -(b : ℤ)*A.M
def ArtificialOrder.hi (A : ArtificialOrder m N n) (b : ℕ) : ℤ := (b : ℤ)*A.L

def ArtificialOrder.Valid (A : ArtificialOrder m N n) : Prop :=
  ∀ t X x y, x ∈ X → y ∉ X → x < y →
    (y ∈ univ.map A.inside → x ∈ univ.map A.inside) →
    A.test t X → A.test t (rightShift X x y)

noncomputable def artificialCappedBlock
    (A : ArtificialOrder m N n) (R : Row n) (b : ℕ) (cap : AdjacentRankCap) (coin : Bool)
    (π : OrderPair m N) (s u : ℕ) : ℤ :=
  min (lastPassing (A.lo b) (A.hi b) (fun z => A.test b
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g-R.card) z ∪ R))) (A.lo b+cap.cutoff+(if coin then 1 else 0))

theorem artificial_clip_ordered (A : ArtificialOrder m N n) (b : ℕ) :
    A.lo b ≤ A.hi b := by
  change -(b : ℤ)*A.M ≤ (b : ℤ)*A.L
  exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega) :
    -(b : ℤ)*(A.M : ℤ) ≤ 0).trans (by positivity)

attribute [local instance] Classical.propDecidable

end WindowTree
