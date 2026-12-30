module

public import Spanning.EulerBinom
public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler

def saving (k a : Nat) := if a = 3 then 3*(k-2)/2 else a*(k-a)+a-1
def loss (k a : Nat) := if a = 3 then 0 else 2*k-1-a

def top (k a : Nat) :=
  binom (3*k) a * (2^loss k a * (4^(k+a-1))^(a-1))

def bottom (k a : Nat) :=
  2^saving k a * central (k+a-1)^(a-1)

def Budget (k : Nat) : Prop :=
  ∃ (D : Nat) (cost : Nat → Nat), 0 < D ∧
    ((List.range ((k+1)/2+1)).map cost).sum < D ∧
    ∀ a, 3 ≤ a → a ≤ (k+1)/2 → D * top k a ≤ cost a * bottom k a

end Spanning.Euler
