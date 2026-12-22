module

public import EH26.ExtractSample
public import EH26.GeoHalf

/-! Choose a sufficiently large dyadic minimizing instance. The half
bound lets us use the same numerical loss for arbitrarily large z. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Geo.Words.Game

structure Suitable {k : Nat} (P : Population k) (n m d : Nat) : Prop where
  sparse : P.Sparse n
  size : target k + tol k ≤ P.expected (stat k m 0)
  stages : ∀ j, 1 ≤ j → j < k → P.expected (stat k m j) + tol k ≤ price k j + eta k
  tariffBound : P.expected (tariff k) * discount k ≤ Geo.scale (2^d) + eta k

end EH26.Extract
