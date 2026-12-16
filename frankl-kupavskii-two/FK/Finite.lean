module
public import FK.Finite10
public import FK.Finite11
public import FK.Finite12
public import FK.Finite13
public import FK.Finite14
public import FK.Finite15
public import FK.Finite16
public import FK.Finite17
public import FK.Finite19

/-!
# Finite bounds for ranks three through six

Each row proves a bound for a family of indices satisfying `FK.Finite.Context`.
The fixed data give the prefix counts of each tuple in lexicographic order
and the masks selecting indices whose counts are at most a given threshold.
The two tables are specified by the same context used for the conflict and
downward closure assumptions.

* `FiniteBits` proves digit addition without carries and a population count
  that repeatedly adds adjacent blocks of bits.
* `FiniteConflict` detects a forbidden triple by adding packed prefix counts.
  At deadline `t + 1` the bias digit is `30 - t`. The high bit of the
  six-bit sum records a violation of the deadline inequality.
* `FiniteCharge` accumulates disjoint pairs of indices. A checked conflict
  with a required index or a repetition forces one absence in each pair.
* `FiniteCheck` combines these losses with the population count of all
  excluded upper cones and the padding up to 32768 indices. At each split
  it checks the cases where the pivot is present and where it is absent.

The generated rows use separate kernel checks at each leaf.
-/
