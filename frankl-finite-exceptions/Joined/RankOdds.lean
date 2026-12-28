module

public import Joined.BinomialConversion
public import Joined.Last.Avg
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

theorem positive_rank_card {a : Parameters} (b : Split a) (j : ℕ)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hj : j ≤ b.g) :
    (b.rank j).card = b.m.choose (b.K + j) * b.N.choose (b.g - j) := by
  have heq : b.rank j = Last.slice a.n b.m a.d (b.K + j) := by
    ext X
    rw [Split.rank, mem_filter, Window.mem_slice, Last.mem_slice]
    change X.card = a.d ∧ (prefixCount b.m X : ℤ) - b.K = j ↔
      X.card = a.d ∧ prefixCount b.m X = b.K + j
    omega
  have hj' : b.K + j ≤ a.d := by unfold Split.g at hj; omega
  rw [heq, Last.card_slice hm hj']
  congr 2
  unfold Split.g
  omega

/-- The weighted rank identity of the conversion in §22.3(3), written
without division by either endpoint atom. -/
theorem weighted_rank_odds_conversion {a : Parameters} (b : Split a) (j : ℕ)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hjg : j ≤ b.g)
    (hin : b.K + j ≤ b.m) (hout : b.g ≤ b.N)
    (ha : b.a ∈ Set.Ioo 0 1) (he : b.e ∈ Set.Ioo 0 1) :
    b.W 0 * (endpointAtom b.m (b.K + j) b.a * endpointAtom b.N (b.g - j) b.e) *
        Real.exp (b.ell * j) =
      b.W j * (endpointAtom b.m b.K b.a * endpointAtom b.N b.g b.e) := by
  have h0 := positive_rank_card b 0 hm hK (Nat.zero_le _)
  simp only [Nat.cast_zero, Nat.add_zero, Nat.sub_zero] at h0
  have hconv := binomial_odds_conversion b.m b.N b.K b.g j b.a b.e ha he hin hout hjg
  calc
    _ = b.W 0 * (endpointAtom b.m (b.K + j) b.a * endpointAtom b.N (b.g - j) b.e *
        Real.exp (b.ell * j)) := by ring
    _ = _ := by
      unfold Split.ell
      rw [mul_comm b.e (1 - b.a), hconv]
      rw [Split.W, Split.W, h0, positive_rank_card b j hm hK hjg]
      unfold endpointAtom
      push_cast
      ring

end WindowRanks
