module

public import Alspach.BMRestCSegment2

@[expose] public section

/-! BM `h = 1` rest: gadget B, the cover of differences 2 and 4. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
theorem vB_cov {a : ℕ} (hn : 18 ≤ n) (h6 : n % 6 = 0) :
    ∀ x < n, ∀ s ∈ ({2, 4} : Finset ℕ), s(((x : ℕ) : ZMod n), ((x + s : ℕ) : ZMod n)) ∈
      edgesOf (u1 n a :: u2 n a :: (tris n (QB n) ++ [BM31.hl n (vB n)])) := by
  intro x hx s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact vB_cov2 hn h6 x hx
  · exact vB_cov4 hn h6 x hx

theorem gadgetB {a : ℕ} {T : List (ℕ × ℕ)} {S : Finset ℕ} (hn : 18 ≤ n) (h6 : n % 6 = 0)
    (hT : DTPL n ((1, a) :: (3, a - 1) :: T) S) (ha : 4 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hS : S = Finset.Icc 1 (n / 2 - 1) \ {2, 4}) : Head n := by
  subst hS
  refine trade (G := {2, 4}) (Q := QB n) (v := vB n) (by omega) (by omega) hT ha ha2
    Finset.sdiff_disjoint ?_ (qb_ok hn h6) (qb_sub hn h6) (vB_lt hn h6) (vB_inj hn h6)
    (vB_sub hn h6) (vB_01 hn h6) (vB_2m hn h6) (vB_cov hn h6) ?_
  · ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  · rw [qb_len, show ({2, 4} : Finset ℕ).card = 2 by decide]; omega



end BMRest
end Alspach
