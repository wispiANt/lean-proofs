module

public import FixedProof.OrderTest
public import FixedProof.Greedy.Point
public import FixedProof.Scores.Greedy

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- The chain cutoff agrees pointwise with the cutoff on the two
orders read by that chain. Both cutoffs use the same lower endpoint. -/
theorem Test.cut_eq_orders {r n m t u d K L : ℕ}
    (s : Frame r n t u d m K L) (hm : m ≤ n)
    (f : Test n m d K ((r - 1) * L) L) (σ : sides n m) :
    f.cut σ.1 = co f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) (L : ℤ)
      (wU hm σ) (wV hm σ) := by
  unfold Test.cut co Last.cut
  congr 2
  apply congrArg card
  apply filter_congr
  intro j hj
  let B := (r - 1) * L
  change j ∈ Ioc (-(B : ℤ)) (L : ℤ) at hj
  obtain ⟨jlo, jhi⟩ := mem_Ioc.mp hj
  have hB := s.B5
  have hKd := s.Bd
  have hI := s.LB
  have h3 := s.K3
  have h4 := s.N3'
  have jk : 0 ≤ (K : ℤ) + j := by omega
  have jd : (K : ℤ) + j ≤ d := by omega
  have Xsize : (K : ℤ) + j ≤ (IU n m).card := by rw [card_IU hm]; omega
  have Ysize : (d : ℤ) - K - j ≤ (OV n m).card := by rw [card_OV hm]; omega
  rw [chain_parts hm σ jk jd]
  unfold Test.onOrders
  rw [or_iff_right (not_le_of_gt jlo)]

  exact ⟨fun h =>
    ⟨jhi, Od.im_sub _ _, Od.im_sub _ _, by rw [Od.card_im, pI, card_iv (by omega) jk Xsize]; ring,
      by rw [Od.card_im, pO, card_iv (by omega) (by omega) Ysize]; ring, h⟩,
      fun h => h.2.2.2.2.2⟩


/-- The cutoff on the order space has the uniform-chain law. -/
theorem Test.avg_cut_orders {r n m t u d K L : ℕ}
    (s : Frame r n t u d m K L) (hm : m ≤ n)
    (f : Test n m d K ((r - 1) * L) L) (g : ℤ → ℝ) :
    E2 (IU n m) (OV n m) (fun w w' => g (co f.onOrders K ((d : ℤ) - K)
      ((r - 1) * L : ℕ) (L : ℤ) w w')) = avg n m (fun σ => g (f.cut σ)) :=
  (avg_E2 hm _ _ (fun σ => congrArg g (f.cut_eq_orders s hm σ))).symm

end Last
