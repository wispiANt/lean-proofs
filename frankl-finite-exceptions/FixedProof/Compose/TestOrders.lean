module

public import FixedProof.OrderTest
public import FixedProof.Scores.Split43a
public import FixedProof.Greedy.Lemma32

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {r n t u d m K B L : ℕ}

theorem Test.onOrders_chain (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (σ : sides n m) {j : ℤ} (hj : j ∈ Ioc (-((((r - 1) * L : ℕ) : ℤ))) (L : ℤ)) :
    f.acc j (chain m d σ.1 (rank K j)) ↔
      f.onOrders j ((wU s.mln σ).im (pI _ K j)) ((wV s.mln σ).im (pO _ ((d : ℤ) - K) j)) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
  have hb := hn.LB.2
  have hjB : |j| ≤ (((r - 1) * L : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hK : (((r - 1) * L : ℕ) : ℤ) ≤ K := by
    exact_mod_cast (show (r - 1) * L ≤ K by have := s.B5; omega)
  have hd : (K : ℤ) + L ≤ d := by have := s.Bd; have := s.LB; omega
  rw [chain_parts s.mln σ (by omega) (by omega)]
  obtain ⟨cX, cY⟩ := Sc.Num.cards hn hjB
  unfold Test.onOrders
  simp only [not_le.mpr hlo, false_or, hhi, true_and, (wU s.mln σ).im_sub,
    (wV s.mln σ).im_sub, (wU s.mln σ).card_im, (wV s.mln σ).card_im, cX, cY]

theorem Test.cut_co (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (σ : sides n m) :
    f.cut σ.1 = co f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
      (wU s.mln σ) (wV s.mln σ) := by
  classical
  unfold Test.cut co Last.cut
  congr 3
  refine filter_congr fun j hj => ?_
  exact f.onOrders_chain s hn σ hj

theorem Test.cut_iff_acc (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (σ : sides n m) {j : ℤ} (hj : j ∈ Ioc (-((((r - 1) * L : ℕ) : ℤ))) (L : ℤ)) :
    j ≤ f.cut σ.1 ↔ f.acc j (chain m d σ.1 (rank K j)) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
  rw [f.cut_co s hn σ, f.onOrders_chain s hn σ hj]
  exact co_iff f.onOrders_nest hn.room (wU s.mln σ) (wV s.mln σ) hlo hhi

theorem Test.layerMeans_eq (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (c : Fin n → ℝ) (p : ℝ → ℝ) :
    MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L (gd c p) =
      ∑ j ∈ Ioc (-((((r - 1) * L : ℕ) : ℤ))) (L : ℤ), avg n m (fun σ =>
        (ii (f.acc j (chain m d σ (rank K j))) - Last.st j) * p (lin c (chain m d σ (rank K j)))) := by
  classical
  unfold MM
  refine sum_congr rfl fun j hj => ?_
  symm
  apply avg_E2 s.mln
  intro σ
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
  have hb := hn.LB.2
  have hK : (((r - 1) * L : ℕ) : ℤ) ≤ K := by
    exact_mod_cast (show (r - 1) * L ≤ K by have := s.B5; omega)
  have hd : (K : ℤ) + L ≤ d := by have := s.Bd; have := s.LB; omega
  have de := chain_parts s.mln σ (K := K) (d := d) (l := j) (by omega) (by omega)
  have dis : Disjoint ((wU s.mln σ).im (pI _ K j)) ((wV s.mln σ).im (pO _ ((d : ℤ) - K) j)) :=
    disjoint_left.mpr fun x hx hy => (mem_compl.mp ((wV s.mln σ).im_sub _ hy))
      ((wU s.mln σ).im_sub _ hx)
  simp only [atR, lay]
  rw [show ii (f.acc j (chain m d σ.1 (rank K j))) = ii (f.onOrders j
      ((wU s.mln σ).im (pI _ K j)) ((wV s.mln σ).im (pO _ ((d : ℤ) - K) j))) by
    exact if_congr (f.onOrders_chain s hn σ hj) rfl rfl]
  rw [de]
  unfold gd lin
  rw [sum_union dis]

end Last
