module

public import LST.Blocks
public import LST.Weights

@[expose] public section

namespace LST
open Finset
variable {n t r : ℕ} {A B : Family n} {p : ℝ}

theorem small_product (h : Cross t A B) (hn : n < t) (p : ℝ) :
    μ p A * μ p B = 0 := by
  rcases A.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · simp [e, μ]
  rcases B.eq_empty_or_nonempty with e | ⟨b,hb⟩
  · simp [e, μ]
  have hc : (a ∩ b).card ≤ n := by simpa using card_le_univ (a ∩ b)
  exact (hn.not_ge ((h a ha b hb).trans hc)).elim

theorem zero_product (ht : 1 ≤ t) (h : Cross t A B) :
    μ 0 A * μ 0 B = 0 := by
  rcases B.eq_empty_or_nonempty with e | ⟨b,hb⟩
  · simp [e, μ]
  apply mul_eq_zero_of_left
  refine sum_eq_zero fun a ha => ?_
  have hc := (ht.trans (h a ha b hb)).trans (card_le_card inter_subset_left)
  rw [zero_pow (by omega : a.card ≠ 0), zero_mul]

theorem small_strict (hp : 0 < p) (hq : p < 1/2) (h : Cross t A B) (hn : n < t) :
    μ p A * μ p B < G p t r ^ 2 := by
  rw [small_product h hn]
  exact pow_pos (G_pos hp (by linarith) _ _) _

theorem winners_attain (hp : 0 < p) (hq : p < 1/2) (ht : 1 ≤ t) (hr : Wins p t r)
    (hw : ∃ j, Wins p t j ∧ Common t j A B) :
    Cross t A B ∧ μ p A * μ p B = G p t r ^ 2 := by
  obtain ⟨j,hj,I,hI,rfl,rfl⟩ := hw
  exact ⟨block_cross hI, by rw [block_measure p hI, (wins_eq hp hq ht hr).mpr hj, sq]⟩
end LST
