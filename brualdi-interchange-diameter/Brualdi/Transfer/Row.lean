module

public import Brualdi.Feedback

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

private def across (P : Fin c → Finset (Fin r)) (i : Fin r) : Finset (Fin c) :=
  univ.filter fun x => i ∈ P x

private theorem rowCount_across (P : Fin c → Finset (Fin r)) (x : Fin c) :
    rowCount (across P) x = ((P x).card : ℝ) := by
  have he : (univ.filter fun i => x ∈ across P i) = P x := by
    ext i
    simp [across]
  exact congrArg (fun S : Finset (Fin r) => (S.card : ℝ)) he

private theorem imbalance_across (P N : Fin c → Finset (Fin r)) :
    imbalance (across N) (across P) = imbalance P N := by
  unfold imbalance
  simp only [rowCount_across]
  change ((∑ x, |((N x).card : ℝ) - (P x).card|) +
    ∑ i, |rowCount N i - rowCount P i|) / 2 = _
  rw [add_comm]
  simp_rw [abs_sub_comm (rowCount N _) (rowCount P _),
    abs_sub_comm ((N _).card : ℝ) ((P _).card : ℝ)]

private theorem sum_across (P : Fin c → Finset (Fin r)) (f : Fin r → Fin c → ℝ) :
    (∑ i, ∑ x ∈ across P i, f i x) = ∑ x, ∑ i ∈ P x, f i x := by
  simp only [across, sum_filter]
  rw [sum_comm]
  simp

/-- The column slack count after exchanging the two vertex classes.
The incoming neighbors in the exchanged graph are the old outgoing columns. -/
theorem row_slack (P N : Fin c → Finset (Fin r))
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1)
    (hs : ∀ u v, p u v + p v u = 1)
    (ht : ∀ u v w, p u w ≤ p u v + p v w) :
    (∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) ≤
      2 * (c : ℝ) * (totalLength P N p + imbalance P N) := by
  let q (u v : Fin c ⊕ Fin r) := p u.swap v.swap
  have h := slack_count (across N) (across P) q (fun u v => hp u.swap v.swap)
    (fun u v => hs u.swap v.swap) (fun u v w => ht u.swap v.swap w.swap)
  have len : totalLength (across N) (across P) q = totalLength P N p := by
    unfold totalLength
    rw [sum_add_distrib, sum_add_distrib, sum_across N, sum_across P, add_comm]
    rfl
  rw [len, imbalance_across] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i _
  exact add_comm _ _

end BipartiteFeedback
