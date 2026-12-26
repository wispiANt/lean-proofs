module

public import FranklWangUniform.Pivots

@[expose] public section

namespace FranklWangUniform

open Finset

/-- Numerator of the truncated conditional probability (p_a(r)). -/
def promotionCount (a r B : ℕ) : ℕ := min B (a - r)

theorem partner_counts_le {M m t a r s : ℕ} (hm : m ≤ M) (ha : 2 * a ≤ M + t - 1)
    (ht : 1 ≤ t) (hr : r + s + 2 = m + t) :
    promotionCount a r (M - m + 1) + promotionCount a s (M - m + 1) ≤ M - m + 1 := by
  unfold promotionCount
  omega

/-- The distinct-rank rule can use one common draw for all partner pairs:
the smaller rank gets an initial interval and its partner gets a final
interval. Only marginal probabilities are used by the additive score. -/
def DistinctPromotion (M m t a u r : ℕ) : Prop :=
  let B := M - m + 1
  let s := m + t - 2 - r
  (r < s ∧ u < promotionCount a r B) ∨ (s < r ∧ B - promotionCount a r B ≤ u)

theorem distinct_promotion_legal {M m t a u r s : ℕ} (hm : m ≤ M)
    (ha : 2 * a ≤ M + t - 1) (ht : 1 ≤ t)
    (hr : r + s + 2 = m + t) (h₁ : DistinctPromotion M m t a u r)
    (h₂ : DistinctPromotion M m t a u s) : False := by
  have hcnt := partner_counts_le hm ha ht hr
  unfold DistinctPromotion at h₁ h₂
  simp only [show m + t - 2 - r = s by omega, show m + t - 2 - s = r by omega] at h₁ h₂
  rcases h₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem distinct_promotion_card {M m t a r : ℕ} (hne : r ≠ m + t - 2 - r) :
    ((range (M - m + 1)).filter fun u =>
      @decide (DistinctPromotion M m t a u r) (by unfold DistinctPromotion; infer_instance) = true).card =
        promotionCount a r (M - m + 1) := by
  let B := M - m + 1
  let s := m + t - 2 - r
  let c := promotionCount a r B
  have hc : c ≤ B := min_le_left _ _
  rcases lt_or_gt_of_ne hne with h | h
  · have he : ((range B).filter fun u =>
        @decide (DistinctPromotion M m t a u r) (by unfold DistinctPromotion; infer_instance) = true) =
        range c := by
      ext u
      simp only [mem_filter, mem_range, decide_eq_true_eq, DistinctPromotion]
      change u < B ∧ (r < s ∧ u < c ∨ s < r ∧ B - c ≤ u) ↔ u < c
      omega
    rw [he, card_range]
  · have he : ((range B).filter fun u =>
        @decide (DistinctPromotion M m t a u r) (by unfold DistinctPromotion; infer_instance) = true) =
        Ico (B - c) B := by
      ext u
      simp only [mem_filter, mem_range, decide_eq_true_eq, DistinctPromotion, mem_Ico]
      change u < B ∧ (r < s ∧ u < c ∨ s < r ∧ B - c ≤ u) ↔ B - c ≤ u ∧ u < B
      omega
    rw [he, Nat.card_Ico]
    change B - (B - c) = c
    omega

/-- A legal deterministic outcome for the distinct-rank part of the deletion step.
No pivot on the middle rank wins in this outcome. -/
theorem distinct_resolution {n t : ℕ} {F : Family n} {Q : Finset (Fin n)} {v : Fin n}
    (M a u : ℕ) (hm : Q.card + 1 ≤ M) (hs : 2 * a ≤ M + t - 1) (ht : 1 ≤ t)
    (hv : v ∉ Q) (horder : ∀ x ∈ Q, x < v)
    (hshift : ShiftedIn (insert v Q) F) (hinc : IncreasingOn (insert v Q) F)
    (hi : PairwiseIntersecting t F) :
    let promoted := Q.powerset.filter fun S =>
      @decide (Pivotal F v S ∧ DistinctPromotion M (Q.card + 1) t a u S.card)
        (by unfold Pivotal DistinctPromotion; infer_instance) = true
    IncreasingOn Q (resolve Q F promoted) ∧ PairwiseIntersecting t (resolve Q F promoted) := by
  dsimp only
  refine (resolve_pivots hv horder hshift hinc hi ?_ ?_).2
  · intro S hS
    obtain ⟨h, hwin, _⟩ := by simpa only [mem_filter, mem_powerset, decide_eq_true_eq] using hS
    exact ⟨h, hwin⟩
  · intro S hS T hT
    obtain ⟨hSq, hSp, huS⟩ := by simpa only [mem_filter, mem_powerset, decide_eq_true_eq] using hS
    obtain ⟨hTq, hTp, huT⟩ := by simpa only [mem_filter, mem_powerset, decide_eq_true_eq] using hT
    by_contra! hconf
    have hc := (pivotal_conflict hi hshift hv horder hSp hTp hSq hTq hconf).2.2
    exact distinct_promotion_legal hm hs ht (by omega) huS huT


/-- A middle-rank promotion can be combined with all the distinct-rank
promotions by promoting middle-rank pivots that avoid a selected point.
The optional point also allows an outcome with no middle-rank promotion. -/
theorem joint_resolution {n t : ℕ} {F : Family n} {Q : Finset (Fin n)} {v : Fin n}
    (M a u : ℕ) (w : Option (Fin n))
    (hw : ∀ x, w = some x → x ∈ Q)
    (hm : Q.card + 1 ≤ M) (hs : 2 * a ≤ M + t - 1) (ht : 1 ≤ t)
    (hv : v ∉ Q) (horder : ∀ x ∈ Q, x < v)
    (hshift : ShiftedIn (insert v Q) F) (hinc : IncreasingOn (insert v Q) F)
    (hi : PairwiseIntersecting t F) {promoted : Family n}
    (hpromoted : ∀ S ∈ promoted, S ⊆ Q ∧ Pivotal F v S ∧
      (DistinctPromotion M (Q.card + 1) t a u S.card ∨
        (2 * S.card + 2 = Q.card + 1 + t ∧ ∃ x, w = some x ∧ x ∉ S))) :
    IncreasingOn Q (resolve Q F promoted) ∧ PairwiseIntersecting t (resolve Q F promoted) := by
  refine (resolve_pivots hv horder hshift hinc hi
    (fun S hS => ⟨(hpromoted S hS).1, (hpromoted S hS).2.1⟩) ?_).2
  intro S hS T hT
  obtain ⟨hSq, hSp, huS⟩ := hpromoted S hS
  obtain ⟨hTq, hTp, huT⟩ := hpromoted T hT
  by_contra! hconf
  obtain ⟨_, hcover, hc⟩ := pivotal_conflict hi hshift hv horder hSp hTp hSq hTq hconf
  have hpartner : S.card + T.card + 2 = Q.card + 1 + t := by omega
  rcases huS with hhS | ⟨hSr, x, hx, hxS⟩ <;> rcases huT with hhT | ⟨hTr, y, hy, hyT⟩
  · exact distinct_promotion_legal hm hs ht hpartner hhS hhT
  · have he : S.card = Q.card + 1 + t - 2 - S.card := by omega
    unfold DistinctPromotion at hhS
    simp only [← he, lt_self_iff_false, false_and, or_self] at hhS
  · have he : T.card = Q.card + 1 + t - 2 - T.card := by omega
    unfold DistinctPromotion at hhT
    simp only [← he, lt_self_iff_false, false_and, or_self] at hhT
  · have hxy : x = y := Option.some.inj (hx.symm.trans hy)
    have hQ := hw x hx
    rw [← hcover, mem_union] at hQ
    exact hQ.elim hxS (fun h => hyT (hxy ▸ h))

end FranklWangUniform
