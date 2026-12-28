module

public import FixedProof.LastTools.Quantile2

@[expose] public section

/-!
# The bisection of Proposition 13: marked sets, normal partial sums, the pointwise error

Positions are `α, …, α+l-1`. An interval of length `l ≥ 2` is split after `s = ⌊l/2⌋` positions, and the split uses the
coordinate `w (α+s)`. Different intervals use different coordinates.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

/-- The count of the left half. -/
noncomputable def qsplit (l k : ℕ) (x : ℝ) : ℕ := qhyp l k (l / 2) (Phi x)

/-- The marked set in `α, …, α+l-1` with `k` marked positions. -/
noncomputable def bld (l α k : ℕ) (w : ℕ → ℝ) : Finset ℕ :=
  if l ≤ 1 then (if k = 0 then ∅ else Ico α (α + l))
  else bld (l / 2) α (qsplit l k (w (α + l / 2))) w ∪
    bld (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) w
termination_by l
decreasing_by all_goals omega

/-- The partial sums over the first `i` positions, `S` being the sum over the interval. -/
noncomputable def gsum (l α : ℕ) (S : ℝ) (i : ℕ) (w : ℕ → ℝ) : ℝ :=
  if l ≤ 1 then (if i = 0 then 0 else S)
  else if i ≤ l / 2 then
    gsum (l / 2) α ((l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2)) i w
  else (l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2) +
    gsum (l - l / 2) (α + l / 2)
      (S - ((l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2)))
      (i - l / 2) w
termination_by l
decreasing_by all_goals omega

/-- The height at `i` of the tent over the interval with its top at the split point. -/
noncomputable def tent (l i : ℕ) : ℝ :=
  if i ≤ l / 2 then (i : ℝ) / (l / 2 : ℕ) else ((l : ℝ) - i) / (l - (l / 2 : ℕ))

/-- The bound for the error at position `i`: the sum over the intervals containing `i` of the tents times the errors
of Lemma 12. -/
noncomputable def maj (C p : ℝ) (l α k i : ℕ) (w : ℕ → ℝ) : ℝ :=
  if l ≤ 1 then 0
  else tent l i * (C * (1 + w (α + l / 2) ^ 2 + (k - l * p) ^ 2 / l)) +
    if i ≤ l / 2 then maj C p (l / 2) α (qsplit l k (w (α + l / 2))) i w
    else maj C p (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) (i - l / 2) w
termination_by l
decreasing_by all_goals omega

/-- The quantile lies in the support. -/
lemma qhyp_support {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) (x : ℝ) :
    qhyp l k s (Phi x) ≤ s ∧ qhyp l k s (Phi x) ≤ k ∧ k - qhyp l k s (Phi x) ≤ l - s ∧
      0 < hyp l k s (qhyp l k s (Phi x)) := by
  have h1 := qhyp_le hk hs (Phi_lt_one x).le
  have h2 := qhyp_mem hk hs (Phi_lt_one x).le
  have h3 : 0 < hyp l k s (qhyp l k s (Phi x)) := by
    rw [sum_range_succ] at h2
    rcases Nat.eq_zero_or_pos (qhyp l k s (Phi x)) with h | h
    · rw [h] at h2 ⊢; simp at h2; exact (Phi_pos x).trans_le h2
    · have h4 := qhyp_lt (l := l) (k := k) (s := s) (u := Phi x) (a := qhyp l k s (Phi x) - 1) (by omega)
      rw [Nat.sub_add_cancel h] at h4
      linarith
  have h4 := h3
  unfold hyp at h4
  rw [ite_eq_left h1] at h4
  refine ⟨h1, ?_, ?_, h3⟩
  · by_contra hc
    rw [Nat.choose_eq_zero_of_lt (not_le.1 hc)] at h4; simp at h4
  · by_contra hc
    rw [Nat.choose_eq_zero_of_lt (by omega : l - k < s - qhyp l k s (Phi x))] at h4; simp at h4

lemma qsplit_support {l k : ℕ} (hk : k ≤ l) (x : ℝ) :
    qsplit l k x ≤ l / 2 ∧ qsplit l k x ≤ k ∧ k - qsplit l k x ≤ l - l / 2 :=
  let h := qhyp_support hk (Nat.div_le_self l 2) x
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma bld_subset (l : ℕ) : ∀ (α k : ℕ) (w : ℕ → ℝ), bld l α k w ⊆ Ico α (α + l) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w
    rw [bld]
    split_ifs with h1 h2
    · simp
    · exact subset_rfl
    · refine union_subset ((ih _ (by omega) _ _ _).trans ?_) ((ih _ (by omega) _ _ _).trans ?_)
      · exact Ico_subset_Ico le_rfl (by omega)
      · exact Ico_subset_Ico (by omega) (by omega)

lemma bld_disj (l α k k' : ℕ) (w w' : ℕ → ℝ) :
    Disjoint (bld (l / 2) α k w) (bld (l - l / 2) (α + l / 2) k' w') :=
  disjoint_of_subset_left (bld_subset _ _ _ _) (disjoint_of_subset_right (bld_subset _ _ _ _)
    (Ico_disjoint_Ico_consecutive _ _ _))

lemma bld_card (l : ℕ) : ∀ (α k : ℕ) (w : ℕ → ℝ), k ≤ l → (bld l α k w).card = k := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w hk
    rw [bld]
    split_ifs with h1 h2
    · rw [h2]; rfl
    · rw [Nat.card_Ico]; omega
    · obtain ⟨a1, a2, a3⟩ := qsplit_support hk (w (α + l / 2))
      rw [card_union_of_disjoint (bld_disj _ _ _ _ _ _), ih _ (by omega) _ _ _ a1,
        ih _ (by omega) _ _ _ a3]
      omega

/-- `bld` depends only on the coordinates strictly inside the interval. -/
lemma bld_congr (l : ℕ) : ∀ (α k : ℕ) (w w' : ℕ → ℝ), (∀ m, α < m → m < α + l → w m = w' m) →
    bld l α k w = bld l α k w' := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w w' hw
    by_cases h1 : l ≤ 1
    · rw [bld, bld.eq_1 l α k w', ite_eq_left h1, ite_eq_left h1]
    · rw [bld, bld.eq_1 l α k w', ite_eq_right h1, ite_eq_right h1, hw (α + l / 2) (by omega) (by omega),
        ih _ (by omega) _ _ w w' fun m h3 h4 => hw m h3 (by omega),
        ih _ (by omega) _ _ w w' fun m h3 h4 => hw m (by omega) (by omega)]

/-- The number of marked positions among the first `i`. -/
noncomputable def cnt (l α k i : ℕ) (w : ℕ → ℝ) : ℕ := ((bld l α k w).filter fun x => x < α + i).card

lemma cnt_split {l α k i : ℕ} {w : ℕ → ℝ} (hl : 1 < l) (hk : k ≤ l) :
    cnt l α k i w = if i ≤ l / 2 then cnt (l / 2) α (qsplit l k (w (α + l / 2))) i w
      else qsplit l k (w (α + l / 2)) +
        cnt (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) (i - l / 2) w := by
  obtain ⟨a1, a2, a3⟩ := qsplit_support hk (w (α + l / 2))
  have e : bld l α k w = bld (l / 2) α (qsplit l k (w (α + l / 2))) w ∪
      bld (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) w := by
    rw [bld, ite_eq_right (by omega)]
  unfold cnt
  rw [e, filter_union, card_union_of_disjoint (disjoint_filter_filter (bld_disj _ _ _ _ _ _))]
  have s1 := bld_subset (l / 2) α (qsplit l k (w (α + l / 2))) w
  have s2 := bld_subset (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) w
  split_ifs with h
  · have : (bld (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) w).filter
        (fun x => x < α + i) = ∅ := filter_eq_empty_iff.2 fun x hx => by
      have := mem_Ico.1 (s2 hx); omega
    rw [this, card_empty, add_zero]
  · have : (bld (l / 2) α (qsplit l k (w (α + l / 2))) w).filter (fun x => x < α + i) =
        bld (l / 2) α (qsplit l k (w (α + l / 2))) w := filter_eq_self.2 fun x hx => by
      have := mem_Ico.1 (s1 hx); omega
    rw [this, bld_card _ _ _ _ a1, show α + l / 2 + (i - l / 2) = α + i by omega]

lemma cnt_zero (l α k : ℕ) (w : ℕ → ℝ) : cnt l α k 0 w = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx; have := mem_Ico.1 (bld_subset _ _ _ _ hx); omega

lemma cnt_full {l k : ℕ} (α : ℕ) (w : ℕ → ℝ) (hk : k ≤ l) : cnt l α k l w = k := by
  unfold cnt
  rw [filter_eq_self.2 fun x hx => (mem_Ico.1 (bld_subset _ _ _ _ hx)).2, bld_card _ _ _ _ hk]

/-- **The pointwise error of the bisection.** -/
theorem dev_le {p₀ C : ℝ} (hC : ∀ (l k : ℕ) (p z : ℝ), 2 ≤ l →
    k ≤ l → p₀ ≤ p → p ≤ 1 - p₀ →
    |(qhyp l k (l / 2) (Phi z) : ℝ) - (l / 2 : ℕ) * (k / l) -
      √(p * (1 - p)) * √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * z| ≤
      C * (1 + z ^ 2 + (k - l * p) ^ 2 / l)) {p : ℝ} (hp1 : p₀ ≤ p) (hp2 : p ≤ 1 - p₀) (w : ℕ → ℝ)
    (l : ℕ) : ∀ (α k i : ℕ) (S : ℝ), k ≤ l → i ≤ l →
    |(cnt l α k i w : ℝ) - i * (k / l) - √(p * (1 - p)) * (gsum l α S i w - i * (S / l))| ≤
      maj C p l α k i w := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k i S hk hi
    rw [maj, gsum]
    by_cases h1 : l ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [cnt_zero]; simp
      · have hi1 : i = l := by omega
        have hl1 : l = 1 := by omega
        subst hi1; subst hl1
        rw [cnt_full α w hk]; simp
    rw [ite_eq_right h1, ite_eq_right h1, cnt_split (by omega) hk]
    obtain ⟨a1, a2, a3⟩ := qsplit_support hk (w (α + l / 2))
    have hq := hC l k p (w (α + l / 2)) (by omega) hk hp1 hp2
    change |(qsplit l k (w (α + l / 2)) : ℝ) - _ - _| ≤ _ at hq
    set q := qsplit l k (w (α + l / 2)) with hqd
    set σ := √(p * (1 - p))
    set τ := √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l : ℝ)
    set x := w (α + l / 2)
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hs0 : (0 : ℝ) < (l / 2 : ℕ) := by exact_mod_cast (by omega : 0 < l / 2)
    have hs1 : (0 : ℝ) < (l : ℝ) - (l / 2 : ℕ) := by
      rw [sub_pos]; exact_mod_cast (by omega : l / 2 < l)
    have hiR : (i : ℝ) ≤ l := by exact_mod_cast hi
    set s : ℕ := l / 2 with hs
    set S' : ℝ := (s : ℝ) / l * S + τ * x with hS'
    by_cases h2 : i ≤ s
    · rw [show tent l i = (i : ℝ) / s from ite_eq_left h2]
      simp only [ite_eq_left h2]
      have ih1 := ih s (by omega) α q i S' a1 h2
      have hθ : 0 ≤ (i : ℝ) / s := by positivity
      have e : (cnt s α q i w : ℝ) - i * (k / l) - σ * (gsum s α S' i w - i * (S / l)) =
          (i : ℝ) / s * ((q : ℝ) - s * (k / l) - σ * τ * x) +
          ((cnt s α q i w : ℝ) - i * (q / s) - σ * (gsum s α S' i w - i * (S' / s))) := by
        rw [hS']; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih1)
      rw [abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left hq hθ
    · rw [show tent l i = ((l : ℝ) - i) / (l - s) from ite_eq_right h2]
      simp only [ite_eq_right h2]
      have ih1 := ih (l - s) (by omega) (α + s) (k - q) (i - s) (S - S') a3 (by omega)
      have hθ : 0 ≤ ((l : ℝ) - i) / (l - s) := div_nonneg (by linarith) hs1.le
      rw [Nat.cast_sub (by omega : s ≤ l), Nat.cast_sub (by omega : s ≤ i), Nat.cast_sub a2] at ih1
      push_cast
      have e : (q : ℝ) + (cnt (l - s) (α + s) (k - q) (i - s) w : ℝ) - i * (k / l) -
          σ * (S' + gsum (l - s) (α + s) (S - S') (i - s) w - i * (S / l)) =
          ((l : ℝ) - i) / (l - s) * ((q : ℝ) - s * (k / l) - σ * τ * x) +
          ((cnt (l - s) (α + s) (k - q) (i - s) w : ℝ) - (i - s) * ((k - q) / (l - s)) -
            σ * (gsum (l - s) (α + s) (S - S') (i - s) w - (i - s) * ((S - S') / (l - s)))) := by
        rw [hS']; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih1)
      rw [abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left hq hθ

end LastTools
