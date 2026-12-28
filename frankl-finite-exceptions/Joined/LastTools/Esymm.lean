module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

universe u v w

/-!
# Elementary symmetric sums and weighted random subsets (Lemma 27)
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type u} [decAlpha : DecidableEq α]

/-- The elementary symmetric sum of degree `k` of the weights `w` on `M`. -/
def es (M : Finset α) (w : α → ℝ) (k : ℕ) : ℝ := ∑ S ∈ M.powersetCard k, ∏ x ∈ S, w x

/-- The mean of `f S` for a random `D`-subset `S` of `M` with probability proportional to `∏ x ∈ S, w x`. -/
noncomputable def wmean (M : Finset α) (w : α → ℝ) (D : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ M.powersetCard D, (∏ x ∈ S, w x) * f S) / es M w D

/-- The probability that `J ⊆ S` for the weighted random `D`-subset `S` of `M`. -/
noncomputable def wincl (M : Finset α) (w : α → ℝ) (D : ℕ) (J : Finset α) : ℝ :=
  wmean M w D fun S => if J ⊆ S then 1 else 0

variable {M : Finset α} {w : α → ℝ}

@[simp] lemma es_zero (M : Finset α) (w : α → ℝ) : es M w 0 = 1 := by simp [es]

lemma es_nonneg (hw : ∀ x ∈ M, 0 ≤ w x) (k : ℕ) : 0 ≤ es M w k :=
  sum_nonneg fun _ hS => prod_nonneg fun _ hx => hw _ ((mem_powersetCard.1 hS).1 hx)

lemma es_pos (hw : ∀ x ∈ M, 0 < w x) {k : ℕ} (hk : k ≤ M.card) : 0 < es M w k :=
  sum_pos (fun _ hS => prod_pos fun _ hx => hw _ ((mem_powersetCard.1 hS).1 hx))
    (powersetCard_nonempty.2 hk)

lemma es_eq_zero {k : ℕ} (hk : M.card < k) : es M w k = 0 := by
  simp [es, powersetCard_eq_empty.2 hk]

/-- Splitting a sum over `(k+1)`-sets by the membership of `x`. -/
lemma sum_split (f : Finset α → ℝ) {x : α} (hx : x ∉ M) (k : ℕ) :
    ∑ S ∈ (insert x M).powersetCard (k + 1), f S =
      ∑ S ∈ M.powersetCard (k + 1), f S + ∑ S ∈ M.powersetCard k, f (insert x S) := by
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro S hS T hT h
    have h1 : x ∉ S := fun h => hx ((mem_powersetCard.1 hS).1 h)
    have h2 : x ∉ T := fun h => hx ((mem_powersetCard.1 hT).1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro S hS hT
    obtain ⟨T, _, rfl⟩ := mem_image.1 hT
    exact hx ((mem_powersetCard.1 hS).1 (mem_insert_self _ _))

lemma es_insert {x : α} (hx : x ∉ M) (k : ℕ) :
    es (insert x M) w (k + 1) = es M w (k + 1) + w x * es M w k := by
  rw [es, sum_split _ hx, es, es, mul_sum]
  congr 1
  exact sum_congr rfl fun S hS => prod_insert fun h => hx ((mem_powersetCard.1 hS).1 h)

lemma es_erase {x : α} (hx : x ∈ M) (k : ℕ) :
    es M w (k + 1) = es (M.erase x) w (k + 1) + w x * es (M.erase x) w k := by
  conv_lhs => rw [← insert_erase hx]
  exact es_insert (notMem_erase x M) k

/-- The sets containing `x`. -/
lemma sum_mem (f : Finset α → ℝ) {x : α} (hx : x ∈ M) (k : ℕ) :
    ∑ S ∈ M.powersetCard (k + 1), (∏ y ∈ S, w y) * (if x ∈ S then f S else 0) =
      w x * ∑ S ∈ (M.erase x).powersetCard k, (∏ y ∈ S, w y) * f (insert x S) := by
  conv_lhs => rw [← insert_erase hx]
  rw [sum_split _ (notMem_erase x M), mul_sum]
  have h0 : ∑ S ∈ (M.erase x).powersetCard (k + 1),
      (∏ y ∈ S, w y) * (if x ∈ S then f S else 0) = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [ite_eq_right fun h => notMem_erase x M ((mem_powersetCard.1 hS).1 h), mul_zero]
  rw [h0, zero_add]
  refine sum_congr rfl fun S hS => ?_
  rw [ite_eq_left (mem_insert_self _ _),
    prod_insert fun h => notMem_erase x M ((mem_powersetCard.1 hS).1 h), mul_assoc]

lemma succ_mul_es (k : ℕ) :
    ((k : ℝ) + 1) * es M w (k + 1) = ∑ x ∈ M, w x * es (M.erase x) w k := by
  have h : ∀ x ∈ M, w x * es (M.erase x) w k =
      ∑ S ∈ M.powersetCard (k + 1), (∏ y ∈ S, w y) * (if x ∈ S then 1 else 0) := by
    intro x hx
    rw [sum_mem (fun _ => 1) hx]
    simp [es]
  rw [sum_congr rfl h, sum_comm, es, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
  rw [← mul_sum, sum_ite_mem, inter_eq_right.2 hS, sum_const, hc, mul_comm]
  simp

/-- **Lemma 27 (a)**, upper bound. -/
theorem es_succ_le (hw : ∀ x ∈ M, 0 ≤ w x) (k : ℕ) :
    ((k : ℝ) + 1) * es M w (k + 1) ≤ (∑ x ∈ M, w x) * es M w k := by
  rw [succ_mul_es, sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
  exact sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset _ _)) fun S hS _ =>
    prod_nonneg fun y hy => hw y ((mem_powersetCard.1 hS).1 hy)

/-- **Lemma 27 (a)**, lower bound. -/
theorem le_es_succ (hw : ∀ x ∈ M, 0 ≤ w x) {B : ℝ} (hB : ∀ x ∈ M, w x ≤ B) (k : ℕ) :
    ((∑ x ∈ M, w x) - k * B) * es M w k ≤ ((k : ℝ) + 1) * es M w (k + 1) := by
  have h : ∀ x ∈ M, w x * es (M.erase x) w k =
      ∑ S ∈ M.powersetCard k, (∏ y ∈ S, w y) * (if x ∈ S then 0 else w x) := by
    intro x hx
    have hs : (M.erase x).powersetCard k = (M.powersetCard k).filter (fun S => x ∉ S) := by
      ext S
      simp only [mem_powersetCard, mem_filter, subset_erase]
      tauto
    rw [es, hs, sum_filter, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : x ∈ S <;> simp [hS, mul_comm]
  rw [succ_mul_es, sum_congr rfl h, sum_comm, es, mul_sum]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun y hy => hw y (hS hy))
  have h1 : ∑ x ∈ M, (if x ∈ S then 0 else w x) = ∑ x ∈ M, w x - ∑ x ∈ S, w x := by
    rw [← sum_sdiff hS, ← sum_sdiff (f := w) hS, add_sub_cancel_right,
      sum_eq_zero (s := S) (fun x hx => ite_eq_left hx), add_zero]
    exact sum_congr rfl fun x hx => ite_eq_right (mem_sdiff.1 hx).2
  have h2 : ∑ x ∈ S, w x ≤ k * B := by
    rw [← hc, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => hB x (hS hx)
  linarith

/-- Log-concavity in the form that is stable under adding a weight. -/
lemma es_mul_le (M : Finset α) (hw : ∀ x ∈ M, 0 ≤ w x) :
    ∀ j k : ℕ, j ≤ k → es M w j * es M w (k + 2) ≤ es M w (j + 1) * es M w (k + 1) := by
  induction M using Finset.induction_on with
  | empty =>
    intro j k _
    rw [es_eq_zero (k := k + 2) (by simp), mul_zero]
    exact mul_nonneg (es_nonneg hw _) (es_nonneg hw _)
  | insert x M hx ih =>
    have hx0 : 0 ≤ w x := hw x (mem_insert_self _ _)
    have ih := ih fun y hy => hw y (mem_insert_of_mem hy)
    have hn := es_nonneg (M := M) (w := w) fun y hy => hw y (mem_insert_of_mem hy)
    intro j k hjk
    have hk : es M w j * es M w (k + 1) ≤ es M w (j + 1) * es M w k := by
      rcases hjk.eq_or_lt with rfl | h
      · rw [mul_comm]
      · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        exact ih j k (by omega)
    rcases j with _ | j
    · rw [es_insert hx, es_insert hx, es_insert hx, es_zero, es_zero]
      have := ih 0 k (by omega)
      rw [es_zero] at this hk
      nlinarith [mul_nonneg hx0 (hn (k + 1)), mul_nonneg hx0 (sub_nonneg.2 hk),
        mul_nonneg (mul_nonneg hx0 hx0) (hn k)]
    · rw [es_insert hx, es_insert hx, es_insert hx, es_insert hx]
      have h1 := ih (j + 1) k hjk
      have h2 : es M w j * es M w (k + 2) ≤ es M w (j + 2) * es M w k :=
        (ih j k (by omega)).trans hk
      have h3 : es M w j * es M w (k + 1) ≤ es M w (j + 1) * es M w k := by
        obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        exact ih j k (by omega)
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 h2),
        mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 h3)]

/-- **Lemma 27 (c)**, log-concavity. -/
theorem es_log_concave (hw : ∀ x ∈ M, 0 ≤ w x) (k : ℕ) :
    es M w k * es M w (k + 2) ≤ es M w (k + 1) ^ 2 := by
  rw [sq]; exact es_mul_le M hw k k le_rfl

/-- Exchange identity behind Lemma 27 (b) and (d). -/
lemma es_erase_sub {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) (k : ℕ) :
    es (M.erase x) w (k + 1) - es (M.erase y) w (k + 1) =
      (w y - w x) * es ((M.erase x).erase y) w k := by
  rw [es_erase (mem_erase.2 ⟨hxy.symm, hy⟩), es_erase (M := M.erase y) (mem_erase.2 ⟨hxy, hx⟩),
    erase_right_comm]
  ring

/-- One step of Maclaurin's inequality. -/
lemma card_mul_es_succ_le (hw : ∀ x ∈ M, 0 ≤ w x) {k : ℕ} (hk : k ≤ M.card) :
    (M.card : ℝ) * (((k : ℝ) + 1) * es M w (k + 1)) ≤
      (∑ x ∈ M, w x) * (((M.card : ℝ) - k) * es M w k) := by
  have hanti : AntivaryOn w (fun x => es (M.erase x) w k) (M : Set α) := by
    intro x hx y hy h
    rcases k with _ | k
    · simp at h
    · have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ h
      by_contra hc
      push Not at hc
      have := es_erase_sub (w := w) hx hy hxy k
      have h0 : 0 ≤ es ((M.erase x).erase y) w k :=
        es_nonneg (fun z hz => hw z (mem_of_mem_erase (mem_of_mem_erase hz))) k
      simp only at h
      nlinarith
  have hc := hanti.card_mul_sum_le_sum_mul_sum
  rw [← succ_mul_es] at hc
  refine hc.trans_eq ?_
  congr 1
  have h : ∀ x ∈ M, es (M.erase x) w k =
      ∑ S ∈ M.powersetCard k, if x ∈ S then 0 else ∏ y ∈ S, w y := by
    intro x hx
    have hs : (M.erase x).powersetCard k = (M.powersetCard k).filter (fun S => x ∉ S) := by
      ext S
      simp only [mem_powersetCard, mem_filter, subset_erase]
      tauto
    rw [es, hs, sum_filter]
    exact sum_congr rfl fun S _ => by by_cases hS : x ∈ S <;> simp [hS]
  rw [sum_congr rfl h, sum_comm, es, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  congr 1
  have : M.filter (fun x => x ∉ S) = M \ S := by ext; simp
  rw [this, card_sdiff_of_subset hS, hc, Nat.cast_sub hk]

/-- **Lemma 27 (d)** (Maclaurin). -/
theorem es_le_choose (hw : ∀ x ∈ M, 0 ≤ w x) (k : ℕ) :
    es M w k ≤ (M.card.choose k : ℝ) * ((∑ x ∈ M, w x) / M.card) ^ k := by
  have hm : 0 ≤ (∑ x ∈ M, w x) / M.card := div_nonneg (sum_nonneg hw) (Nat.cast_nonneg _)
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge M.card (k + 1) with h | h
    · rw [es_eq_zero h, Nat.choose_eq_zero_of_lt h]; simp
    have hM : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
    have h1 := card_mul_es_succ_le hw (by omega : k ≤ M.card)
    have hck : (M.card.choose (k + 1) : ℝ) * (k + 1) = M.card.choose k * ((M.card : ℝ) - k) := by
      rw [← Nat.cast_sub (by omega : k ≤ M.card)]
      exact_mod_cast Nat.choose_succ_right_eq M.card k
    have hk0 : (0 : ℝ) ≤ (M.card : ℝ) - k := by
      rw [sub_nonneg]; exact_mod_cast (by omega : k ≤ M.card)
    have h2 : ((k : ℝ) + 1) * es M w (k + 1) ≤
        (∑ x ∈ M, w x) / M.card * (((M.card : ℝ) - k) * es M w k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]; linarith
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hk0) hm)
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) hk1
    rw [pow_succ]
    linear_combination (-(((∑ x ∈ M, w x) / M.card) ^ k * ((∑ x ∈ M, w x) / M.card))) * hck

lemma wmean_mono (hw : ∀ x ∈ M, 0 ≤ w x) {D : ℕ} {f g : Finset α → ℝ}
    (h : ∀ S ⊆ M, S.card = D → f S ≤ g S) : wmean M w D f ≤ wmean M w D g := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun S hS => ?_) (es_nonneg hw _)
  obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
  exact mul_le_mul_of_nonneg_left (h S hS hc) (prod_nonneg fun x hx => hw x (hS hx))

lemma wmean_const (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) (a : ℝ) :
    wmean M w D (fun _ => a) = a := by
  rw [wmean, ← sum_mul, ← es, mul_div_cancel_left₀ _ (es_pos hw hD).ne']

lemma wmean_sum {ι : Type w} (s : Finset ι) (f : ι → Finset α → ℝ) (D : ℕ) :
    wmean M w D (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, wmean M w D (f i) := by
  simp only [wmean, mul_sum, ← sum_div]
  rw [sum_comm]

lemma wmean_mul_const (D : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    wmean M w D (fun S => a * f S) = a * wmean M w D f := by
  simp only [wmean, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun S _ => by ring

lemma wincl_nonneg (hw : ∀ x ∈ M, 0 ≤ w x) (D : ℕ) (J : Finset α) : 0 ≤ wincl M w D J := by
  refine div_nonneg (sum_nonneg fun S hS => mul_nonneg (prod_nonneg fun x hx =>
    hw x ((mem_powersetCard.1 hS).1 hx)) ?_) (es_nonneg hw _)
  dsimp only
  split_ifs <;> norm_num

/-- The inclusion probability of one label. -/
lemma wincl_singleton {x : α} (hx : x ∈ M) (D : ℕ) :
    wincl M w (D + 1) {x} = w x * es (M.erase x) w D / es M w (D + 1) := by
  rw [wincl, wmean]
  congr 1
  simp only [singleton_subset_iff]
  rw [sum_mem (fun _ => 1) hx]
  simp [es]

/-- The inclusion probabilities add up to `D`. -/
lemma sum_wincl (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) :
    ∑ x ∈ M, wincl M w D {x} = D := by
  rcases D with _ | D
  · have : ∀ x ∈ M, wincl M w 0 {x} = 0 := by intro x _; simp [wincl, wmean]
    rw [sum_congr rfl this]; simp
  · rw [sum_congr rfl fun x hx => wincl_singleton hx D, ← sum_div, ← succ_mul_es,
      mul_div_cancel_right₀ _ (es_pos hw hD).ne']
    push_cast; rfl

/-- **Lemma 27 (b).** -/
theorem wincl_sub_wincl {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) (D : ℕ) :
    wincl M w (D + 1) {x} - wincl M w (D + 1) {y} =
      (w x - w y) * es ((M.erase x).erase y) w D / es M w (D + 1) := by
  rw [wincl_singleton hx, wincl_singleton hy, ← sub_div]
  congr 1
  rcases D with _ | D
  · simp
  · rw [es_erase (mem_erase.2 ⟨hxy.symm, hy⟩), es_erase (M := M.erase y) (mem_erase.2 ⟨hxy, hx⟩),
      erase_right_comm]
    ring

/-- Removing a label lowers the ratio of consecutive symmetric sums. -/
lemma wincl_erase_le (hw : ∀ x ∈ M, 0 < w x) {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y)
    {D : ℕ} (hD : D + 1 ≤ M.card) : wincl (M.erase x) w D {y} ≤ wincl M w (D + 1) {y} := by
  have hw0 : ∀ z ∈ M, 0 ≤ w z := fun z hz => (hw z hz).le
  rcases D with _ | D
  · have : wincl (M.erase x) w 0 {y} = 0 := by simp [wincl, wmean]
    rw [this]; exact wincl_nonneg hw0 _ _
  have hy' : y ∈ M.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  have hx' : x ∈ M.erase y := mem_erase.2 ⟨hxy, hx⟩
  have hwx : ∀ z ∈ M.erase x, 0 < w z := fun z hz => hw z (mem_of_mem_erase hz)
  have hcard : D + 1 ≤ (M.erase x).card := by rw [card_erase_of_mem hx]; omega
  rw [wincl_singleton hy', wincl_singleton hy, div_le_div_iff₀ (es_pos hwx hcard)
    (es_pos hw hD), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 y hy)
  set N := (M.erase x).erase y with hN
  have hNw : ∀ z ∈ N, 0 ≤ w z := fun z hz => hw0 z (mem_of_mem_erase (mem_of_mem_erase hz))
  have hyN : (M.erase y).erase x = N := erase_right_comm
  rw [es_erase (M := M) hx (D + 1), es_erase (M := M.erase x) hy' (D + 1),
    es_erase (M := M.erase x) hy' D, es_erase (M := M.erase y) hx' D, hyN]
  have h := es_mul_le N hNw D D le_rfl
  nlinarith [mul_nonneg (hw0 x hx) (sub_nonneg.2 h), mul_nonneg (hw0 y hy) (sub_nonneg.2 h)]

/-- Conditioning on `x ∈ S` leaves a weighted subset of the other labels. -/
lemma wincl_insert (hw : ∀ x ∈ M, 0 < w x) {x : α} (hx : x ∈ M) {J : Finset α} (hJ : x ∉ J) {D : ℕ}
    (hD : D + 1 ≤ M.card) :
    wincl M w (D + 1) (insert x J) = wincl M w (D + 1) {x} * wincl (M.erase x) w D J := by
  have hwx : ∀ z ∈ M.erase x, 0 < w z := fun z hz => hw z (mem_of_mem_erase hz)
  have hcard : D ≤ (M.erase x).card := by rw [card_erase_of_mem hx]; omega
  have h0 := (es_pos hwx hcard).ne'
  rw [wincl_singleton hx, wincl, wmean, wincl, wmean, div_mul_div_comm, mul_comm (es M w (D + 1)),
    mul_assoc, mul_left_comm (w x), mul_div_mul_left _ _ h0]
  congr 1
  refine Eq.trans ?_
    ((sum_mem (M := M) (w := w) (fun S => if J ⊆ S.erase x then 1 else 0) hx D).trans ?_)
  · refine sum_congr rfl fun S _ => ?_
    congr 1
    by_cases h : x ∈ S
    · rw [ite_eq_left h]
      refine if_congr ?_ rfl rfl
      rw [insert_subset_iff, subset_erase]; tauto
    · rw [ite_eq_right h, ite_eq_right fun hh => h (hh (mem_insert_self _ _))]
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [erase_insert fun h => notMem_erase x M ((mem_powersetCard.1 hS).1 h)]

/-- **Lemma 27 (c)**, negative correlation of the inclusions. -/
theorem wincl_le_prod (J : Finset α) : ∀ (M : Finset α) (_ : ∀ x ∈ M, 0 < w x) (D : ℕ)
    (_ : D ≤ M.card) (_ : J ⊆ M), wincl M w D J ≤ ∏ x ∈ J, wincl M w D {x} := by
  induction J using Finset.induction_on with
  | empty =>
    intro M hw D hD _
    simp only [wincl, empty_subset, ite_true, prod_empty]
    rw [wmean_const hw hD]
  | insert x J hx ih =>
    intro M hw D hD hJ
    have hw0 : ∀ z ∈ M, 0 ≤ w z := fun z hz => (hw z hz).le
    have hxM : x ∈ M := hJ (mem_insert_self _ _)
    rcases D with _ | D
    · refine le_trans (le_of_eq ?_) (prod_nonneg fun y _ => wincl_nonneg hw0 _ _)
      simp [wincl, wmean]
    rw [wincl_insert hw hxM hx hD, prod_insert hx]
    refine mul_le_mul_of_nonneg_left ?_ (wincl_nonneg hw0 _ _)
    have hwx : ∀ z ∈ M.erase x, 0 < w z := fun z hz => hw z (mem_of_mem_erase hz)
    refine (ih (M.erase x) hwx D (by rw [card_erase_of_mem hxM]; omega)
      (subset_erase.2 ⟨(subset_insert _ _).trans hJ, hx⟩)).trans ?_
    refine prod_le_prod₀ (fun y _ => wincl_nonneg (fun z hz => (hwx z hz).le) _ _) fun y hy => ?_
    exact wincl_erase_le hw hxM (hJ (mem_insert_of_mem hy)) (by rintro rfl; exact hx hy) hD

/-- **Lemma 27 (c)**, product moments. -/
theorem wmean_prod_le (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) {A : Finset α}
    (hA : A ⊆ M) {a : α → ℝ} (ha : ∀ x ∈ A, 0 ≤ a x) :
    wmean M w D (fun S => ∏ x ∈ A, (1 + a x * if x ∈ S then 1 else 0)) ≤
      ∏ x ∈ A, (1 + a x * wincl M w D {x}) := by
  have h : ∀ S : Finset α, ∏ x ∈ A, (1 + a x * if x ∈ S then (1 : ℝ) else 0) =
      ∑ J ∈ A.powerset, (∏ x ∈ J, a x) * if J ⊆ S then 1 else 0 := by
    intro S
    rw [prod_one_add]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_mul_distrib, prod_boole]
    rfl
  simp only [h]
  rw [wmean_sum, prod_one_add]
  refine sum_le_sum fun J hJ => ?_
  rw [wmean_mul_const, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (wincl_le_prod J M hw D hD ((mem_powerset.1 hJ).trans hA))
    (prod_nonneg fun x hx => ha x (mem_powerset.1 hJ hx))

end LastTools
